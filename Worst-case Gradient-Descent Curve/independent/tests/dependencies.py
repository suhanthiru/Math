"""Read dependencies from the exported kernel terms without loading Lean.

This is a syntactic provenance test, not another type checker. Each declaration
contributes its type and body, including opaque values. A whole inductive block
is counted together, including the rules and constructor types. Thus the counts
are conservative, not a claim of logical independence or a minimal axiom list.
"""
from hashlib import sha256
from array import array
import json


if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def inspect(path,targets,goal_types,roots):
    offsets={}
    named_constants={}
    stated={}
    bodies={}
    offset=0
    checksum=sha256()
    names={0:""}
    # A term points to up to three subexpressions. -1 denotes padding. Values
    # below -1 are constant references, encoded as -2 minus the name index.
    child=array("i")
    groups=set()
    refs=set()
    defs={}
    kinds={}
    def register(key,typ,extra,kind):
        assert key not in defs
        defs[key]=(typ,extra)
        kinds[key]=kind
    def expr(key,*children):
        assert 3*key==len(child)
        child.extend(children+(-1,)*(3-len(children)))
    with path.open("rb") as f:
        for line in f:
            at=offset
            offset+=len(line)
            checksum.update(line)
            z=json.loads(line)
            if "ie" in z:
                i=z["ie"]
                if "app" in z:
                    a=z["app"]
                    expr(i,a["arg"],a["fn"])
                elif "const" in z:
                    refs.add(z["const"]["name"])
                    obj=z["const"]
                    if names[obj["name"]] in targets:
                        assert not obj["us"]
                        named_constants[i]=names[obj["name"]]
                    expr(i,-2-z["const"]["name"])
                elif "lam" in z or "forallE" in z:
                    a=z["lam"] if "lam" in z else z["forallE"]
                    expr(i,a["type"],a["body"])
                elif "letE" in z:
                    a=z["letE"]
                    expr(i,a["type"],a["value"],a["body"])
                elif "proj" in z:
                    a=z["proj"]
                    refs.add(a["typeName"])
                    expr(i,a["struct"],-2-a["typeName"])
                elif any(k in z for k in ("sort","bvar","natVal","strVal")):
                    expr(i)
                else:
                    raise ValueError(list(z))
            elif "in" in z:
                item=z["str"] if "str" in z else z["num"]
                pre=names[item["pre"]]
                names[z["in"]]=(pre+"." if pre else "")+str(item.get("str",item.get("i")))
            elif "inductive" in z:
                g=z["inductive"]
                block=g["types"]+g["ctors"]+g["recs"]
                joint=[-2-a["name"] for a in block]
                joint += [r["rhs"] for a in g["recs"] for r in a["rules"]]
                for a in block:
                    assert not a.get("isUnsafe",False)
                    register(a["name"],a["type"],joint,"block")
            elif "meta" in z:
                assert z["meta"]["format"]["version"]=="3.1.0"
            elif "il" in z:
                continue
            else:
                (kind,d),=z.items()
                assert kind in ("def","thm","opaque","axiom","quot")
                assert not d.get("isUnsafe",False) and d.get("safety","safe")=="safe"
                # The metadata 'all' for a definition can list the entire group
                # of declarations, including peers the export did not use.
                # Follow references in terms. Account for this metadata separately.
                groups.update(d.get("all",[]))
                joint=[]
                if kind in ("def","thm","opaque"):
                    joint.append(d["value"])
                register(d["name"],d["type"],joint,kind)
                name=names[d["name"]]
                if name in roots:
                    assert kind=="thm" and name not in offsets and "value" in d
                    offsets[name]=at
                    if name in goal_types:
                        assert d["levelParams"]==[] and named_constants[d["type"]]==goal_types[name]
                        stated[name]=named_constants[d["type"]]
                        bodies[name]=d["type"]
                if name in targets:
                    assert kind=="def" and "value" in d and d["safety"]=="safe"
    assert refs<=defs.keys(),sorted(names[k] for k in refs-defs.keys())[:15]
    metadata=sorted(names[k] for k in groups-defs.keys())
    print(len(metadata),"additional names only in export group metadata",flush=True)
    direct={names[x]:x for x in defs}
    # These exports use ordinary hierarchical names for the declarations
    # under test. The walk itself follows numeric ids, not dotted spellings.
    assert len(direct)==len(defs)

    def walk(root, type_only=False):
        k=direct[root]
        queue=[defs[k][0] if type_only else -2-k]
        todo=bytearray(len(child)//3)
        used=set()
        radial=set()
        upper=set()
        review=set()
        axioms=set()
        while queue:
            x=queue.pop()
            if x==-1:
                continue
            if x>=0:
                if not todo[x]:
                    todo[x]=1
                    j=3*x
                    queue.extend(child[j:j+3])
                continue
            key=-2-x
            if key in used:
                continue
            used.add(key)
            n=names[key]
            if "CheckGD" in n.split("."):
                upper.add(n)
            if "Radial" in n.split("."):
                radial.add(n)
            if "Referee" in n.split("."):
                review.add(n)
            if kinds[key]=="axiom":
                axioms.add(n)
            t,extra=defs[key]
            queue.append(t)
            queue.extend(extra)
        return dict(visited=len(used),axioms=sorted(axioms),upper=sorted(upper),
                    radial=sorted(radial),review=sorted(review-radial))

    assert set(offsets)==set(roots), sorted(set(roots)-set(offsets))
    assert stated==goal_types
    assert not any("THG" in n.split(".") for n in direct)
    ax=sorted(names[k] for k,v in kinds.items() if v=="axiom")
    data=dict(bytes=offset,total_declarations=len(defs),expressions=len(child)//3,
              sha256=checksum.hexdigest(),unreferenced_group_names=metadata,axioms=ax,
              theorem_types=stated,named_roots=sorted(offsets))
    for root in ("CheckGD.all_runs","Referee.Radial.attains","CheckGD.prescribed","CheckGD.attained"):
        info=data[root]=walk(root)
        print(root,"checked references in",info["visited"],"terms or declarations,",
              len(info["upper"]),"CheckGD and",len(info["radial"]),"Radial.",flush=True)
    assert not data["CheckGD.all_runs"]["radial"]
    assert not data["Referee.Radial.attains"]["upper"]
    assert "CheckGD.balanced_history" in data["CheckGD.all_runs"]["upper"]
    assert "CheckGD.dyadic" in data["CheckGD.all_runs"]["upper"]
    assert "CheckGD.cycle" in data["CheckGD.all_runs"]["upper"]
    for root in ("CheckGD.all_runs","CheckGD.attained"):
        assert not any(".Direction." in n for n in data[root]["upper"])
    for name in ("CheckGD.prescribed","CheckGD.attained"):
        assert "CheckGD.all_runs" in data[name]["upper"]
        assert "Referee.Radial.attains" in data[name]["radial"]
    return data,offsets,bodies
