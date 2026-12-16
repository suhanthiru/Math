"""Read dependencies from the exported kernel terms without loading Lean.

This is a syntactic provenance test, not another type checker. Each declaration
contributes its type and body, including opaque values. A whole inductive block
is counted together, including the rules and constructor types. Thus the counts
are conservative, not a claim of logical independence or a minimal axiom list.
"""
from argparse import ArgumentParser
from array import array
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def load(path):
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
            z=json.loads(line)
            if "ie" in z:
                i=z["ie"]
                if "app" in z:
                    a=z["app"]
                    expr(i,a["arg"],a["fn"])
                elif "const" in z:
                    refs.add(z["const"]["name"])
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
    assert refs<=defs.keys(),sorted(names[k] for k in refs-defs.keys())[:15]
    metadata=sorted(names[k] for k in groups-defs.keys())
    print("Names in group metadata without exported terms:",metadata[:16],flush=True)
    direct={names[x]:x for x in defs}
    # These exports use ordinary hierarchical names for the declarations
    # under test. The walk itself follows numeric ids, not dotted spellings.
    assert len(direct)==len(defs)

    def walk(root, type_only=False, stop_at_thg=False):
        k=direct[root]
        queue=[defs[k][0] if type_only else -2-k]
        todo=bytearray(len(child)//3)
        used=set()
        thg=set()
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
            if "THG" in n.split("."):
                thg.add(n)
                if stop_at_thg:
                    continue
            if "Referee" in n.split("."):
                review.add(n)
            if kinds[key]=="axiom":
                axioms.add(n)
            t,extra=defs[key]
            queue.append(t)
            queue.extend(extra)
        return dict(visited=len(used),axioms=sorted(axioms),THG=sorted(thg),Referee=sorted(review))

    return len(defs),len(child)//3,metadata,walk


def main():
    a=ArgumentParser(description=__doc__)
    a.add_argument("stream",type=Path,help="joint.ndjson from the full external run")
    a.add_argument("--out",type=Path)
    args=a.parse_args()
    nd,ne,metadata,walk=load(args.stream)
    book="THG.textbook"
    data=dict(total_declarations=nd,expressions=ne,unreferenced_group_names=metadata)
    print("Loaded",nd,"declarations and",ne,"expressions",flush=True)
    data["book_type"]=walk(book,type_only=True)
    assert not data["book_type"]["THG"] and not data["book_type"]["Referee"]
    data["book_proof"]=walk(book)
    assert not data["book_proof"]["Referee"] and book in data["book_proof"]["THG"]
    for goal,proof in (("Claim","claim_checked"),("Tight","tight_checked")):
        name="Referee.Source."+goal
        result=walk(name)
        assert not result["THG"]
        data[name]=result
        name="Referee.Source."+proof
        result=walk(name,stop_at_thg=True)
        assert result["THG"]==[book],result["THG"]
        data[name]=result
        print(name,"first submitted constants:",result["THG"],flush=True)
    for k,v in data.items():
        if isinstance(v,dict):
            assert set(v["axioms"])<={"Classical.choice","propext","Quot.sound"}
            print(k,v["visited"],"declarations,",len(v["Referee"]),"review,",
                  len(v["THG"]),"submission",flush=True)
    if args.out:
        args.out.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    else:
        print(json.dumps(data,indent=2))


if __name__=="__main__":
    main()
