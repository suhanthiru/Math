"""Patch the two v3 entry points from an unmodified Tomar checkout.

This writes a unified diff. No upstream file is edited.
"""
from pathlib import Path
import difflib,hashlib,sys
ROOT=Path(__file__).resolve().parent
def patch(root):
    files=['code/solve_ckpt.jl','code/roundsol.jl']
    old=[(root/f).read_text(encoding='utf8') for f in files]
    def sub(s,a,b):
        if s.count(a)!=1:raise ValueError('source changed, use the v3 tag')
        return s.replace(a,b)
    include='include(joinpath(@__DIR__, "degree9.jl"))'
    define='const EDGES_ALL = get(ENV, "K5_EDGE_FAMILY", "0") == "1"'
    declaration=include+'\n'+define+'\n'
    setup='EDGES_ALL ? add_edge_family!(problem,dl,7) : add_degree9!(problem,dl)'
    a=old[0]
    slot='const L = LasserreSphericalCodes'
    a=sub(a,slot,declaration+slot)
    slot='    problem = L.las2_problem(n, [lov, cosv], d1; delta=dl, d2=dl, obj=obj_target, verbose=true)'
    a=sub(a,slot,slot+'\n    '+setup)
    a=sub(a,'t0 = time()\n# the converted', '''# An old cache without the new variable would solve a different problem.
@assert n == 5 && dl >= 9 && obj_target !== nothing
@assert parse(Rational{BigInt}, get(ENV, "K5_COS", "1//2")) == 1//2
@assert parse(Rational{BigInt}, get(ENV, "K5_LO", "-1")) == -1
@assert !haskey(ENV,"K5_CARD_N")
let target=repr((n,d1,dl,obj_target,EDGES_ALL)), stamp="augmented-model.txt"
    if isfile(stamp)
        read(stamp,String)==target || error("use a fresh working directory for this model")
    else
        any(x->endswith(x,".jls"),readdir()) && error("use a fresh working directory")
        write(stamp,target)
    end
end
t0 = time()
# the converted''')
    b=old[1]
    slot='const L = LasserreSphericalCodes'
    b=sub(b,slot,declaration+'include(joinpath(@__DIR__, "verify_augmented.jl"))\n'+slot)
    slot='problem = L.las2_problem(n, [-1, c], d1, sampled=false, delta=dl, d2=dl, obj=tgt)'
    b=sub(b,slot,'@assert n == 5 && dl >= 9 && c == 1//2\n'+slot+'\n'+setup)
    slot='res = L.save_solution('
    b=b[:b.index(slot)]+'''# Recover the original blocks. Check all exact identities with edge terms.
full = verify_augmented(problem,esol,transformations,tgt;family=EDGES_ALL)
path = EDGES_ALL ? "augmented-family.txt" : "augmented-scalar.txt"
write_augmented(path,full)
loaded = read_augmented(path,problem)
verify_original(problem,loaded,tgt;family=EDGES_ALL)
'''
    out=[]
    for f,s,t in zip(files,old,[a,b]):
        print(f,hashlib.sha256(s.encode()).hexdigest(),hashlib.sha256(t.encode()).hexdigest())
        out.extend(difflib.unified_diff(s.splitlines(True),t.splitlines(True),fromfile='a/'+f,tofile='b/'+f))
    return ''.join(out)
if __name__=='__main__':
    out=patch(Path(sys.argv[1]))
    (ROOT/'tomar-v3.patch').write_bytes(out.encode())
