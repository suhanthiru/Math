"""Verify the seven release checksums and optionally compare an extraction.
From endpoint run python -B audit_replay5.py [directory].
Non-executable companion notes and old logs can differ in a staged extraction.
"""
import hashlib
import sys
from pathlib import Path
from zipfile import ZipFile
data="""
four-endpoint-verification.zip 64d1bdf03ac246dde7c6b6196f60d1e0dd2c41d8fec09f615a6f2de5ecba7825
four-measure.zip c744fce399a9fca0942807addafb215ee3fc130d50dd2293c4d1d83b356e36f7
four-frames.zip 4f54716b9e2dcef7ef64104bee3020b8a9b2c30ef865ca493ec02496e7edaa32
four-fill-a.zip 455ead02004f22540557d8f0cbabeda6e8bf81606e68d01d516fd05649bb4b0c
four-fill-b.zip 4e80a968d4667b667bb9816e688034723c6231d9b1f76b06a63dfb6c9a6478a9
four-signs.zip 82d1c256e2c5ee2679b51ef09b8337712bdedd76ce78e671886b518752fd841a
four-short.zip 5ee5cc280859bc343471960074de6ea8da4ddc84a5a1b590d8d96ed3b03dbbfe
"""
def digest(f):
    with f.open('rb') as g:return hashlib.file_digest(g,'sha256').hexdigest()
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    assert len(sys.argv)<=2
    root=Path(sys.argv[1]) if len(sys.argv)==2 else None
    seen={}
    for item in data.strip().splitlines():
        name,h=item.split();p=Path(name)
        actual=digest(p)
        assert actual==h,(name,actual,h)
        count=0
        with ZipFile(p) as z:
            for f in z.namelist():
                if f.endswith(('.log','.md')):continue
                with z.open(f) as g:d=hashlib.file_digest(g,'sha256').hexdigest()
                assert seen.setdefault(f,d)==d
                if root is not None:assert digest(root/f)==d,(f,d)
                count+=1
        print(name,p.stat().st_size,h,'inputs',count,flush=True)
    py={k for k in seen if k.endswith('.py')}
    assert len(py)==53
    if root is not None:assert py=={q.name for q in root.glob('*.py')}
    print('unique scripts',len(py),'unique other inputs',len(seen)-len(py),'extraction checked',root is not None,flush=True)
