from extract import *
def get(names):
    with tarfile.open('../regular/incidence/r45extreme.tar.gz','r|gz') as z:
        for obj in z:
            if not obj.isfile() or Path(obj.name).stem not in names:continue
            body=z.extractfile(obj).read()
            name=Path(obj.name).stem
            Path(name+'.raw').write_bytes(body)
            print(name,len(body.splitlines()),len(body),flush=True)
if __name__=='__main__':get({'r4520.100','r4521.106','r4521.107','r4522.114','r4522.113','r4523.122','r4523.121','r4523.120','r4523.119'})
