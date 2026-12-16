"""Negative controls. Each isolated verifier call uses a disposable coefficient file."""
import pathlib, subprocess, sys, tempfile

p = pathlib.Path
program = p(sys.argv[1]).resolve(strict=True)
text = p('coefficients.txt').read_text()
with tempfile.TemporaryDirectory(dir=p.cwd()) as tmp:
    path = p(tmp)/'coefficients.txt'
    for name, data, expected in [
        ('control', text, True),
        ('missing last row', '\n'.join(text.splitlines()[:2]), False),
        ('change contact weight', text.replace('0 2 7 0', '0 2 0 0'), False),
        ('drop all first weights', '\n'.join(['threshold' + ' 0'*12, *text.splitlines()[1:]]), False),
        ('wrong upper bound', text.replace('810', '809'), False),
        ('extra line', text.rstrip()+'\n'+'bad'+' 0'*12, False),
    ]:
        path.write_text(data)
        r = subprocess.run([str(program)],cwd=tmp,capture_output=True,text=True)
        if (r.returncode == 0) != expected or (('VERIFIED' in r.stdout) != expected):
            raise RuntimeError((name, r.returncode, r.stdout, r.stderr))
        print(name, 'accepted' if expected else 'rejected')
print('Negative controls passed')
