"""Append seven-vertex witnesses and the candidate obstructions. The verifier
checks this proposed list, its coverage, and all yes and no answers."""
from pathlib import Path
reject=[35629,35702,36645,36652,36660,39582,39596,39604,39664,39668,102176,102177,102178,104020,104083,104100,104114,104176,104368,106273,106274,111564,112546]
data=Path('links17.cert').read_text()+Path('seven.cert').read_text()
data+=''.join('N 7 %d\n'%w for w in reject)
Path('all.cert').write_bytes(data.encode('ascii'))
Path('all.g6').write_bytes((Path('links17.g6').read_text()+Path('seven.g6').read_text()).encode('ascii'))
