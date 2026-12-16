"""Convert labeled search output to input for search_five --grow."""
from pathlib import Path
import re
import sys
f=Path(sys.argv[1])
for s in f.read_text(encoding='utf-8-sig').splitlines():
    if s.startswith('found '):
        positions=s.split(' ',2)[2]
        numbers=[int(i) for i in re.findall('[0-9]+',positions)]
        k=1+int(',' in positions[positions.rindex('['):])
        print(*numbers[3:-k])
