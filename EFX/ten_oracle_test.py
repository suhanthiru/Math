"""Compare the search oracle with direct complete enumeration on saved examples."""
from itertools import product
import json
from pathlib import Path
from ten_search import domain_check, encode, literal_efx, oracle, partitions, require


def compare(values, parts):
    domain_check(values)
    fast = oracle(values, parts, 4 ** 10 + 1)
    encoded = set(map(encode, fast))
    require(len(encoded) == len(fast), 'duplicate allocation')
    count = 0
    for owners in product('0123', repeat=10):
        if literal_efx(values, owners):
            encoded.remove(''.join(owners))
            count += 1
    require(not encoded, 'extra allocation')
    return count


if __name__ == '__main__':
    parts = list(partitions())
    require(len(parts) == len(set(parts)) == 34105, 'bad partition count')
    data = Path(__file__).resolve().parent / 'search' / 'ten.jsonl'
    lines = data.read_text(encoding='utf-8').splitlines()
    for k in (1, 29):
        print(f'Round {k}: {compare(json.loads(lines[k])["values"], parts)} EFX allocations agree out of {4**10}.', flush=True)
