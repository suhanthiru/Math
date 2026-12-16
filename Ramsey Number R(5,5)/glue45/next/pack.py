from pathlib import Path
import shutil
with Path("pair.trees").open("rb") as first, Path("extra.trees").open("rb") as last, Path("all.trees").open("wb") as output:
    shutil.copyfileobj(first,output)
    for line in last:
        output.write(line.rstrip(b"\r\n")+b"\n")
