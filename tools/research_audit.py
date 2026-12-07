"""Offline replay of a completed continuous run."""
import argparse
from pathlib import Path
from research_loop.evaluate import replay
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--run",type=Path,required=True)
    a=replay(p.parse_args().run.resolve())
    print("verified artifacts",len(a["lean_and_finite"]),"wire",a["wire"],"stop",a["stop"])
