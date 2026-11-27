"""Prepare common-kernel lower and upper profiles for the ordinary N class at z=5000."""
from pathlib import Path
import sys
import json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'006'))
from r05_envelopes import envelope
from r05_refine import parameters
items=[('0.1',0),('0.5',0),(1,0),(2,0),(4,0),(6,8),(8,12),(10,15),(12,15),(16,21),(20,25),
       (25,31),(32,38),(40,50),(50,57),(64,75),(80,90),(100,108),(200,210),(500,510),(1000,1010)]
def all_profiles():
    return {b:{side:[envelope(b,t,y,side=='low') for t,y in items] for side in ('low','high')}
            for b in (8,16,25,32,40,50,64,80,100,200)}
if __name__=='__main__':
    print(json.dumps(all_profiles(),separators=(',',':')))
