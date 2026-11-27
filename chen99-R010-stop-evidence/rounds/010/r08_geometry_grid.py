"""Generate reusable weighted geometry and four-factor caps at multiple cutoffs."""
from pathlib import Path
import sys,json
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'009'))
from r08_layers import config
from r08_scale_cost import bounds,prime_list,SIEVE_LIMIT
A,B=401*10**16,402*10**16
def main():
    z=int(sys.argv[1]);cfg=config(A,B,z,8);four=next(bounds(z,[B],prime_list(SIEVE_LIMIT)))[3]
    print(json.dumps({'z':z,'four':four,'config':cfg},separators=(',',':')))
if __name__=='__main__':main()
