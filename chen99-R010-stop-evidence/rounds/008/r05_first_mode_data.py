from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'005'))
from r02_conditioned import factor_pairs,prime_list,SIEVE_LIMIT
if __name__=='__main__':
    out=factor_pairs(401*10**16,int(sys.argv[1]) if len(sys.argv)>1 else 3000,prime_list(SIEVE_LIMIT))
    print(json.dumps([[k,str(out[k])] for k in sorted(out)],separators=(',',':')))
