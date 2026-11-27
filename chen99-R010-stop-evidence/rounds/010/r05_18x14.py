"""Check capacity 14 on each of 18 actual prime shifts for every primary source."""
from r05_dyadic_rows import assign,group_rows,phase_table,solve
from collections import Counter
def verify():
    rows=group_rows(assign())
    table=phase_table()
    counts=Counter()
    for t,group in rows.items():
        size=14 if solve(group,table,14,18) is not None else 13
        counts[size]+=1
        if size<14:print('source with capacity 13',t,flush=True)
    print('sources grouped by capacity:',sorted(counts.items()),flush=True)
if __name__=='__main__':verify()
