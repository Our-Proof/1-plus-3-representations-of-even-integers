"""Closed boxes with local p1 variances, Selberg AP totals and sharp half-open prime sums."""
from decimal import Decimal as D
from r04_425 import cancelled_head,third_ratio
from r04_450_bands import budget
from r10_ap import coefficient

def run(low, high, depth, small, first):
    return budget(low, high,'.4862',depth,'0',small,bst='.326',cut='.21',net0=first,
                  gcd=cancelled_head,stratified=True,top_abel=third_ratio,cancel_ap=coefficient)

if __name__=='__main__':
    assert run(400,405,'.444','2.375360857','5.367549292')>D('.00052')
    assert run(405,410,'.444','2.373648771','5.367579698')>D('.00472152')
    assert run(410,415,'.4445','2.372469345','5.367590317')>D('.00790812')
    assert run(415,420,'.4445','2.370859400','5.367604265')>D('.01085283')
    assert run(420,425,'.445','2.369767261','5.367617091')>D('.01366496')
