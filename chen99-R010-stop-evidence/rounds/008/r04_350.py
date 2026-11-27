"""Ordinary budget required on low closed boxes after pricing the switched conductor."""
from functools import partial
from decimal import Decimal as D
from r04_450_bands import budget
from r04_425 import cancelled_head,third_ratio
from r10_ap import coefficient

def other(low,high,ts,t):
    # The 400 Euler table row covers every N in these boxes, including dN to d=143.
    local_ap=partial(coefficient,moments=((9,16,14543),))
    return -budget(low,high,ts,t,'0','0',bst='.326',cut='.21',net0='0',
                   gcd=cancelled_head,stratified=True,top_abel=third_ratio,cancel_ap=local_ap)
if __name__=='__main__':
    for low,high,ts,t,limit in ((350,355,'.4850','.439','3.024925212'),
                               (350,375,'.4850','.438','3.031835568'),
                               (375,400,'.4860','.442','3.006608610')):
        assert other(low,high,ts,t)<D(limit)
