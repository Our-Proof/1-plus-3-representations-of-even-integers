"""Assemble the remaining 210-multiple class from the seven prefix caps."""
from fractions import Fraction
from r08_weight import B,upper_weight,weighted
from r08_powers import triples
from r08_short_exact import loss

def main():
    upper3=7_710_620_915_914_184
    upper4=21_416_841_962
    denominator=Fraction(4284,100)
    cap=upper_weight((32*(B-2)+33)//34,denominator)
    cuts=[(j*B//8,n+(upper4 if j>=6 else 0)) for j,n in enumerate(triples[:7],1)]
    majorant=weighted(upper3+upper4,[],cuts,cap,denominator)
    assert majorant==7_586_783_751_615_265
    lower=7_269_605_800_772_736
    print('integer candidates, logarithmic majorant, rough lower',upper3+upper4,majorant,lower)
    for extra in (0,17):
        short=loss(0,128,8,extra)
        upper=majorant-short
        print('additional base prime, short loss, bad upper, witnesses',extra,short,upper,lower-upper)
        assert lower-upper>0
if __name__=='__main__':main()
