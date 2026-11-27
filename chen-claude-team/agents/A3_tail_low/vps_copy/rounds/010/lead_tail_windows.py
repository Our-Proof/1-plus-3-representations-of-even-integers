"""Rational short-window implications of the indicated analytic-tail thresholds."""
from fractions import Fraction as Q
from r03_window_scales import D,T,V0,Q0,ln_bounds,pi_lo

CASES = ((295,394117,75365), (290,380470,76715), (285,367066,78114),
         (280,353903,79565), (275,340982,81070), (270,328304,82633),
         (265,315868,84258), (261,306093,85604), (256,294092,87349))

def verify(s,slots,numerator):
    h=2*slots+Q(199,100)
    eta=Q(numerator,10**7)
    assert h<10**6 and h/Q(10**84)<Q(1,10**70)
    log_upper=s-ln_bounds(h/Q('2.0001'))[0]
    variance=V0*(1+eta)*log_upper**2+Q0*(1+eta)**2/(pi_lo*eta)
    variance+=(1+1/eta)**2*Q(1,2*10**70)
    bound=T*variance/D
    assert bound<h and Q('11.208')*200**2<h
    assert h//2==slots
    print('tail threshold, sufficient adjacent even count, strict threshold upper hundredths',
          s, slots, (100*bound).__ceil__(),flush=True)

if __name__=='__main__':
    for row in CASES:
        verify(*row)
