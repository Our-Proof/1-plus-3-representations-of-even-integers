"""A3: finer comparison of VPS99 'ordinary' claims against the Jurkat-Richert limit, split small q / large q.
usage: python a3_limits2.py"""
import math
from a3_sieve_limits import F, f, simpson, lower, upper, EG
a = .093
def up(t, lo, hi): return simpson(lambda u: F((t-u)/a)/(4*a*u), lo, hi)
print('small-q half-weight upper limit  int_{.093}^{.21} F((t-u)/a)/(4au) du')
for t in (.48, .485, .49, .492, .496, .5, .52, .55, .6):
    print('  t=%.3f  small=%.6f   large(.21..326)=%.6f  large(.21..3332)=%.6f  lower=%.6f  net(lower-small)=%.6f' % (t, up(t, .093, .21), up(t, .21, .326), up(t, .21, .3332), lower(t, a), lower(t, a)-up(t, .093, .21)))
print()
print('VPS99 claims (units Theta):')
print('  [300,305] first-net>5.37062022077 small-q<2.32335774161 diff>3.04726247916')
print('  [310,315] first-net>5.3701822553964 small-q<2.3248365405239 diff>3.04534571487')
print('  [222,224] first-net>5.37035349496291 ; full A_q (b=.3332) <4.232787750863 ([222,223])')
print('  [244,245] first-net>5.37078603601051 ; full A_q (b=.326) <4.115875896571')
print('trivial ceiling 1/(2a)=%.6f' % (1/(2*a)))
for t in (.5, .55, .6, .7):
    print('  level t=%.2f: lower limit %.6f, full upper(b=.326) %.6f, full upper(b=.3332) %.6f, net326 %.6f net3332 %.6f' % (t, lower(t, a), up(t, .093, .326), up(t, .093, .3332), lower(t,a)-up(t,.093,.326), lower(t,a)-up(t,.093,.3332)))
