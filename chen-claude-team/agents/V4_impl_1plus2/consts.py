import sys
sys.dont_write_bytecode=True
sys.path.insert(0, r'e:\code\chen\chen-claude-team\review_1plus2\snapshot')
from fractions import Fraction as Q
from spectral import zero_count_constant, kernel_moments
from smoothing import beta_kernel_moments
from bounds import as_text
for al in (Q(7,10),Q(1),Q(27,20)):
    c=zero_count_constant(al); print('G',al,as_text(c,True))
print([as_text(x,True) for x in beta_kernel_moments()])
