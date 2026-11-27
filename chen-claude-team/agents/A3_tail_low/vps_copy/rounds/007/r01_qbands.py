"""Certify full low-q intervals at L=1000; all entries are upper bounds."""
from r01_bands import band,D
if __name__=='__main__':
    L=D(1000)
    for j in range(93,222,3):
        lo,hi=D(j)/1000,D(j+3)/1000
        x=band(L,L,lo,hi,D('.093'),D('.474'),D('3.4'),True)
        print(lo,hi,x,flush=True)
