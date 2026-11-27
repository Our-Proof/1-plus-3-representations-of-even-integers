"""Upper-weight moduli only. Dyadic labels and every threshold are exact integers."""
from math import isqrt,comb
T, height, bits = 1500000, 32, 128
Dpower=T**144                    # D0**32, u2=4.5
J=((3**height*Dpower-1)//25**height).bit_length()
ok=bytearray([1])*(T+1)
ok[0:2]=bytes(2)
for i in range(2,isqrt(T)+1):
    if ok[i]:
        ok[i*i::i]=bytes((T-i*i)//i+1)
groups=[]
for p in range(3,T+1):
    if not ok[p]:continue
    b=(p**height).bit_length()-1
    if not groups or groups[-1][0]!=b:groups.append([b,p,0])
    groups[-1][2]+=1
# Every label-surviving subset represents an integer whose log_2 is <128.
assert J+J//groups[0][0]<bits*height
mask=(1<<(J*bits))-1
even,odd=1,0
for b,p,m in reversed(groups):
    threshold=((Dpower-1)//p**(3*height)).bit_length()
    check=(1<<(min(J,threshold)*bits))-1
    E,O=even,odd
    for j in range(1,min(m,(J-1)//b)+1):
        E,O=(O<<(b*bits))&mask,((E&check)<<(b*bits))&mask
        if E==O==0: break
        number=comb(m,j)
        even+=number*E
        odd+=number*O
count=(even+odd)%((1<<bits)-1)
print('number of dyadic prime groups, J, upper count',len(groups),J,count)
assert count<64207011588780900912692
