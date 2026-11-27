import re,sys
for f in sys.argv[1:]:
    txt=open(f,'rb').read()
    for enc in ('utf-16','utf-8'):
        try: s=txt.decode(enc); break
        except: pass
    cells=[];cur=None
    for line in s.splitlines():
        if line.startswith('['):
            cur=[line,[]];cells.append(cur)
        elif 'net>=' in line and cur: cur[1].append(line)
    best=[]
    for c,rows in cells:
        nets=[float(re.search(r'net>=(-?[\d.]+)',r).group(1)) for r in rows]
        best.append((max(nets),c,rows[nets.index(max(nets))]))
    best.sort()
    for b in best[:2]: print(f,b[0]); print(' ',b[1][:230]); print(' ',b[2][:300])
    print(len(cells),'cells')
