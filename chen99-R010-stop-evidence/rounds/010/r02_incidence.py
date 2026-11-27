"""Export the proposed first matching. All its incidence constraints are checked independently."""
from pathlib import Path
import sys
import base64
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'009'))
from r05_scaled import assign,units
owners=assign()
cells={t:[] for t in units}
for s,ts in enumerate(owners):
    for slot,t in enumerate(ts):cells[t].append(5*s+slot)
raw=b''.join(v.to_bytes(3,'big') for t in units for v in cells[t])
assert len(raw)==3*13*5760
Path(__file__).with_name('r02_primary_rows.b64').write_bytes(base64.b64encode(raw)+b'\n')
