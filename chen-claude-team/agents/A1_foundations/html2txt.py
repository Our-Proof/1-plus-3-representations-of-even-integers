#!/usr/bin/env python3
"""Minimal HTML -> text converter (stdlib only). Usage: python -I html2txt.py in.html out.txt"""
import sys, re, html
src, dst = sys.argv[1], sys.argv[2]
s = open(src, encoding="utf-8", errors="replace").read()
s = re.sub(r'(?is)<(script|style|noscript)\b.*?</\1>', ' ', s)
# keep TeX annotations for MathML
s = re.sub(r'(?is)<annotation[^>]*encoding="application/x-tex"[^>]*>(.*?)</annotation>', lambda m: ' $' + m.group(1) + '$ ', s)
s = re.sub(r'(?is)<math\b.*?</math>', lambda m: ' '.join(re.findall(r'\$.*?\$', m.group(0), re.S)) or ' ', s)
s = re.sub(r'(?i)<(br|/p|/div|/h[1-6]|/li|/tr)\s*/?>', '\n', s)
s = re.sub(r'(?s)<[^>]+>', ' ', s)
s = html.unescape(s)
s = re.sub(r'[ \t\r\f\v]+', ' ', s)
s = re.sub(r'\n\s*\n+', '\n\n', s)
open(dst, "w", encoding="utf-8").write(s)
print(len(s))
