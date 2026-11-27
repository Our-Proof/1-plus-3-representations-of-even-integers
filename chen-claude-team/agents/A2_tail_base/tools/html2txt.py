"""Strip arXiv LaTeXML HTML to text, keeping the TeX alttext of <math> elements.
usage: python -I tools/html2txt.py in.html out.txt"""
import sys, re, html
src = open(sys.argv[1], encoding='utf-8', errors='replace').read()
# replace math elements with their alttext
def math_repl(m):
    tag = m.group(0)
    a = re.search(r'alttext="([^"]*)"', tag)
    return ' $' + html.unescape(a.group(1)).replace('<','').replace('>','') + '$ ' if a else ' '
src = re.sub(r'<math\b[^>]*>.*?</math>', math_repl, src, flags=re.S)
src = re.sub(r'<(script|style)\b.*?</\1>', ' ', src, flags=re.S)
src = re.sub(r'</(p|div|tr|h\d|li|section|table)>', '\n', src)
src = re.sub(r'<[^>]+>', ' ', src)
src = html.unescape(src).replace('','<').replace('','>')
src = re.sub(r'[ \t]+', ' ', src)
src = re.sub(r'\n\s*\n+', '\n', src)
open(sys.argv[2], 'w', encoding='utf-8').write(src)
print(len(src))
