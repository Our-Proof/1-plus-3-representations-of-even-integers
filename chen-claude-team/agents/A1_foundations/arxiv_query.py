#!/usr/bin/env python3
"""Query the public arXiv API by title phrase. Usage: python -I arxiv_query.py "title phrase" ["another phrase" ...]
Prints id, version dates, title, authors, journal-ref, DOI and abstract. Stdlib only; sends no personal data."""
import sys, urllib.request, urllib.parse, re, html, time
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
def q(phrase, n=4):
    url = "http://export.arxiv.org/api/query?" + urllib.parse.urlencode({"search_query": 'ti:"%s"' % phrase, "max_results": str(n)})
    req = urllib.request.Request(url, headers={"User-Agent": "research-bot/0.1"})
    s = urllib.request.urlopen(req, timeout=40).read().decode("utf-8", "replace")
    for e in re.findall(r"<entry>(.*?)</entry>", s, re.S):
        g = lambda tag: [html.unescape(re.sub(r"\s+", " ", x)).strip() for x in re.findall(r"<%s[^>]*>(.*?)</%s>" % (tag, tag), e, re.S)]
        print("ID:", g("id"), "| published", g("published"), "| updated", g("updated"))
        print("TITLE:", g("title"))
        print("AUTHORS:", g("name"))
        print("JREF:", g("arxiv:journal_ref"), "DOI:", g("arxiv:doi"), "COMMENT:", g("arxiv:comment"))
        print("ABS:", g("summary"))
        print("--")
for ph in sys.argv[1:]:
    print("=====", ph)
    try:
        q(ph)
    except Exception as ex:
        print("ERR", ex)
    time.sleep(3)
