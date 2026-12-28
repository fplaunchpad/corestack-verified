import re,requests,sys
from concurrent.futures import ThreadPoolExecutor
s=requests.Session()
def ls(prefix,delim='/'):
    out=[];tok=None
    while True:
        t=s.get('https://data.source.coop/tessera/',params={'list-type':2,'prefix':'tessera/'+prefix,'delimiter':delim,'max-keys':1000,**({'continuation-token':tok} if tok else {})},timeout=60).text
        out+=[k for k in re.findall(r'<(?:Prefix|Key)>tessera/([^<]*)',t) if k!=prefix]
        m=re.search(r'<NextContinuationToken>([^<]*)',t)
        if not m: return out
        tok=m[1]
last=lambda l:sorted({int(p.rstrip('/').split('/')[-1]) for p in l if p.rstrip('/').split('/')[-1].isdigit()})
