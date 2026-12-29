"""The rule of AREA_SOWN.md, written from the page alone.
pixels: list of (area, values) with values[k] the class in the map of 2017+k, or None for a place beyond that map."""
CROP=(8,10,11)
def data(v): return v is not None and 1<=v<=13
def season(pixels, j):
    """(8 x area sown, sum of eight years, common land, all land); None for missing."""
    every=sum(a for a,_ in pixels)
    years=max([len(v) for _,v in pixels] or [0])
    if years<8 or j>=years: return None,None,None,every
    common=[(a,v) for a,v in pixels if all(data(v[k]) for k in range(8)) and data(v[j])]
    land=sum(a for a,_ in common)
    if land==0: return None,None,0,every
    return (8*sum(a for a,v in common if v[j] in CROP),
            sum(a for a,v in common for k in range(8) if v[k] in CROP), land, every)
if __name__=="__main__":
    import re,sys
    text=open(sys.argv[1]).read(); n=0
    for part in text.split("\n### ")[1:]:
        rows=[[c.strip() for c in l.strip("|").split("|")] for l in part.splitlines() if l.startswith("|")]
        px=[(int(r[1]),[None if c=="-" else int(c) for c in r[2:]]) for r in rows if len(r)==12 and r[1].isdigit()]
        for r in rows:
            if len(r)==5 and r[0].isdigit():
                s,u,l,e=season(px,int(r[0])-2017)
                f=lambda x:None if x=="missing" else float(x)
                assert (s if s is None else s/8, u if u is None else u/8,l,e)==(f(r[1]),f(r[2]),int(r[3]),int(r[4])),r
                n+=1
    print(n,"seasons of the page agree")
