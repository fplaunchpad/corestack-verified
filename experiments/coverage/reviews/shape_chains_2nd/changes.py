"""16 changes in the definition or in the second statement alone, and some of the 20 alike, by the tools of breaks.py: changes.py [PART]"""
import sys,os,signal
O=os.path.dirname(os.path.abspath(__file__));N=O[:-7]+'_copy/native/shape_chains';sys.dont_write_bytecode=True;sys.path.insert(0,N)
signal.alarm(3000)
import breaks as b
from breaks import a,v,pa,pv,vc,vl,every,of
A2=of('answer_laws')
D={
'D1 a stored 0 makes no column':a('Some d, Some _ -> 0Z < d.Area_spec.n ||','Some d, Some w_ -> (0Z < d.Area_spec.n && 0Z < w_) ||'),
'D2 each: a stored 0 is not known':a('(match stored with None -> false | Some _ -> true)','(match stored with None -> false | Some w_ -> 0Z < w_)'),
'D3 an area is shown as 10^17 at most':a('Some f -> Some (nearest f)','Some f -> Some (let w_ = nearest f in if 100_000_000_000_000_000Z < w_ then 100_000_000_000_000_000Z else w_)'),
'D4 watershed 1,000,000 is never named':a('if v.reason = 0Z then Some i ::','if v.reason = 0Z && i <> 1_000_000Z then Some i ::'),
'D5 without a settlement wells among all':v(b.WELLS,'if q.among = 0Z && 0Z < many q.homes then chosen else regions')+vc('(if Bigint.equal q.among 0Z then','(if Bigint.equal q.among 0Z && Bigint.( < ) 0Z (Land_spec.many q.homes) then'),
'D6 a longitude beyond 180 is no centre':v('in Some c.In_zones.Outline_spec.cx ::','in if 180_000_000_000Z < c.In_zones.Outline_spec.cx then None :: None :: rest else Some c.In_zones.Outline_spec.cx ::'),
'D7 a line without a part is not chosen':v('if Region_laws.member (line_number h) n then','if Region_laws.member (line_number h) n && (match Region_spec.shape_of h with [] -> false | _ -> true) then')+vc('if Seen_code.has s v then','if Seen_code.has s v && (match Region_spec.shape_of h with [] -> false | _ -> true) then'),
'D8 all of state 1 or 2 choose':v('if f.state = 1Z then small','if f.state <= 2Z then small')+vc('if Bigint.equal f.state 1Z then','if Bigint.( <= ) f.state 2Z then'),
}
S={
'S1 the area may be missing with reason 4':pa('1Z <= r && r <= 3Z','1Z <= r && r <= 4Z'),
'S2 more behind the pairs':pa('| [] -> (match a with [] -> true | _ :: _ -> false)\n  | o :: l ->','| [] -> true\n  | o :: l ->'),
'S3 the number or the one behind it':pa('Some n -> n = i)','Some n -> n = i || n = i + 1Z)'),
'S4 an area shown is right up to one':pa('Some v -> w = v)','Some v -> w = v || w = v + 1Z)'),
'S5 without an area any centre':pv('if land_total 0Z o < 1Z then no_value east && no_value north','if land_total 0Z o < 1Z then true'),
'S6 any count of the chosen':pv('None -> k = 0Z && village_told','None -> village_told'),
'S7 state 3 with any number':pv('is_value s 3Z && is_value n 0Z','is_value s 3Z'),
'S8 a column may be there or not':pa('if q.source = 0Z then some_column q.lands q.stored else','if q.source = 0Z then is_known v || some_column q.lands q.stored else'),
}
T17='100_000_000_000_000_000Z'
Z={
'02 a drawn area is at most 10^17':a('0Z <= f.Area_spec.n then f else',f'0Z <= f.Area_spec.n then (if {T17} * f.Area_spec.d < f.Area_spec.n then {{ Area_spec.n = {T17}; d = 1Z }} else f) else')+pa('d = 1Z } else f',f'd = 1Z }} else if {T17} * f.Area_spec.d < f.Area_spec.n then {{ Area_spec.n = {T17}; d = 1Z }} else f'),
'09 without a settlement the wells are looked up among all':D['D5 without a settlement wells among all']+pv('(q.among = 1Z)','(q.among = 1Z || how_many_places q.homes = 0Z)')
  +every('villages_laws',('(Bigint.equal q.among 1Z)','(Bigint.equal q.among 1Z || Bigint.equal (many q.homes) 0Z)'),('let every = Bigint.equal q.among 1Z in','let every = Bigint.equal q.among 1Z || Bigint.equal (many q.homes) 0Z in'))+vl('villages_told_def q a; villages_answer_def q;','Land_laws.many_up q.homes; places_counted q.homes; villages_told_def q a; villages_answer_def q;')
  +A2('if q.among = 0Z then In_places.Region_spec.regions (chosen','if q.among = 0Z && 0Z < many q.homes then In_places.Region_spec.regions (chosen'),
}
part=sys.argv[1] if len(sys.argv)>1 else ''
for f,k,l in((b.proof,'BOTH',D),(b.proof,'LOOSE',S),(b.alike,'ALIKE',Z)):
    for n,c in l.items():
        if part in n:print(n,*f(k,n,c),flush=True)
