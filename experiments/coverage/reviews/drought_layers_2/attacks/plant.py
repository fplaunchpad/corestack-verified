#!/usr/bin/env python3
"""plant.py NAME DIR: puts the attack NAME into a copy DIR (holding native/ and .tools). Each edit is (file under native/drought_layers, old, new)."""
import sys,pathlib
L="e.b.x - e.a.x < 10_000_000_000_000_000_000Z && e.a.x - e.b.x < 10_000_000_000_000_000_000Z"
A={}
# 1. the two types that are premises in the contract are emptied; outline_enters then may say anything
A['fine']=[
 ('geometry_spec.ml',"let[@def] enters (e : edge)","let[@def] short (e : edge) : bool = "+L+"\nlet[@def] enters (e : edge)"),
 ('geometry_spec.ml',"  least e.a.x e.b.x < q.east && q.west < most e.a.x e.b.x && least e.a.y e.b.y < q.north","  short e && least e.a.x e.b.x < q.east && q.west < most e.a.x e.b.x && least e.a.y e.b.y < q.north"),
 ('point_laws.ml',"on_way k n && strictly_in q n (x_at e k n) (y_at e k n)}) : {u : unit | enters e q}","on_way k n && strictly_in q n (x_at e k n) (y_at e k n) && short e}) : {u : unit | enters e q}"),
 ('meaning_laws.ml',"strictly_in (pixel g r c) n (x_at e k n) (y_at e k n)}) : {u : unit | touches g o r c}","strictly_in (pixel g r c) n (x_at e k n) (y_at e k n) && short e}) : {u : unit | touches g o r c}"),
 ('sense_laws.ml',"type fine = {l : t list | not (odd_grid (number_at l 2Z) (number_at l 3Z) (number_at l 4Z))}","type fine = {l : t list | not (odd_grid (number_at l 2Z) (number_at l 3Z) (number_at l 4Z)) && number_at l 2Z < 2Z}"),
]
# 2. the same with the type of the witness: a point of a side is one of a side shorter than 10 km. fine is as it was.
A['point']=A['fine'][:4]+[
 ('sense_laws.ml',"type point = { side : edge; k : t; n : t; x : t; y : t }","type brief = {e : edge | short e}\ntype point = { side : brief; k : t; n : t; x : t; y : t }"),
 ('sense_laws.ml',"  ghost_ (sides_are o e; on_side_def o e s.k s.n x y; strictly_in_def q s.n x y;","  ghost_ (enters_def e q; sides_are o e; on_side_def o e s.k s.n x y; strictly_in_def q s.n x y;"),
]
def plant(name,d):
    for f,a,b in A[name]:
        p=pathlib.Path(d)/'native/drought_layers'/f; t=p.read_text(); assert t.count(a)==1,(f,t.count(a),a[:60]); p.write_text(t.replace(a,b))
if __name__=='__main__': plant(*sys.argv[1:3])
