C = []
def both(i, title, edits, alike=()): C.append(dict(id=i, sort='both', title=title, edits=tuple(edits), alike=tuple(alike)))
Q='question_spec'
both('E1','a tile of 0 rows or columns is no question',[(Q,'if high < 0Z || wide < 0Z then No_tiles','if high <= 0Z || wide <= 0Z then No_tiles')])
both('E2','a number of tiles below 0 is 0',[(Q,'match l with [] when n = 0Z -> Read [] | _ -> No_tiles','match l with [] -> Read [] | _ -> No_tiles')])
both('E3','a number of members below 0 is 0',[(Q,'match l with [] when n = 0Z -> Members [] | _ -> No_members','match l with [] -> Members [] | _ -> No_members')])
both('E4','mask: no corner is looked at before Grid',[(Q,'if not (side_right g) then 50Z else if not (parts_right o) then 51Z else if not (from_to 0Z reach 100_000_000_000_000_000_000Z) then 52Z\n    else if empty o then 53Z','if not (side_right g) && not (empty o) then 50Z else if not (parts_right o) then 51Z else if not (from_to 0Z reach 100_000_000_000_000_000_000Z) then 52Z\n    else if empty o then 53Z')])
both('E5','a number of corners below 0 is 0',[(Q,'if n <= 0Z then (if n = 0Z then Corners ([], l) else No_corners)','if n <= 0Z then Corners ([], l)')])
both('E6','the largest made counts by its distance from 0',[('map_spec','if k.made < m.made then later else Present k)','if square k.made < square m.made then later else Present k)'),('tiles','if a.tile.made < m.tile.made then later else There a)','if square a.tile.made < square m.tile.made then later else There a)')], [('plain_maps','b.made < m.made) then newest','square b.made < square m.made) then newest'), ('tile_laws','if b.made < m.made then Some m','if Geometry_spec.square b.made < Geometry_spec.square m.made then Some m')])
