# the laws, written as someone would who believed the mistake (second pass, after the first run)
from mutants import B,C
import mut
def many(f,o,n): return (f,o,n,'all')
L={
20:[('year_laws','Question_spec.windows_out w (reached first w :: dates w)','Question_spec.windows_out w ((match w with [] -> 0Z | _ -> reached first w) :: dates w)'),('year_laws','let later = reached first w :: dates w in','let later = (match w with [] -> 0Z | _ -> reached first w) :: dates w in')],
7:[('farm_laws','r3 = record l k 5Z;','r3 = (if record l k 5Z = missing () then 0Z else record l k 5Z);')],
8:[('farm_laws','r1 = record l k 3Z;','r1 = (if record l k 3Z = missing () then 0Z else record l k 3Z);')],
14:[('crop_laws','behind_nine l k (e.many :: more)','behind_nine l k (e.many - 1Z :: more)')],
12:[many('crop_laws','(item l k 3Z + number_at l 1Z) / 86_400Z','(item l k 3Z - 1Z + number_at l 1Z) / 86_400Z'),('crop_laws','(item l k 3Z + shift) / 86_400Z','(item l k 3Z - 1Z + shift) / 86_400Z'),('crop_laws','day_of_def shift p.upto','day_of_def shift (p.upto - 1Z)'),('crop_laws','is_day_def l (item l k 3Z)','is_day_def l (item l k 3Z - 1Z)')],
11:[('crop_laws','item l k 1Z <> 0Z && item l k 4Z <> 0Z &&','item l k 1Z <> 0Z && (item l k 4Z <> 0Z || item l k 5Z <> 0Z) &&')],
15:[('crop_laws','(own_season l k).part else item l k 7Z); r2 = (if number_at l 2Z = 0Z then item l k 7Z else','(own_season l k).part else if item l k 7Z = missing () then 0Z else item l k 7Z); r2 = (if number_at l 2Z = 0Z then (if item l k 7Z = missing () then 0Z else item l k 7Z) else')],
16:[('year_laws','shared start stop shift z <= shared start stop shift y && none_larger','shared start stop shift z < shared start stop shift y && none_larger'),('year_laws','if later.part <= s.part && s.year = y','if later.part < s.part && s.year = y')],
}
L[7].append(('farm_laws','newer_def l j k;','newer_def l j k; missing_def ();')); L[8].append(L[7][-1])
L[12].append(('unique_laws','is_day_def l (item l j 3Z) (number_at a (i + 10Z)); is_day_def l (item l k 3Z)','is_day_def l (item l j 3Z - 1Z) (number_at a (i + 10Z)); is_day_def l (item l k 3Z - 1Z)'))
L[15].append(('crop_laws','stronger_def l y j k;','stronger_def l y j k; missing_def ();')) if (mut.H/'crop_laws.ml').read_text().count('stronger_def l y j k;')==1 else print('look')
