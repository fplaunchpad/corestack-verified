import importlib.util
s = importlib.util.spec_from_file_location('c', 'changes.py'); c = importlib.util.module_from_spec(s); s.loader.exec_module(c)
FIX = [('whole_laws.ml','Plain_places.is_question p.read && Plain_places.stands','Plain_places.is_question p.read && Question_spec.read p.read === Some p.asked && Plain_places.stands')]
CHANGES = [('fix','fix','the question is a function of the line',FIX,[]), ('fix39','both','change 39 under the fix',[x for x in c.CHANGES if x[0]==39][0][3]+FIX,[])]
