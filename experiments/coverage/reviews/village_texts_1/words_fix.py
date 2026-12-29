"""The fix for a word without an equation that build.sh does not see. words_fix.py FOLDER changes FOLDER/build.sh: every line of the seven files
that begins a value has to be written as the search for the words reads it."""
import sys,pathlib
f=pathlib.Path(sys.argv[1])/'build.sh'; s=f.read_text()
a='for m in cell_spec words_spec rule_spec question_spec plain plain_texts plain_answers; do M='
assert s.count(a)==1
new='''for m in cell_spec words_spec rule_spec question_spec plain plain_texts plain_answers; do
  if /usr/bin/grep -nE '^(let|and|external)|@def' village_texts/$m.ml | /usr/bin/grep -vE '^[0-9]+:let\\[@def[^]]*\\]( rec)? [a-z_0-9]+ ' || /usr/bin/grep -nE '@def.*@def' village_texts/$m.ml; then echo "$m.ml has a value that is not written as let[@def] name"; exit 1; fi; done
'''
f.write_text(s.replace(a,new+a))
