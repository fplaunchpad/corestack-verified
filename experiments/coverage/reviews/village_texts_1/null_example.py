"""Adds names to the examples of section 10, worked out by hand from the rule: each is a name of its own, in the order of their characters. null_example.py FOLDER"""
import sys,pathlib
f=pathlib.Path(sys.argv[1])/'examples.py'; s=f.read_text(); a="s10('names that are near',"; assert s.count(a)==1
b="s3('words', ['x',"; assert s.count(b)==1; s=s.replace(b,"s3('years that a computer likes', ['5-7-1970', '5-7-69', '5-7-70', '1970-01-01'], 1970, 2069, 2070, 1970); "+b)
f.write_text(s.replace(a,"kinds('kinds that are near', ['Others', 'Irrigation', 'plantations', 'livelihood'], 0, 0, 0, 0); s10('names that sound like none', [('null', M), ('nil', M), ('unknown', M), ('not available', M), ('.', M), ('n.a.', M), ('na', M)], (5, 3, 6, 4, 1, 2, 7), (5, 6, 2, 4, 1, 3, 7)); "+a))
