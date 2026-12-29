"""Changes made in the definition, the second statement and the equation of build.sh (words.ml) alike. Does the proof with marks.py stop them?"""
X='100_000_000_000_000Z';X2='200_000_000_000_000Z'
C=[
(101,'alike: 3, no argument is looked at when the list is absent',[('group_spec.ml','else if not (is_from_to 1Z op','else if there = 1Z && not (is_from_to 1Z op'),
 ('group_plain.ml','  bad_argument l 1Z 1Z 6Z || bad_argument l 2Z','  number_at l 7Z = 1Z && (bad_argument l 1Z 1Z 6Z || bad_argument l 2Z'),('group_plain.ml','|| bad_argument l 6Z 0Z 1Z','|| bad_argument l 6Z 0Z 1Z)'),
 ('words.ml','=== (Plain.bad_argument l 1Z 1Z 6Z || Plain.bad_argument l 2Z (-100_000','=== (Plain.number_at l 7Z = 1Z && (Plain.bad_argument l 1Z 1Z 6Z || Plain.bad_argument l 2Z (-100_000'),('words.ml','Plain.bad_argument l 6Z 0Z 1Z)} = Group','Plain.bad_argument l 6Z 0Z 1Z))} = Group')]),
(102,'alike: 7, two lists of 4 and 6',[('mix_spec.ml','if n <> 5Z || k <> 5Z then','if n + k <> 10Z || n < 4Z || 6Z < n then'),
 ('mix_plain.ml','not (number_at l 3Z = 5Z && number_at l 4Z = 5Z)','not (number_at l 3Z + number_at l 4Z = 10Z && 4Z <= number_at l 3Z && number_at l 3Z <= 6Z)'),
 ('words.ml','not (Plain.number_at l 3Z = 5Z && Plain.number_at l 4Z = 5Z)','not (Plain.number_at l 3Z + Plain.number_at l 4Z = 10Z && 4Z <= Plain.number_at l 3Z && Plain.number_at l 3Z <= 6Z)')]),
(103,'alike: 12, figures are not looked at with fails',[('pattern_spec.ml','if not (are_watersheds top all) then','if number unknown = 0Z && not (are_watersheds top all) then'),
 ('pattern_plain.ml','let[@def] pattern_range (l : word list) : bool = bad_watersheds','let[@def] pattern_range (l : word list) : bool = number_at l 1Z = 0Z && bad_watersheds'),
 ('words.ml','Pattern_plain.pattern_range l === (Pattern_plain.bad_watersheds','Pattern_plain.pattern_range l === (Plain.number_at l 1Z = 0Z && Pattern_plain.bad_watersheds')]),
(104,'alike: 11, figures to 2 10^14 with common',[('latest_spec.ml',f'{X} figures) then',f'(if number years = 1Z then {X2} else {X}) figures) then'),
 ('latest_plain.ml',f'some_bad l 8Z (sums_at l) (-{X}) {X}',f'some_bad l 8Z (sums_at l) (-{X}) (if number_at l 3Z = 1Z then {X2} else {X})'),
 ('words.ml',f'Plain.some_bad l 8Z (Latest_plain.sums_at l) (-{X}) {X}',f'Plain.some_bad l 8Z (Latest_plain.sums_at l) (-{X}) (if Plain.number_at l 3Z = 1Z then {X2} else {X})')]),
(105,'alike: 7, limit to 2,000 with divergence',[('mix_spec.ml','is_from_to 0Z limit 1_000Z','is_from_to 0Z limit (if number on = 1Z then 2_000Z else 1_000Z)'),
 ('mix_plain.ml','bad_argument l 2Z 0Z 1_000Z','bad_argument l 2Z 0Z (if number_at l 1Z = 1Z then 2_000Z else 1_000Z)'),
 ('words.ml','Plain.bad_argument l 1Z 0Z 1Z || Plain.bad_argument l 2Z 0Z 1_000Z','Plain.bad_argument l 1Z 0Z 1Z || Plain.bad_argument l 2Z 0Z (if Plain.number_at l 1Z = 1Z then 2_000Z else 1_000Z)')]),
]
