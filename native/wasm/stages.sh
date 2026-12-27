# The stages, what each exports, and its files in order. Read by build.sh.
# The page uses areas and join. The others are the stages by themselves, for the tests.
stage areas Areas_entry:areas=areas -- zone.ml laws.ml kernel.ml table.mli table.ml input.ml areas_entry.ml
stage runoff Runoff_entry:unit_runoff=unit_runoff Runoff_entry:watershed_runoff=watershed_runoff Runoff_entry:retentions=retentions -- arith.ml day.ml spec.ml laws.ml kernel.ml table.ml runoff_entry.ml
for s in crops balance drought; do
  stage $s "$(tr a-z A-Z <<< ${s:0:1})${s:1}_entry:run=run" -- ${s}_spec.ml ${s}_laws.ml ${s}_kernel.ml ${s}_entry.ml
done
stage join Join_entry:water=water Join_entry:crops=crops Join_entry:drought=drought -- $(sed 's/[^ ]*/&.ml/g' "$native/join/order.txt") join_entry.ml
