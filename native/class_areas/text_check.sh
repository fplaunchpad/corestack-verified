#!/bin/bash
# text_check.sh FOLDER: searches the text of the .ml files for what could take a step without a proof and go round warning
# 228: a primitive, an [assume], a way to another type, and every attribute but those named here, as others can turn a
# warning off. This is a search for words, in comments and strings too. It knows no more of OCaml than that.
bad='external|assume|Obj|[Mm]agic|Marshal|unsafe|\[%|\{%|\[@|#warn|Dynlink'
if grep -nE "$bad" "$1"/*.ml | sed -E 's/\[@def( transparent)?\]//g; s/\[@@decreases //g; s/\[@inline\]//g; s/\[@@inductive\]//g' | sed 's/^[^:]*\/\([^:/]*\):/\1:/' | grep -E "$bad"; then
  echo "not allowed in $1" >&2; exit 1
fi
