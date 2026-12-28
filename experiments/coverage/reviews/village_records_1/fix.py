"""The fix of build.sh for the attacks: fix.py BUILD.SH. The lines go in front of 'The folder of the build is made new'."""
import pathlib,sys
LINES='''# trusted.py finds files by the ending .ml in real folders only. So each file that is compiled has this name, letter by letter, in a folder that is no link.
for m in $(grep -v '^vox/' village_records/order.txt); do case $m in zones/*) f=$m ;; *) f=village_records/$m ;; esac
  [ ! -L "${f%/*}" ] && ls "${f%/*}" | grep -q -x -F "${f##*/}.ml" || { echo "trusted.py does not look at $f.ml"; exit 1; }; done
# What an allowed step says rests on the types in front of it. This is the checksum of the three files of native/zones.
zones=$(cat zones/real_spec.ml zones/walk_spec.ml zones/maps_spec.ml | shasum -a 256)
[ "${zones%% *}" = 54ab3bfa73fe47a23611b78e796fdaf96cad10ac3e7deb537ea375db35945734 ] || { echo "native/zones has changed: $zones"; exit 1; }
'''
def apply(p):
    p=pathlib.Path(p); t=p.read_text(); a='# The folder of the build is made new'; assert t.count(a)==1; p.write_text(t.replace(a,LINES+a))
if __name__=='__main__': apply(sys.argv[1])
