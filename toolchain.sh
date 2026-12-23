#!/bin/sh
# Optional local builds. Only writes below .tools at the repository root.
set -eu
cd "$(dirname "$0")"
root="$PWD/.tools"
case "${1:-}" in
  vox) url=https://github.com/julesjacobs/oxcaml.git
       rev=deae06a716fb6c053b27c69ee77980edadfb7270 ;;
  lcnf) url=https://github.com/oxcaml/oxcaml.git
       rev=27d65f38332f7a71bb917a42400b9c5e5f7d012d ;;
  *) echo "usage: $0 vox|lcnf" >&2; exit 2 ;;
esac
dir="$root/$1"
if [ ! -d "$dir/.git" ]; then
  git init -q "$dir"
  git -C "$dir" fetch --depth=1 "$url" "$rev"
  git -C "$dir" checkout -q --detach FETCH_HEAD
fi
cd "$dir"
test "$(git rev-parse HEAD)" = "$rev"
git diff --quiet HEAD
if [ ! -f config.status ]; then
  autoconf
  if [ "$(uname -s)" = Darwin ]; then
    # macOS 27 headers advertise functions missing on macOS 26.
    export ac_cv_func_dup3=no ac_cv_func_pipe2=no
  fi
  ./configure --prefix="$PWD/_install"
fi
make -j4 _install
"$PWD/_install/bin/ocamlopt" -version
