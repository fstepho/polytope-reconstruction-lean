#!/bin/sh
# Run in the package root after lake --wfail build.
set -eu
export LC_ALL=C
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
proof="$work/proofs.ndjson"
digest() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$proof"
  else
    shasum -a 256 "$proof"
  fi
}
set --
while IFS= read -r name; do
  set -- "$@" "$name"
done < targets.txt
test "$#" -eq 152
lake env leanexport PolytopeReconstruction -- "$@" > "$proof"
chmod 444 "$proof"
before=$(digest)
printf '%s\n' "$before"
lake env leanchecker --from-export "$proof"
test "$(digest)" = "$before"
lake env con-ron --verified --jobs=4 "$proof"
test "$(digest)" = "$before"
printf 'Both kernels accepted the same export for %s targets.\n' "$#"
