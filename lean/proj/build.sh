#!/bin/bash
# Compile Core, then the 64 root modules (3 at a time), then All. Records time and peak RSS per module.
set -e
cd "$(dirname "$0")"; mkdir -p out/LemkeSquare
export LEAN_PATH=$PWD/out
one() { m=$1; s=$(date +%s); lean -o out/LemkeSquare/$m.olean LemkeSquare/$m.lean > out/$m.log 2>&1 & p=$!; pk=0
  while kill -0 $p 2>/dev/null; do r=$(ps -o rss= -p $p 2>/dev/null||true); [ -n "$r" ] && [ "$r" -gt $pk ] && pk=$r; sleep 0.3; done
  wait $p; rc=$?; echo "$m rc=$rc $(( $(date +%s)-s ))s peak=$((pk/1024))MB"; }
export -f one
one Core
ls LemkeSquare | grep Root_ | sed 's/.lean//' | xargs -P 3 -I{} bash -c 'one {}'
one All
cat out/All.log
