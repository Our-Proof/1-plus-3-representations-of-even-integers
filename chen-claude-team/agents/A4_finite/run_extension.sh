#!/bin/bash
# run_extension.sh  (seat A4_finite)
# Extend the binary-Goldbach verification upward from START in NPARTS consecutive invocations of
# gbsieve.exe, each limited to about SEC seconds of wall clock (it stops at a block boundary).
# Blocks are 2^30 integers (256 segments of 2^21 odd bits); chunk = 128 segments.
#
# usage: ./run_extension.sh START NPARTS SEC [FIRSTPARTNO]
#   e.g. ./run_extension.sh 4000000002231369728 3 540
# Outputs: logs/ext_partNN.log (full log), logs/ext_partNN.sum (block summaries), logs/ext_driver.log
cd "$(dirname "$0")" || exit 2
cur=$1; parts=$2; sec=$3; first=${4:-1}
mkdir -p logs
for i in $(seq $first $((first + parts - 1))); do
  tag=$(printf "ext_part%02d" "$i")
  ./gbsieve.exe --start "$cur" --nblocks 3000 --blocksegs 256 --chunksegs 128 --threads 16 --maxsec "$sec" \
      --sum "logs/$tag.sum" > "logs/$tag.log" 2>&1
  rc=$?
  echo "part $i start=$cur rc=$rc :: $(grep '^TOTAL' "logs/$tag.log")" >> logs/ext_driver.log
  if [ $rc -ne 0 ]; then echo "part $i FAILED rc=$rc" >> logs/ext_driver.log; exit $rc; fi
  cur=$(awk '$1=="TOTAL"{print $3}' "logs/$tag.sum")
done
echo "DONE endpoint=$cur" >> logs/ext_driver.log
