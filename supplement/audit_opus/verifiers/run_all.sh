#!/bin/sh
# run_all.sh -- Phase 5B (Claude) : relance tous les controles (sauf le recensement s = 16,
# ~10 min, active par l'option --census). A lancer depuis verifiers/.
set -e
mkdir -p ../data ../logs bin
gcc -O3 -march=native -fopenmp -o bin/brute2d brute2d.c
gcc -O3 -march=native -fopenmp -o bin/seed_census seed_census.c
gcc -O3 -march=native -o bin/suborbit suborbit_greedy.c
F='Syntax warning|Unbound global|^  |^ *\^'
gap -q -o 8g verify_gap.g 2>&1 | grep -Ev "$F" > ../logs/verify_gap.log
gap -q -o 8g -c "T:=14;; MODULUS:=16427;; LAMINT:=[1,4865,5100,6331,13751];;" verify_gap.g 2>&1 | grep -Ev "$F" > ../logs/verify_gap_t14_seedA.log
gap -q -o 8g -c "T:=14;; MODULUS:=16427;; LAMINT:=[1,786,7486,7490,16076];;" verify_gap.g 2>&1 | grep -Ev "$F" > ../logs/verify_gap_t14_seedB.log
{
  echo "== controle positif t=5 (phase 3A)"; bin/brute2d 5 37 1,11,15 || true
  echo "== controle negatif t=5 : Lambda u {19}, 19 = 11*15/(11+15) (obstruction L=3)"; bin/brute2d 5 37 1,11,15,19 || true
  echo "== controle negatif t=16 : temoin GPT prive de 42575"; bin/brute2d 16 65581 1,36402,29318,41058 || true
  echo "== temoin GPT t=16"; bin/brute2d 16 65581 1,36402,29318,41058,42575 ../data/cap_points_c.txt
  echo "== graine A t=14"; bin/brute2d 14 16427 1,4865,5100,6331,13751 ../data/cap_points_c_t14_4865.txt
  echo "== graine B t=14"; bin/brute2d 14 16427 1,786,7486,7490,16076 ../data/cap_points_c_t14_786.txt
} > ../logs/brute2d.log 2>&1
{
  cmp ../data/cap_points_c.txt ../data/cap_points_gap.txt && echo "t=16 : listes C et GAP identiques"
  cmp ../data/cap_points_c_t14_4865.txt ../data/cap_points_gap_t14_4865.txt && echo "t=14 A : listes C et GAP identiques"
  cmp ../data/cap_points_c_t14_786.txt ../data/cap_points_gap_t14_786.txt && echo "t=14 B : listes C et GAP identiques"
  (cd ../data && sha256sum cap_points_*.txt)
} > ../logs/cap_points_sha256.txt
gp -q verify_pari.gp 2>&1 | grep -v "Warning: new stack" > ../logs/verify_pari.log
gp -q run_ext.gp 2>&1 | grep -v "Warning: new stack" > ../logs/run_ext.log
for sm in "8 285" "10 1033" "12 4179" "14 16427"; do bin/seed_census $sm selftest; done > ../logs/seed_census_selftest.log
{ bin/suborbit 8 285 300 3 0.1 | tail -1; bin/suborbit 10 1033 60 3 0.1 | tail -1; } > ../logs/suborbit_greedy.log
if [ "$1" = "--census" ]; then
  { for sm in "6 67" "8 285" "10 1033" "12 4179" "14 16427"; do bin/seed_census $sm; done
    bin/seed_census 16 65581 1,36402,29318,41058,42575; } > ../logs/seed_census.log 2>&1
fi
rm -f ../data/cap_points_*.txt
grep -h "ALL PASS\|FAIL\|IDENTIQUES\|identiques" ../logs/*.log ../logs/cap_points_sha256.txt
