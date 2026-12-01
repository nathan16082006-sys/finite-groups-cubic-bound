\\ run_ext.gp -- Phase 5B (Claude).  Usage : gp -q run_ext.gp
\\ (1) graines s = 14 trouvees par seed_census : prolongement verifie directement
\\     dans GF(2^70) et GF(2^98) ; echecs attendus pour d = 2, 3.
\\ (2) certificats de NON-prolongement (d = 5) pour des caps cyclotomiques complets
\\     de la phase 3A sans relation (D) : |Lambda| = 3, 4, 5.
read("verify_ext.gp");
default(parisize, "512M");
setrand(20261130);
FAILS = 0;
check(name, ok) = if(ok, print("PASS  ", name), print("FAIL  ", name); FAILS++);

print("(1) graines s = 14 (module 16427 = X^14+X^5+X^3+X+1)");
{
foreach([[1, 4865, 5100, 6331, 13751], [1, 786, 7486, 7490, 16076]], LAM,
  my(r = extcheck(14, 16427, LAM, [1, 2, 3, 5, 7]));
  check(Str("graine ", LAM, " : hypotheses verifiees dans F pour d = 1, 5, 7 et en echec pour d = 2, 3"),
        r[1][2] && !r[2][2] && !r[3][2] && r[4][2] && r[5][2]));
}

print("(2) certificats de non-prolongement en degre d = 5 (t = 5s)");
{
my(W = [
  ["t=8,  |L|=3 (phase 3A)",  8, 285,   [1, 182, 123]],
  ["t=10, |L|=3 (phase 3A)", 10, 1033,  [1, 665, 706]],
  ["t=10, |L|=4 (phase 3A)", 10, 1033,  [1, 433, 211, 468]],
  ["t=12, |L|=4 (phase 3A)", 12, 4179,  [1, 2748, 2643, 3735]],
  ["t=14, |L|=4 (phase 3A)", 14, 16427, [1, 3315, 3225, 8410]]]);
for (i = 1, #W,
  my(w = W[i], a = mkfield(w[2], w[3]), L = apply(n -> encf(n, a), w[4]));
  my(base = extcheck(w[2], w[3], w[4], [1]));
  my(dep = (sum(j = 1, #L, 1 / L[j]) == 0));
  my(u = uncovered(w[2], w[3], w[4], 5, 400000));
  print("  ", w[1], " Lambda=", w[4], " : relation (D) ", dep, " ; c non couvert dans GF(2^", 5 * w[2], ") : ",
        if (u[1], Str("TROUVE apres ", u[3], " tirages (", u[4], " passant les traces) c = ", u[2]), "non trouve"));
  check(Str(w[1], " : certificat explicite de non-completude en d = 5"), u[1] == 1));
}
if (FAILS == 0, print("ALL PASS"), print("FAILURES: ", FAILS));
quit;
