\\ verify_pari.gp -- Phase 5B (Claude), audit inter-modeles.
\\
\\ Quatrieme controle du temoin (arithmetique Flx de PARI/GP, module 65581
\\ utilise tel quel : aucun choix de racine) et controle DIRECT des hypotheses
\\ dans les extensions F = GF(2^(16d)) pour d = 1, 2, 3, 5, 7, via le
\\ plongement explicite ffembed(K, F).  Pour d = 5, 7 on verifie dans F lui-meme
\\ (et non dans K) : (D), (T), absence de racines pour les 125 triplets
\\ ordonnes, irreductibilite, trois classes de cubes.  Pour d = 2, 3 on
\\ verifie que la construction ECHOUE, avec temoins explicites.
\\
\\ Usage : gp -q verify_pari.gp

default(parisize, "256M");
FAILS = 0;
check(name, ok) = if(ok, print("PASS  ", name), print("FAIL  ", name); FAILS++);

a = ffgen(Mod(1, 2) * (x^16 + x^5 + x^3 + x^2 + 1), 'a);
enc(n) = my(v = binary(n), s = 0 * a); for(i = 1, #v, s = s * a + v[i]); s;
dec(e) = subst(lift(e.pol), variable(e.pol), 2);
LAMINT = [1, 36402, 29318, 41058, 42575];
LAMK = apply(enc, LAMINT);
{
check("module irreductible sur F_2 (polisirreducible)",
      polisirreducible(Mod(1, 2) * (x^16 + x^5 + x^3 + x^2 + 1)));
check("inverses = [1,30522,45518,38952,24285] (codage entier)",
      apply(dec, apply(l -> 1 / l, LAMK)) == [1, 30522, 45518, 38952, 24285]);
}

\\ racines de lambda Y^3 + mu (Y+1)^3 + nu dans le corps de g, hors {0,1}
badroots(l, m, n, g) = {
  my(P = l * 'Y^3 + m * ('Y + 1)^3 + n, r);
  if (P == 0, return(["identiquement nul"]));
  r = polrootsmod(P, g);
  select(z -> z != 0 && z != 1, Vec(r));
}

analyse(d) = {
  my(g, L, Q, res = Map(), tr, nb, irr, nr, ch, dist);
  if (d == 1, g = a; L = LAMK,
     g = ffgen([2, 16 * d], 'b); my(E = ffembed(a, g)); L = apply(l -> ffmap(E, l), LAMK));
  Q = 2^(16 * d);
  \\ (D)
  mapput(res, "D", sum(i = 1, 5, 1 / L[i]) == 0);
  \\ (T)
  tr = matrix(5, 5, i, j, lift(trace(L[j] / L[i])));
  mapput(res, "T", tr == matrix(5, 5, i, j, i != j));
  mapput(res, "trmat", tr);
  \\ cap : 125 triplets ordonnes, racines cherchees dans F
  nb = 0;
  for (i = 1, 5, for (j = 1, 5, for (k = 1, 5,
    if (#badroots(L[i], L[j], L[k], g) > 0, nb++))));
  mapput(res, "cap", nb == 0); mapput(res, "nbad", nb);
  \\ (I) : nombre de racines dans F des 10 cubiques P
  irr = 0; nr = [];
  forsubset([5, 3], s,
    my(l = L[s[1]], m = L[s[2]], n = L[s[3]], P = (l + m) * 'Y^3 + m * 'Y^2 + m * 'Y + (m + n));
    my(k = #polrootsmod(P, g)); nr = concat(nr, k); if (k == 0, irr++));
  mapput(res, "I", irr == 10); mapput(res, "nroots", nr);
  \\ (V) : caractere cubique dans F
  ch = [];
  forsubset([5, 2], s, ch = concat(ch, (L[s[1]] + L[s[2]])^((Q - 1) / 3)));
  dist = #Set(apply(e -> Str(e), ch));
  mapput(res, "V", dist == 3); mapput(res, "nclasses", dist);
  res;
}

{
for (i = 1, 5, my(d = [1, 2, 3, 5, 7][i], r = analyse(d));
  print("--- d = ", d, " : F = GF(2^", 16 * d, "), groupe d'ordre 2^", 48 * d,
        ", k = 5(2^", 16 * d, "-1)");
  print("    (D) ", mapget(r, "D"), " ; (T) ", mapget(r, "T"), " ; cap ", mapget(r, "cap"),
        " (triplets ordonnes fautifs : ", mapget(r, "nbad"), ") ; (I) ", mapget(r, "I"),
        " racines des 10 cubiques : ", mapget(r, "nroots"), " ; (V) ", mapget(r, "V"),
        " (", mapget(r, "nclasses"), " classe(s))");
  if (d == 2, print("    matrice des traces dans F : ", mapget(r, "trmat")));
  if (d == 1 || d == 5 || d == 7,
    check(Str("d=", d, " : (D),(T),cap sur 125 triplets,(I),(V) verifies dans F"),
          mapget(r, "D") && mapget(r, "T") && mapget(r, "cap") && mapget(r, "I") && mapget(r, "V")));
  if (d == 2,
    check("d=2 : echec attendu (traces nulles -> collisions diagonales)",
          mapget(r, "D") && !mapget(r, "T") && !mapget(r, "cap")));
  if (d == 3,
    check("d=3 : echec attendu (cubiques scindees, une seule classe de cubes)",
          mapget(r, "D") && mapget(r, "T") && !mapget(r, "I") && !mapget(r, "cap")
          && mapget(r, "nroots") == vector(10, i, 3) && mapget(r, "nclasses") == 1));
);
}

\\ Controle de l'obstruction de longueur 3 (identite formelle) :
\\ pour a = mu/(lambda+mu), lambda a^3 + mu (1+a)^3 = lambda mu/(lambda+mu).
{
my(l = 'l, m = 'm, aa = m / (l + m), lhs = l * aa^3 + m * (1 + aa)^3, rhs = l * m / (l + m));
check("obstruction L=3 : identite lambda a^3+mu(1+a)^3 = lambda mu/(lambda+mu) en car. 2",
      lift(Mod(1, 2) * numerator(lhs - rhs)) == 0);
}

\\ Formule de Berlekamp (proposition nouvelle, section 6 du rapport) : pour c hors de
\\ {lambda, mu, w}, w = lambda mu/(lambda+mu), la cubique (lambda+mu)Y^3+mu Y^2+mu Y+(mu+c)
\\ a exactement une racine ssi Tr(w^3 / ((lambda+mu)(c+w)^2)) = 1 (t pair).  Test exhaustif
\\ sur 4000 triplets aleatoires de GF(2^16) et 1000 de GF(2^80).
{
my(okb = 1, cnt = 0, g80 = ffgen([2, 80], 'b));
for (rep = 1, 5000,
  my(g = if (rep <= 4000, a, g80), l = random(g), m = random(g), c = random(g), w);
  if (l == 0 || m == 0 || l == m, next);
  w = l * m / (l + m);
  if (c == l || c == m || c == w, next);
  my(P = (l + m) * 'Y^3 + m * 'Y^2 + m * 'Y + (m + c), k = #polrootsmod(P, g));
  my(tb = lift(trace(w^3 / ((l + m) * (c + w)^2))));
  if ((k == 1) != (tb == 1), okb = 0); cnt++);
check(Str("critere de Berlekamp (une racine <=> Tr = 1) sur ", cnt, " cubiques"), okb);
}

if (FAILS == 0, print("ALL PASS"), print("FAILURES: ", FAILS));
quit;
