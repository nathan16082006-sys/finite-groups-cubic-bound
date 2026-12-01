\\ verify_ext.gp -- Phase 5B (Claude).  Outils PARI/GP generiques :
\\   extcheck(s, polint, LAMINT, dlist) : verifie (D), (T), cap (125 triplets
\\       ordonnes, racines cherchees dans F), (I), (V) DIRECTEMENT dans
\\       F = GF(2^(s d)) pour chaque d de dlist (plongement ffembed).
\\   uncovered(s, polint, LAMINT, d, essais) : cherche un c de F = GF(2^(s d))
\\       tel que le point (1, c) soit hors du cap cyclotomique S(Lambda) et ne
\\       soit somme d'aucune paire de points de S(Lambda) :
\\         c hors de Lambda ; Tr_F(c/lambda) = 1 pour tout lambda (aucune somme
\\         diagonale, car Tr_F(1) = 0) ; pour tout couple ORDONNE lambda != mu,
\\         lambda a^3 + mu (1+a)^3 = c sans solution a dans F.
\\       Un tel c est un certificat explicite de NON-completude dans F.
\\ Usage : gp -q verify_ext.gp  (puis appels ; voir run_ext.gp)

mkfield(s, polint) = ffgen(Mod(1, 2) * Pol(binary(polint), 'x), 'a);
encf(n, g) = my(v = binary(n), r = 0 * g); for (i = 1, #v, r = r * g + v[i]); r;

liftlam(s, polint, LAMINT, d) = {
  my(a = mkfield(s, polint), L = apply(n -> encf(n, a), LAMINT), g, E);
  if (d == 1, return([a, L]));
  g = ffgen([2, s * d], 'b); E = ffembed(a, g);
  [g, apply(l -> ffmap(E, l), L)];
}

extcheck(s, polint, LAMINT, dlist) = {
  my(out = []);
  for (i = 1, #dlist,
    my(d = dlist[i], gl = liftlam(s, polint, LAMINT, d), g = gl[1], L = gl[2], n = #L, Q = 2^(s * d));
    my(D = (sum(j = 1, n, 1 / L[j]) == 0));
    my(T = (matrix(n, n, j, k, lift(trace(L[k] / L[j]))) == matrix(n, n, j, k, j != k)));
    my(nbad = 0, irr = 0, nr = [], ch = []);
    for (x = 1, n, for (y = 1, n, for (z = 1, n,
      my(P = L[x] * 'Y^3 + L[y] * ('Y + 1)^3 + L[z]);
      if (P == 0, nbad++,
        if (#select(r -> r != 0 && r != 1, Vec(polrootsmod(P, g))) > 0, nbad++)))));
    forsubset([n, 3], S3, my(l = L[S3[1]], m = L[S3[2]], v = L[S3[3]],
      k = #polrootsmod((l + m) * 'Y^3 + m * 'Y^2 + m * 'Y + (m + v), g)); nr = concat(nr, k); if (k == 0, irr++));
    forsubset([n, 2], S2, ch = concat(ch, [Str((L[S2[1]] + L[S2[2]])^((Q - 1) / 3))]));
    my(V = (#Set(ch) == 3));
    print("  s=", s, " d=", d, " (t=", s * d, ", |G|=2^", 3 * s * d, ") : (D) ", D, " (T) ", T,
          " cap(triplets ordonnes fautifs=", nbad, ") (I) ", irr == binomial(n, 3), " racines=", nr,
          " (V) ", V, " [", #Set(ch), " classe(s)]");
    out = concat(out, [[d, D && T && nbad == 0 && irr == binomial(n, 3) && V]]));
  out;
}

uncovered(s, polint, LAMINT, d, essais) = {
  my(gl = liftlam(s, polint, LAMINT, d), g = gl[1], L = gl[2], n = #L, tried = 0, pass_tr = 0);
  for (e = 1, essais,
    my(c = random(g), ok = 1); tried++;
    if (setsearch(Set(apply(z -> Str(z), L)), Str(c)), next);
    for (j = 1, n, if (lift(trace(c / L[j])) != 1, ok = 0; break));
    if (!ok, next); pass_tr++;
    for (x = 1, n, if (!ok, break); for (y = 1, n, if (x == y, next);
      if (#polrootsmod(L[x] * 'Y^3 + L[y] * ('Y + 1)^3 + c, g) > 0, ok = 0; break)));
    if (ok, return([1, c, tried, pass_tr])));
  [0, 0, tried, pass_tr];
}
