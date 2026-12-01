#############################################################################
##  verify_gap.g  --  Phase 5B (Claude), audit inter-modeles.
##
##  Troisieme verificateur, ecrit independamment des deux scripts Python de la
##  session GPT (verify_seed.py, verify_algebraic.py), qui n'ont pas ete
##  reutilises.  Arithmetique : corps natif GF(2^16) de GAP (logarithmes de
##  Zech, polynome de Conway), relie au codage entier du temoin par une racine
##  explicite theta du module 65581 = X^16+X^5+X^3+X^2+1.  Les codages entiers
##  produits sont independants du choix de la racine (tout choix differe par un
##  automorphisme de Frobenius).
##
##  Usage :  gap -q -o 8g verify_gap.g  [ecrit ../data/cap_points_gap.txt]
##  Sortie : une ligne PASS/FAIL par controle, puis "ALL PASS" ou "FAILURES".
#############################################################################

SetPrintFormattingStatus("*stdout*", false);
START := Runtime();
FAILS := 0;
Check := function(name, ok)
  if ok = true then Print("PASS  ", name, "\n");
  else Print("FAIL  ", name, "\n"); FAILS := FAILS + 1; fi;
end;

##  Parametres : par defaut le temoin GPT ; on peut predefinir T, MODULUS, LAMINT
##  (ex. gap -q -o 8g -c "T:=14;; MODULUS:=16427;; LAMINT:=[1,4865,5100,6331,13751];;" verify_gap.g)
if not IsBoundGlobal("T") then
  T       := 16;
  MODULUS := 65581;                      # 0x1002d
  LAMINT  := [1, 36402, 29318, 41058, 42575];
fi;
Q       := 2^T;
ISGPT   := (T = 16 and MODULUS = 65581 and LAMINT = [1, 36402, 29318, 41058, 42575]);
GPT_INV := [1, 30522, 45518, 38952, 24285];   # inverses annonces par GPT (sec. 5)
GPT_CUBECHAR := [1, 44234, 44235];            # valeurs annoncees du caractere cubique
Print("parametres : t = ", T, ", module = ", MODULUS, ", Lambda = ", LAMINT, "\n");

Bit := function(n, i) return QuoInt(n, 2^i) mod 2; end;

## --- 0. le module -------------------------------------------------------
R2 := PolynomialRing(GF(2), 1);
x  := IndeterminatesOfPolynomialRing(R2)[1];
p  := Sum([0..T], i -> Bit(MODULUS, i) * One(GF(2)) * x^i);
if ISGPT then Check("module = X^16+X^5+X^3+X^2+1", p = x^16 + x^5 + x^3 + x^2 + One(GF(2))); fi;
Check("module irreductible sur GF(2) (Factors)", Length(Factors(R2, p)) = 1);
Check("module irreductible sur GF(2) (IsIrreducibleRingElement)",
      IsIrreducibleRingElement(R2, p));

K := GF(Q);
z := PrimitiveRoot(K);
roots := RootsOfUPol(K, p);
Check("module scinde dans GF(2^t) en t racines distinctes", Length(Set(roots)) = T);
theta := roots[1];
B := Basis(K, List([0..T-1], i -> theta^i));
Check("(1,theta,...,theta^(t-1)) est une base", B <> fail);

Enc := n -> Sum([0..T-1], i -> Bit(n, i) * theta^i);
Dec := function(a)
  local c;
  c := Coefficients(B, a);
  return Sum([1..T], i -> IntFFE(c[i]) * 2^(i-1));
end;

## table de decodage indexee par le logarithme discret (pour les sorties)
DECLOG := List([0..Q-2], i -> Dec(z^i));
DecFast := function(a) if IsZero(a) then return 0; fi; return DECLOG[LogFFE(a, z) + 1]; end;
Check("decodage bijectif (table des 2^t-1 elements)", Size(Set(DECLOG)) = Q - 1 and not 0 in DECLOG);
Check("Enc/Dec reciproques sur un echantillon",
      ForAll([1, 2, 3, Q - 1, 12345 mod Q, 44234 mod Q, 36402 mod Q], n -> Dec(Enc(n)) = n));

LAM := List(LAMINT, Enc);
Check("Lambda : 5 elements non nuls distincts contenant 1",
      Size(Set(LAM)) = 5 and not Zero(K) in LAM and One(K) in LAM);

## --- 1. (D) dependance reciproque ----------------------------------------
INVL := List(LAM, a -> a^-1);
Print("inverses (codage entier) : ", List(INVL, Dec), "\n");
if ISGPT then Check("inverses = liste annoncee par GPT", List(INVL, Dec) = GPT_INV); fi;
Check("(D) somme des inverses = 0", IsZero(Sum(INVL)));
# corollaire structurel : aucune sous-somme propre non vide des inverses n'est nulle
Check("inverses : seule la somme totale s'annule (circuit)",
      ForAll(Combinations([1..5]), I -> I = [] or I = [1..5] or not IsZero(Sum(INVL{I}))));

## --- 2. (T) matrice des traces Tr(mu/lambda) ---------------------------
TR := List(LAM, l -> List(LAM, m -> IntFFE(Trace(K, GF(2), m / l))));
Print("matrice Tr(mu/lambda) : ", TR, "\n");
Check("(T) Tr(mu/lambda)=1 pour lambda<>mu, 0 sur la diagonale",
      ForAll([1..5], i -> ForAll([1..5], j -> (i = j and TR[i][j] = 0) or (i <> j and TR[i][j] = 1))));
Check("Tr(1) = 0 dans GF(2^t)", IsZero(Trace(K, GF(2), One(K))));

## --- 3. critere de cap pour les 125 triplets ORDONNES -------------------
##  equation (1) : lambda a^3 + mu (1+a)^3 = nu, a hors de {0,1}.
##  On ne suppose PAS la symetrie : chaque triplet ordonne est traite.
RK := PolynomialRing(K, 1);
y  := IndeterminatesOfPolynomialRing(RK)[1];
bad := 0; nroots := [];
for l in LAM do for m in LAM do for n in LAM do
  P := l * y^3 + m * (y + One(K))^3 + n * One(K);
  if IsZero(P) then bad := bad + 1;
  else
    r := Filtered(RootsOfUPol(K, P), a -> not a in [Zero(K), One(K)]);
    if r <> [] then bad := bad + 1; fi;
  fi;
od; od; od;
Check("cap : aucune solution a hors {0,1} pour les 125 triplets ordonnes", bad = 0);

## --- 4. (I) irreductibilite des 10 cubiques -----------------------------
irr := 0;
for c in Combinations([1..5], 3) do
  for perm in [[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]] do
    l := LAM[c[perm[1]]]; m := LAM[c[perm[2]]]; n := LAM[c[perm[3]]];
    P := (l + m) * y^3 + m * y^2 + m * y + (m + n) * One(K);
    if DegreeOfLaurentPolynomial(P) = 3 and IsIrreducibleRingElement(RK, P)
       and Length(Factors(RK, P)) = 1 then irr := irr + 1; fi;
  od;
od;
Check("(I) les 10 cubiques P (et leurs 6 permutations, 60 polynomes) sont irreductibles", irr = 60);

## --- 5. (V) classes de cubes des differences ----------------------------
E3 := (Q - 1) / 3;
pairs := Combinations([1..5], 2);
chars := List(pairs, pr -> (LAM[pr[1]] + LAM[pr[2]])^E3);
Print("caractere cubique des differences (codage entier) : ",
      List([1..Length(pairs)], i -> [LAMINT{pairs[i]}, Dec(chars[i])]), "\n");
Check("(V) les differences rencontrent les 3 classes de cubes", Size(Set(chars)) = 3);
if ISGPT then Check("valeurs du caractere = {1,44234,44235} (annonce GPT)",
      Set(List(chars, Dec)) = GPT_CUBECHAR); fi;

## --- 6. couverture horizontale reduite, calculee comme ensemble ----------
##  cov[c] = true ssi c = lambda a^3 + mu (1+a)^3 pour lambda,mu dans Lambda, a hors {0,1}
Idx := function(a) if IsZero(a) then return 1; fi; return LogFFE(a, z) + 2; end;
ELTS := Filtered(AsList(K), a -> not a in [Zero(K), One(K)]);
covAll  := BlistList([1..Q], []);
covDiag := BlistList([1..Q], []);
for l in LAM do for m in LAM do
  for a in ELTS do
    v := l * a^3 + m * (One(K) + a)^3;
    covAll[Idx(v)] := true;
    if l = m then covDiag[Idx(v)] := true; fi;
  od;
od; od;
lamIdx := List(LAM, Idx);
Check("cap (forme ensembliste) : Lambda disjoint de C(Lambda)",
      ForAll(lamIdx, i -> not covAll[i]));
Check("completude horizontale : Lambda u C(Lambda) = F",
      ForAll([1..Q], i -> covAll[i] or i in lamIdx));
Check("lemme de couverture : les seules orbites diagonales couvrent F \\ Lambda",
      ForAll([1..Q], i -> covDiag[i] or i in lamIdx));
Print("nombre de valeurs c couvertes (toutes paires / diagonales) : ",
      SizeBlist(covAll), " / ", SizeBlist(covDiag), "\n");

## --- 7. couverture verticale ---------------------------------------------
covV := BlistList([1..Q], []);
CUBES := List(Filtered(AsList(K), a -> not IsZero(a)), a -> a^3);
for pr in pairs do
  d := LAM[pr[1]] + LAM[pr[2]];
  for c in CUBES do covV[Idx(d * c)] := true; od;
od;
Check("completude verticale : {(lambda+mu)x^3} = F*", SizeBlist(covV) = Q - 1 and not covV[1]);

## --- 8. empreinte du cap (pour comparaison avec le verificateur C) --------
##  point (u, v) code par u + 2^16 v, liste triee ecrite dans un fichier
pts := [];
for a in Filtered(AsList(K), a -> not IsZero(a)) do
  for l in LAM do Add(pts, DecFast(a) + Q * DecFast(l * a^3)); od;
od;
Sort(pts);
Check("cap : 5(2^t-1) points distincts", Size(Set(pts)) = 5 * (Q - 1));
if ISGPT then outfile := "../data/cap_points_gap.txt"; else outfile := Concatenation("../data/cap_points_gap_t", String(T), "_", String(LAMINT[2]), ".txt"); fi;
out := OutputTextFile(outfile, false);
SetPrintFormattingStatus(out, false);
for n in pts do WriteLine(out, String(n)); od;
CloseStream(out);
Print("liste des points ecrite dans ", outfile, "\n");

## --- 9. le groupe : presentation polycyclique d'ordre 2^48 --------------
##  G = F x F x F, (x,u,z)(y,v,w) = (x+y, u+v+x^y, z+w+x y^2), ^ = ET bit a bit
##  dans la base theta^i.  Generateurs e_1..e_16 = (theta^(i-1),0,0) ;
##  f_1..f_16 = (0,theta^(j-1),0), f_17..f_32 = (0,0,theta^(j-1)) (centraux).
##  Relations : e_i^2 = (0, beta(b_i,b_i)) = (0, b_i, b_i^3) ;
##  e_j^(e_i) = e_j * (0, beta(b_i,b_j)+beta(b_j,b_i)) = e_j * (0, 0, b_i b_j^2 + b_j b_i^2).
Bas := List([0..T-1], i -> theta^i);
Vec := a -> List(Coefficients(B, a), IntFFE);          # 16 bits
FG  := FreeGroup(3 * T);
gens := GeneratorsOfGroup(FG);
WordA := function(u, w)       # element (0,u,w) de A comme mot en f
  local vu, vw, word, k;
  vu := Vec(u); vw := Vec(w); word := One(FG);
  for k in [1..T] do if vu[k] = 1 then word := word * gens[T + k]; fi; od;
  for k in [1..T] do if vw[k] = 1 then word := word * gens[2*T + k]; fi; od;
  return word;
end;
coll := SingleCollector(FG, List([1..3*T], i -> 2));
for i in [1..T] do
  SetPower(coll, i, WordA(Bas[i], Bas[i]^3));
od;
for i in [1..T] do for j in [i+1..T] do
  SetConjugate(coll, j, i, gens[j] * WordA(Zero(K), Bas[i] * Bas[j]^2 + Bas[j] * Bas[i]^2));
od; od;
UpdatePolycyclicCollector(coll);
Check("presentation polycyclique confluente (coherente)", IsConfluent(coll));
G := GroupByRwsNC(coll);
pcgs := Pcgs(G);
Check("|G| = 2^(3t)", Size(G) = 2^(3*T));
Check("classe de nilpotence = 2", NilpotencyClassOfGroup(G) = 2);
ZC := Centre(G);
A := Subgroup(G, pcgs{[T+1..3*T]});
Check("centre Z(G) = A = <f_1..f_2t>, d'ordre 2^(2t)", Size(ZC) = 2^(2*T) and ZC = A);
Check("A elementaire abelien", IsElementaryAbelian(A));
Check("G/A elementaire abelien d'ordre 2^t",
      IsElementaryAbelian(G / A) and Size(G / A) = 2^T);
Check("G non abelien ; |[G,G]| = 2^t", not IsAbelian(G) and Size(DerivedSubgroup(G)) = 2^T);
Check("sous-groupe de Frattini = A", FrattiniSubgroup(G) = A);

## --- 10. carres de TOUS les elements hors de A ---------------------------
##  (ga)^2 = g^2 pour a dans A central d'exposant 2 : il suffit des 65535
##  representants e^x.  On verifie g^2 = (0, x, x^3) et g^2 dans S.
LamSet := Set(LAM);
okSq := true; okFormula := true;
for a in Filtered(AsList(K), a -> not IsZero(a)) do
  va := Vec(a);
  g := Product([1..T], k -> pcgs[k]^va[k]);
  ex := ExponentsOfPcElement(pcgs, g^2);
  if ex{[1..T]} <> ListWithIdenticalEntries(T, 0) then okSq := false; break; fi;
  u := Sum([1..T], k -> ex[T + k] * Bas[k]);
  w := Sum([1..T], k -> ex[2*T + k] * Bas[k]);
  if u <> a or w <> a^3 then okFormula := false; fi;
  if IsZero(u) or not (w / u^3) in LamSet then okSq := false; fi;
od;
Check("g^2 = (0,x,x^3) pour les 2^t-1 classes hors de A (collecteur GAP)", okFormula);
Check("g^2 dans S pour tout g hors de A (maximalite cote G\\A)", okSq);
Check("exposant 4 : carres dans A elementaire, element d'ordre 4 present",
      okSq and Order(pcgs[1]) = 4);

Print("temps total : ", Int((Runtime() - START) / 1000), " s\n");
if FAILS = 0 then Print("ALL PASS\n"); else Print("FAILURES: ", FAILS, "\n"); fi;
QUIT;
