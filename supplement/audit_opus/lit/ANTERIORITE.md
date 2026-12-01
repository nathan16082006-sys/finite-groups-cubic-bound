# Recherche d'antériorité — phase 5B (Claude), 30 novembre 2026

**Méthode.** Recherche web (moteur généraliste, deux modes), API arXiv (requêtes par mots-clés,
tri par date, journal `arxiv_queries.log`), lecture du texte intégral (HTML arXiv/ar5iv) quand il
était accessible. Aucune donnée personnelle n'a été envoyée. **Limites** : pas d'accès MathSciNet,
zbMATH, Scopus ; textes payants non lus (Gabidulin–Davydov–Tombak 1991, Davydov–Tombak 1989,
Davydov–Faina–Pambianco 2005, Babai–Sós 1985) ; PDF de Carlet (ePrint 2023/621) refusé (HTTP
403) ; certaines lectures longues ont été tronquées (indiqué). Une recherche négative n'établit pas
la nouveauté.

## 1. Sources consultées dans cette phase

| Source | Accès | Constat utile |
|---|---|---|
| K. S. Kedlaya, *Product-free subsets of groups, then and now*, Contemp. Math. 479 (2009), arXiv:0708.2295 | texte intégral (ar5iv) | Ne traite que α(G) (plus grand ensemble sans produit) ; **aucune mention** de la taille minimale d'un ensemble maximal, ni d'exemple de taille ≈ n^{1/3}. Note 1 : « In some sources, one does require a≠b. For instance, as noted in [Giudici–Hart], I mistakenly assumed this in [Monthly 1998, Theorem 3]. » |
| C. S. Anabanti, G. Erskine, S. B. Hart, *Groups whose locally maximal product-free sets are complete*, arXiv:1609.09662 | HTML, ≈ 60 % verbatim (fin résumée) | Convention C1 explicite. Lemme 3.7 : groupe d'exposant 4 dont tous les éléments d'ordre 4 ont **le même carré central z** ⇒ un LMPFS qui ne remplit pas G contient z. Mention des caps complets de PG(n−1,2). **Rien** sur la taille minimale, sur les codes BCH, sur les 2-groupes de Suzuki, ni sur un critère « S ⊂ Z(G), g² ∈ S ». |
| C. S. Anabanti, S. B. Hart, *A note on filled groups*, arXiv:1512.05117 | texte intégral | Critère G = T(S) ∪ √S (Giudici–Hart, lemme 3.1). Rien sur la taille minimale. |
| arXiv:2511.02542 et arXiv:2609.16078 (Davydov et coll., codes de recouvrement binaires) | HTML, ≈ 50 % verbatim chacun | Codes de rayon 2 (d ≥ 3) : constructions « QM » à colonnes (h, x, βx), linéaires en x ; meilleures longueurs ≈ 26·2^{r/2−4} (r pair). **Aucun** cap complet contenant {(x, x³)}, aucune union {(x, λx³)}, aucune condition Tr(c/λ). |
| C. Carlet, *On APN functions whose graphs are maximal Sidon sets*, ePrint 2023/621 (LATIN 2022) | résumé seulement (PDF 403) | Maximalité au sens **Sidon** (distance 5), pas au sens cap ; rien sur des caps complets contenant un graphe APN dans le résumé. |
| D. J. Grynkiewicz, V. F. Lev, *1-saturating sets, caps and round sets in binary spaces*, arXiv:0811.1322 | résumé + introduction | Structure des **grands** caps complets (> 2^{r−2}) ; rien sur les petits caps contenant un graphe. |
| Recherches web : « complete caps binary BCH x^3 », « quasi-perfect BCH extension », « APN graph complete cap », « maximal product-free n^{1/3} », « Gabidulin Davydov Tombak », « Davydov Faina Pambianco » | notices | Confirment les références classiques (§2) ; aucune ne décrit le mécanisme. |
| API arXiv : « product-free » ∧ maximal ; « locally maximal » ; au:Anabanti ; « complete cap » ∧ binary ; « complete caps » ∧ BCH ; « quasi-perfect » ∧ BCH ; « saturating sets » ∧ binary ; APN ∧ Sidon ; « maximal sum-free » ∧ groups ; « Suzuki 2-groups » | listes (titres, dates) | Aucun titre pertinent nouveau après 2016 sur les LMPFS ; dernière entrée « quasi-perfect ∧ BCH » : arXiv:2611.35654 (rayons de recouvrement de codes BCH antiprimitifs, 26 nov. 2026, titre seulement). |

Les sources des phases antérieures (Giudici–Hart 2009, Anabanti 2017/2021, McVeagh 2026,
Schillewaert–Verstraëte 2026, Sagirov, Higman) restent valables ; voir
`campaigns/.../phase5A.../docs/BIBLIOGRAPHIC_AUDIT.md` (archive reçue) et la bibliographie GPT.

## 2. Ancienneté des ingrédients

| Ingrédient | Statut | Références |
|---|---|---|
| Caps complets de PG(N,2) ↔ codes linéaires quasi-parfaits d = 4, R = 2 | classique | Davydov–Tombak 1989 ; Gabidulin–Davydov–Tombak 1991 ; Davydov–Faina–Pambianco 2005 |
| Matrice BCH double-correctrice (x, x³) ; {(x, x³) : x ≠ 0} est un cap (identité x³+y³+(x+y)³ = xy(x+y)) | classique | Bose–Ray-Chaudhuri, Hocquenghem (1959–60) ; Gorenstein–Peterson–Zierler 1960 ; fonction de Gold (1968), APN (Nyberg 1993) |
| a² + a = b résoluble ⟺ Tr(b) = 0 ; critère de racines de Z³ + Z + e | classique | Lidl–Niederreiter ; Berlekamp–Rumsey–Solomon 1967 ; Williams 1975 |
| Transitivité de la trace, degré d'une cubique irréductible en extension, caractère cubique par la norme | classique | manuels |
| Groupes à loi bilinéaire et carré quadratique (classe 2, exposant 4) | classique | Higman 1963 (2-groupes de Suzuki) ; Sagirov 2003 ; phases 2B–5A |
| Critère LMPFS G = T(S) ∪ √S | 2009 | Giudici–Hart, lemme 3.1 |
| Cap complet dans le centre + carré commun dans S | 2016–2017 | Anabanti–Erskine–Hart (lemme 3.7) ; Anabanti, préprint Birkbeck n° 36 (Q8 × C2ⁿ) |
| Majorant cubique N(k) ≤ 9k³ + 2k + 1 | programme (2026) | phases 3A–5A (Claude, Codex) ; aucune antériorité trouvée (audit 5A) |
| Caps cyclotomiques ⋃ Q_λ et témoins finis t ≤ 27 | programme (2026) | phase 3A (Claude) |

## 3. Ancienneté de la combinaison

* **Mécanisme de dépendance réciproque (D)** — couverture de tout c ∉ Λ par les seules orbites
  diagonales grâce à un circuit impair des inverses : **aucune source trouvée**. L'argument est
  élémentaire (somme de traces), ce qui rend une antériorité « cachée » plausible dans la
  littérature sur les caps/arcs ou les codes de recouvrement ; à vérifier dans GDT 1991 et DFP 2005
  (non accessibles).
* **Lemme de prolongement** (cap complet préservé dans les extensions de degré premier à 6) :
  ingrédients classiques ; énoncé combiné non trouvé.
* **Conséquence asymptotique** pour les LMPFS (|S| = O(|G|^{1/3}) pour une infinité d'ordres ;
  limsup N(k)/k³ ≥ 1/125) : **non trouvée**. Indices forts d'absence : Giudici–Hart (2009) écrivent
  ne pas connaître de contre-exemple à l'énoncé de Kedlaya (|S| ≥ c√n) ; le survol de Kedlaya ne
  traite pas la question ; les travaux d'Anabanti–Hart et coll. (2015–2021) portent sur k ≤ 5 et
  attendaient N(5) = 64 ; les citations recensées en phase 5A (jusqu'à novembre 2026) ne donnent
  aucune borne en |S| seul.
* **Graines s = 14, rigidité (théorème R), critère de Berlekamp adapté** : résultats de cette
  phase, non trouvés dans la littérature consultée.

## 4. Points à confier à un expert (aucun contact pris)

1. Textes intégraux de Gabidulin–Davydov–Tombak (IEEE IT 37, 1991), Davydov (1990), Davydov–Tombak
   (PPI 1989), Davydov–Faina–Pambianco (DCC 37, 2005) et du survol de Giulietti (Surveys in
   Combinatorics 2013) : y chercher des caps complets de la forme ⋃_λ {(x, λx³)} ou des caps
   complets contenant le cap BCH.
2. Babai–Sós 1985 (texte intégral) : énoncé exact sur les ensembles sans produit maximaux.
3. Carlet (LATIN 2022) : lien éventuel entre maximalité Sidon du graphe de x³ et complétion en cap.
4. Recherche MathSciNet/zbMATH : « complete cap » ∧ « trace » ; « product-free » ∧ « exponent 4 ».
