# Phase 5B — Audit inter-modèles de l'optimalité asymptotique

**Programme groupes finis · 30 novembre 2026 · auditeur : Claude (Anthropic)**
**Objet :** la démonstration candidate de la session GPT (« GPT Chat ») selon laquelle
N(5(2^{16d} − 1)) ≥ 2^{48d} pour pgcd(d, 6) = 1, donc limsup N(k)/k³ ≥ 1/125.
**Statut :** document de travail privé ; rien n'a été publié ni envoyé ; personne n'a été contacté.

---

## 0. Verdict

**La démonstration résiste à l'audit.** Chacun des neuf points demandés a été redémontré sans
supposer la validité du dossier GPT (`proofs/PREUVE_RECONSTITUEE.md`) ; aucune erreur
mathématique n'a été trouvée, seulement des remarques de rédaction (§3). Le témoin de degré 16 a
été certifié par **trois implémentations nouvelles, écrites sans lire le code GPT**, dans trois
systèmes différents (GAP, PARI/GP, C), dont une **vérification par la seule définition** du cap
complet sur les 53 685 288 975 paires de points, et une vérification **dans le groupe lui-même**
(présentation polycyclique d'ordre 2^48 construite par GAP). Les hypothèses ont été contrôlées
**directement dans GF(2^80) et GF(2^112)** (d = 5, 7), et leur échec confirmé pour d = 2, 3.

Énoncé exact établi :

> Pour tout d ≥ 1 premier à 6 : N(5(2^{16d} − 1)) ≥ 2^{48d} (GPT) et, nouveau,
> N(5(2^{14d} − 1)) ≥ 2^{42d}. Le long de ces suites N(k)/k³ > 1/125. Donc
> **limsup N(k)/k³ ≥ 1/125** et **sup N(k)/k² = ∞** ; avec le majorant certifié
> N(k) ≤ 9k³ + 2k + 1 (phases 4A/5A, Lean), **1/125 ≤ limsup N(k)/k³ ≤ 9** et l'exposant 3 est
> optimal au sens de la limite supérieure. Rien n'est affirmé sur liminf N(k)/k³.

Antériorité : **aucune source** trouvée pour le mécanisme (D), le lemme de prolongement ou la
conséquence asymptotique ; les ingrédients sont classiques (§5, `lit/ANTERIORITE.md`). Accès
limité (pas de MathSciNet/zbMATH, plusieurs textes payants non lus) : la nouveauté n'est pas
établie.

Nouveaux résultats de cette phase (`proofs/NOUVEAUX_RESULTATS.md`) : graines de degré 14 et
minimalité de 14 (recensement exhaustif s ≤ 16) ; critère de Berlekamp pour les cubiques du
critère ; **théorème de rigidité** : tout mécanisme de couverture « trace-linéaire » est (D) — le
coefficient 1/125 est optimal pour cette classe de mécanismes ; certificats explicites de
non-prolongement des caps sans (D) ; réduction « carré 3-pour-1 » (piste ouverte).

---

## 1. Matériel reçu et méthode

* Dossier GPT `groupes_finis_asymptotique_20261130.zip` (SHA-256 `53d3759a…2dd2`), copié **sans
  modification** dans `inputs_gpt/asymptotic_groups/` (ses 11 empreintes `SHA256SUMS` vérifiées) :
  c'est la préservation indépendante de la démonstration initiale.
* Dossiers Claude antérieurs (phases 1–3A, 5A) reçus en archives, consultés pour le contexte
  (caps cyclotomiques de la phase 3A, majorant cubique et audit bibliographique de la phase 5A).
* **Indépendance.** Je n'ai lu que `PROOF.md`, `README.md`, `RESEARCH_STATE.md`,
  `BIBLIOGRAPHY.md`, `seed.json` et les journaux GPT ; **le code de `verify_seed.py`,
  `verify_algebraic.py` et `search_seed.c` n'a pas été lu ni réutilisé**. Les valeurs annoncées
  dans `PROOF.md` (inverses, valeurs du caractère cubique) ne servent que de points de comparaison.
* **Comptage des contrôles.** Les deux scripts GPT sont deux implémentations **d'une même session
  et d'un même modèle** ; leur ré-exécution par la coordination est une reproduction, pas un audit.
  Le présent audit est le **premier audit inter-modèles** ; il apporte trois implémentations
  supplémentaires (GAP, PARI, C) écrites par un autre modèle.

## 2. Reconstitution

La démonstration complète, réécrite et redémontrée, est dans `proofs/PREUVE_RECONSTITUEE.md` :
lemme 0 (caps/complétude), lemmes 1–3 (critère cyclotomique, symétrie), lemme 4 et corollaire 4'
(couverture par (D), structure en circuit), obstruction de longueur 3, lemme 5 (prolongement),
lemme 6 (groupe), conclusion asymptotique.

## 3. Verdict par lemme

| # | Point audité | Verdict | Contrôle machine indépendant | Remarques |
|---|---|---|---|---|
| 1 | Équivalence critère cyclotomique ⟺ cap (et complétude) | **Valide** | force brute C par la définition (aucun recours au critère) ; GAP forme ensembliste | Le critère est exact y compris pour des facteurs égaux (p + p = 0 ∉ C). |
| 2 | Symétrie des triplets de coefficients | **Valide** | GAP : les 125 triplets **ordonnés** testés sans utiliser la symétrie ; 60 polynômes (10 triplets × 6 ordres) irréductibles | Point fin : dans le cas « deux égaux », {λ,λ,ν} et {ν,ν,λ} sont des multi-ensembles distincts ; (T) est bien énoncée pour tous les couples **ordonnés**, ce qui couvre les deux. |
| 3 | Lemme de couverture par dépendance réciproque | **Valide** | GAP : les seules orbites diagonales couvrent F ∖ Λ (65 531 valeurs) ; corollaire « circuit » : aucune sous-somme propre non vide des inverses n'est nulle (30 parties testées) | L'hypothèse « C est un cap » du §3 GPT est superflue pour la couverture (elle ne sert qu'à la remarque finale). |
| 4 | Conditions de trace | **Valide** | GAP et PARI : matrice Tr(μ/λ) = J − I ; Tr(1) = 0 ; dans GF(2^80), GF(2^112) : idem ; dans GF(2^32) : matrice nulle (échec attendu) | Tr_F = d·Tr_K sur K ; d impair indispensable. |
| 5 | Irréductibilité des dix cubiques | **Valide** | GAP (Factors, IsIrreducibleRingElement sur GF(2^16)) ; PARI (aucune racine dans GF(2^16), GF(2^80), GF(2^112)) ; dans GF(2^48) chaque cubique a 3 racines (échec attendu) | Racines 0 et 1 impossibles a priori (P(0) = μ+ν, P(1) = λ+ν). |
| 6 | Préservation dans les extensions de degré premier à 6 | **Valide** | PARI : (D), (T), cap (125 triplets ordonnés), (I), (V) vérifiés **dans** GF(2^{16d}) pour d = 5, 7 ; échecs pour d = 2 (60 triplets fautifs) et d = 3 (60) | L'exigence pgcd(d, 6) = 1 est exacte pour ce témoin (confirmé). |
| 7 | Trois classes de cubes et couverture verticale | **Valide** | GAP : valeurs {1, 44234, 44235}, **identiques** au tableau GPT pour les 10 paires ; couverture verticale = F* ; PARI : 3 classes en d = 5, 7, une seule en d = 3 | Le calcul (Q^d − 1)/3 = ((Q−1)/3)(1 + ⋯ + Q^{d−1}) ≡ … · d est correct. |
| 8 | Groupe : loi, ordre, exposant, maximalité locale | **Valide** | GAP, groupe pc à 48 générateurs construit depuis la loi : présentation confluente, \|G\| = 2^48, classe 2, Z(G) = A d'ordre 2^32, Φ(G) = A, \|[G,G]\| = 2^16, G/A élémentaire ; **les 65 535 carrés** (ga)² = g² calculés par le collecteur valent (0, x, x³) ∈ S | Avec la force brute du cap dans A, la propriété LMPFS dans G d'ordre 2^48 est entièrement certifiée (le seul ingrédient théorique est le critère du sous-groupe central, redémontré). |
| 9 | Conclusion asymptotique exacte | **Valide** | — | Énoncé correct : limsup ≥ 1/125 (et N(k)/k³ > 1/125 sur la suite) ; sup N/k² = ∞. « Exposant optimal » doit se lire au sens de limsup log N(k)/log k = 3 avec le majorant 9k³ + 2k + 1 (phase 5A, certifié Lean) ; rien sur liminf. |

**Points annexes contrôlés** : obstruction de longueur 3 (identité formelle vérifiée par PARI ;
contrôle négatif : ajouter w = λμ/(λ+μ) à un témoin de t = 5 crée 124 violations du cap, détectées
par la force brute) ; traduction en codes (§7 GPT : rang 2t, d = 4 exactement par l'argument des
tiroirs, R = 2 — correct) ; affirmation « 5 est minimal pour ce mécanisme » (correct ; renforcée par
le théorème R) ; module 65581 irréductible (trois méthodes, dont l'existence d'un élément primitif
d'ordre 65 535 dans le programme C, qui prouve que le quotient est un corps).

**Erreurs trouvées : aucune.** Remarques de rédaction (non bloquantes) :
1. §1 GPT : citer le majorant précis (9k³ + 2k + 1, certifié Lean ; 27/8 k³ + O(k²) non formalisé)
   plutôt que « O(k³) traité séparément ».
2. §3 GPT : retirer « Supposons aussi que C est un cap » des hypothèses du lemme de couverture.
3. §4 GPT : préciser que (I) porte sur les triplets non ordonnés et que la symétrie (§2) suffit.
4. §5 GPT : « deux vérifications exactes séparées » — ce sont deux implémentations d'une même
   session ; `verify_seed.py` évalue le critère réduit (qui dépend du lemme 2), alors que la force
   brute de cet audit ne dépend d'aucun lemme.
5. Énoncé principal : il peut être étendu aux graines de degré 14 (§6 ci-dessous).

## 4. Vérificateurs indépendants (Claude)

| Vérificateur | Système / arithmétique | Ce qui est vérifié | Résultat | Temps |
|---|---|---|---|---|
| `verifiers/verify_gap.g` | GAP 4.12.1, GF(2^16) natif (Zech, polynôme de Conway), relié au codage par une racine θ du module | module ; (D), (T), (I), (V) ; 125 triplets ordonnés ; couverture horizontale (toutes paires et diagonales seules) et verticale comme ensembles ; groupe pc d'ordre 2^48 et ses 65 535 carrés ; liste triée des 327 675 points | **ALL PASS** (33 contrôles ; 30 pour chaque graine s = 14), `logs/verify_gap.log` | 7 s |
| `verifiers/brute2d.c` | C, tables log/exp d'un élément primitif trouvé par le programme | cap et complétude **par la définition** : les C(327 675, 2) = 53 685 288 975 paires, puis les 2^32 vecteurs | **ALL PASS** ; contrôles négatifs (Λ privé d'un élément : 349 520 vecteurs non couverts ; obstruction L = 3 : 124 violations) | 27 s (4 cœurs) |
| `verifiers/verify_pari.gp` | PARI/GP 2.15.4, module utilisé tel quel (aucun choix de racine) | inverses ; d = 1, 2, 3, 5, 7 directement dans GF(2^{16d}) ; obstruction L = 3 ; critère de Berlekamp | **ALL PASS**, `logs/verify_pari.log` | < 1 s |
| comparaison | `sha256sum` | listes de points GAP et C | **identiques** (`d3cf3132…92b0`) | — |

Les trois programmes acceptent d'autres paramètres ; ils ont aussi certifié les deux graines de
degré 14 (§6). Reproduction : `README.md`.

## 5. Antériorité (résumé ; détail dans `lit/ANTERIORITE.md`)

* **Ingrédients anciens** : caps complets ↔ codes quasi-parfaits d = 4, R = 2 (Davydov–Tombak 1989,
  Gabidulin–Davydov–Tombak 1991, Davydov–Faina–Pambianco 2005) ; cap BCH (x, x³) et fonction de Gold
  (années 1960, Nyberg 1993) ; critères de trace pour a² + a = b et pour Z³ + Z + e
  (Berlekamp–Rumsey–Solomon 1967, Williams 1975) ; groupes à carré quadratique (Higman 1963,
  Sagirov) ; critère LMPFS G = T(S) ∪ √S (Giudici–Hart 2009) ; caps complets centraux et carré
  commun (Anabanti–Erskine–Hart 2016, lemme 3.7 ; Anabanti 2017).
* **Combinaison** : aucune source ne donne (i) des caps complets ⋃_λ {(x, λx³)} couverts par un
  circuit impair des inverses, (ii) le lemme de prolongement, (iii) des LMPFS de taille
  O(|G|^{1/3}) pour une infinité d'ordres. Indices d'absence : Giudici–Hart (2009) ne connaissaient
  pas de contre-exemple à |S| ≥ c√n ; le survol de Kedlaya (2009) ne traite pas la taille
  minimale ; la littérature LMPFS (Anabanti, Hart et coll., 2015–2021) attendait N(5) = 64.
* **À confier à un expert** : textes intégraux de GDT 1991, DT 1989, DFP 2005, Babai–Sós 1985,
  Carlet (LATIN 2022) ; MathSciNet/zbMATH.

## 6. Approfondissement (résumé ; détail et preuves dans `proofs/NOUVEAUX_RESULTATS.md`)

1. **Obstruction de longueur 3 : confirmée** et identifiée comme le lieu discriminant : pour
   λ ≠ μ, c = w = λμ/(λ+μ) est l'unique valeur où la cubique a une racine double (prop. B).
2. **Graines minimales [CALCUL exhaustif]** : aucune graine en degré 6, 8, 10, 12 ; **140 en degré
   14 (2 classes)**, 6 640 en degré 16 (86 classes, dont celle de GPT). Nouvelle famille certifiée
   N(5(2^{14d} − 1)) ≥ 2^{42d} (premier groupe d'ordre 2^42, k = 81 915). Les valeurs de t
   couvertes deviennent 14·D₆ ∪ 16·D₆ (D₆ = entiers premiers à 6). La croissance observée
   (≈ q³·2^{−15}·3^{−10}/24) suggère des graines pour tout s pair ≥ 14 [CONJ] ; aucune recherche
   au-delà de s = 16 n'a été lancée.
3. **Théorème R [PREUVE]** : pour |F| ≥ 16(L² + 1)², toute couverture garantie par une identité
   linéaire entre traces (conditions diagonales et conditions « une racine » hors diagonale,
   prop. B) se réduit à (D) avec |I| impair ; dans un cap, I = Λ. Les conditions hors diagonale
   sont inertes (pôles simples distincts, borne de Weil pour les courbes d'Artin–Schreier). **Le
   coefficient 1/125 est donc optimal pour les mécanismes trace-linéaires à orbites complètes** ;
   l'améliorer demande d'exploiter le cas « trois racines » ou des caractères cubiques.
4. **Non-prolongement sans (D) [CALCUL]** : pour les cinq caps complets de la phase 3A sans (D)
   (|Λ| = 3 ou 4, t = 8, 10, 12, 14), un point non couvert explicite est exhibé dans GF(2^{5t}).
   La complétude dans le corps de base ne se transmet pas ; (D) est le bon invariant.
5. **Coefficient — piste « carré 3-pour-1 » [PREUVE de la réduction, exploration négative]** :
   avec la loi z + w + xy⁸, les carrés ne remplissent qu'un tiers de Q₁ ; un cap complet invariant
   formé de |Ω| sous-orbites donnerait 27/|Ω|³ (1/125 ⟷ |Ω| = 15 ; limite de comptage |Ω| ≥ 5).
   Glouton à t = 8, 10 : |Ω| = 9 et 11, pas mieux que les orbites complètes ; aucun mécanisme exact.
6. **Densité** : les k atteints restent exponentiellement épars (k ≈ 5·2^t) ; la seule amélioration
   démontrée est l'ajout de la progression t ∈ 14·D₆. Une minoration pour tous les k demanderait
   un mécanisme d'ajustement de |S| inexistant à ce jour.

## 7. Réparations

Aucune réparation mathématique n'est nécessaire. Propositions de rédaction : §3 ci-dessus. Le
théorème peut être énoncé pour toute graine (s, Λ) vérifiant (D), (T), (I), (V), avec la liste des
graines certifiées (s = 14 : 2 classes ; s = 16 : témoin GPT).

## 8. Limites

* Aucune formalisation Lean de la famille asymptotique (le majorant seul est certifié Lean).
* Le théorème R ne couvre que les mécanismes trace-linéaires ; l'énoncé général de
  non-prolongement (§4 de NOUVEAUX_RESULTATS) reste conjectural (Chebotarev).
* Recherche bibliographique sans bases payantes ; lectures longues partiellement tronquées.
* Personne n'a relu ce dossier ; aucune validation humaine experte.

## 9. Provenance

Construction de groupe et caps cyclotomiques : Claude, phase 3A. Mécanisme (D), lemme de
prolongement, témoin s = 16 : session GPT. Audit, reconstitution, trois vérificateurs, graines
s = 14, recensement, proposition B, théorème R, certificats de non-prolongement, piste 3-pour-1 :
Claude, phase 5B. Supervision : coordination humaine du programme. Aucune publication ni prise de
contact.
