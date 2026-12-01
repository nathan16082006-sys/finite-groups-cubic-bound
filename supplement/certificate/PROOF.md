# Une famille infinie de LMPFS de taille cubique inverse

**Programme groupes finis — phase asymptotique, 30 novembre 2026.** Note privée de recherche. Non relue par un spécialiste, non formalisée. La démonstration est autonome à l'exception de l'arithmétique finie certifiée par deux scripts autonomes et de faits élémentaires sur les corps finis.

## 1. Énoncé

On adopte la convention C1 : S est sans produit si aucun a,b,c∈S (facteurs éventuellement égaux) ne satisfait ab=c. LMPFS signifie maximal par inclusion, et non de cardinal maximal. N(k) désigne le plus grand ordre d'un groupe fini possédant un LMPFS de cardinal k (ou le supremum si on ne suppose pas encore la finitude).

**Théorème.** Pour tout entier d≥1 premier à 6, posons t=16d, q=2^t et k=5(q−1). Il existe un groupe G de classe de nilpotence 2 et d'exposant 4, d'ordre q³, avec un LMPFS central S de cardinal k. En particulier

    N(5(2^(16d)−1)) ≥ 2^(48d), gcd(d,6)=1.

Donc limsup_{k→∞} N(k)/k³ ≥ 1/125 et sup_k N(k)/k²=∞. Sous le majorant universel O(k³) (traité séparément par Codex), l'exposant 3 est optimal. On ne prétend pas N(k)=Θ(k³) pour tous les k, ni que 1/125 est la constante optimale.

## 2. Critère cyclotomique (reconstruit à partir du dossier Claude)

Soit F=GF(q), q=2^t, et Λ⊂F* avec 1∈Λ. Pour λ∈Λ, Qλ={(x,λx³):x∈F*}; C=⋃Qλ⊂F², de cardinal |Λ|(q−1). Les Qλ sont disjoints. Appelons cap un sous-ensemble des vecteurs non nuls ne contenant aucun triple de points distincts de somme nulle. En caractéristique 2, cela équivaut à C∩(C+C)=∅, même si les deux facteurs sont égaux : leur somme vaut zéro. Un cap non vide est complet ssi tout point hors C∪{0} est une somme de deux points de C. En effet, l'ajout d'un vecteur non nul ne peut créer un triple sans somme que s'il est somme de deux anciens points.

Pour tout u≠0, écrire un point (u,v) sous la forme (u,cu³), c=v/u³. Toute somme de deux points de C de première coordonnée u s'écrit

    (au,λ(au)³)+((1+a)u,μ((1+a)u)³), a∉{0,1}.

Ainsi elle a le coefficient c=λa³+μ(1+a)³. Le critère de cap est exactement l'absence de solutions

    λa³+μ(1+a)³=ν, a∉{0,1}, λ,μ,ν∈Λ.       (1)

La relation d'existence est symétrique en λ,μ,ν : elle équivaut à l'existence de trois non nuls x,y,z avec x+y+z=0 et λx³+μy³+νz³=0. Dans ce cas les premières coordonnées sont distinctes et la normalisation se fait en divisant par la troisième. Cette observation permet de traiter les répétitions en plaçant deux coefficients égaux à gauche et, pour les coefficients tous distincts, de ne vérifier qu'un ordre par triplet non ordonné.

Les points (0,v), v≠0, sont couverts exactement par les valeurs v=(λ+μ)x³ avec λ≠μ et x≠0. Lorsque t est pair, F* est cyclique et le sous-groupe des cubes a indice 3. La couverture verticale équivaut donc à la présence des trois classes de cubes parmi les différences λ+μ.

## 3. Lemme de couverture par dépendance réciproque (nouveau dans ce dossier)

Supposons t pair, Λ de cardinal impair et

    Σ_{λ∈Λ} 1/λ=0.                             (D)

Supposons aussi que C est un cap. Alors tous les points hors C de première coordonnée non nulle sont déjà couverts par des sommes **deux à deux dans une même orbite** Qλ.

Preuve. La trace absolue Tr:F→F2 satisfait Tr(1)=0. La trace est une forme F2-linéaire non nulle (son polynôme de degré q/2 ne peut s’annuler sur les q éléments). L’application a↦a²+a a pour noyau {0,1} et image ker Tr (inclusion par télescopage et égalité de cardinal q/2). On a

    λa³+λ(1+a)³=λ(1+a+a²).

Par conséquent, pour c≠λ, une solution a∉{0,1} existe ssi Tr(c/λ)=0. Pour c∉Λ, si aucune orbite ne couvrait c, on aurait Tr(c/λ)=1 pour toute λ∈Λ. La somme de ces égalités donne

    1 = Σ Tr(c/λ) = Tr(c Σ 1/λ) = 0,

contradiction. Ceci traite aussi c=0. Plus précisément, le critère de cap impose Tr(μ/λ)=1 pour tous λ≠μ dans Λ, et Tr(λ/λ)=0 ; la couverture ne touche donc aucun point du cap. □

On peut reformuler par le caractère additif χ(z)=(-1)^Tr(z) : Πχ(c/λ)=1, mais un nombre impair de caractères égaux à −1 aurait produit −1. Aucune estimation asymptotique de sommes de caractères n'est nécessaire.

**Corollaire structurel.** Pour tout cap cyclotomique en degré pair, une dépendance non vide des 1/λ doit être l'ensemble Λ entier, et |Λ| doit être impair. En effet, pour I⊂Λ avec Σ_{λ∈I}1/λ=0, tester la trace après multiplication par μ∈Λ donne 0=|I|−1_{μ∈I} modulo 2. Si |I| est pair, I est vide ; s'il est impair, I=Λ. Les inverses du témoin sont donc un circuit binaire.

## 4. Lemme de prolongement (nouveau dans ce dossier)

Soit K=GF(2^s), s pair, Λ⊂K* contenant 1, de cardinal impair, tel que :

- (D) Σ 1/λ=0 ;
- (T) Tr_K(μ/λ)=1 pour λ≠μ ;
- (I) pour chaque triplet de coefficients tous distincts λ,μ,ν, le polynôme
  P(X)=(λ+μ)X³+μX²+μX+(μ+ν) est irréductible sur K ;
- (V) les λ+μ, λ≠μ, rencontrent les trois classes de cubes de K*.

Pour tout d≥1 premier à 6, identifions K à son sous-corps dans F=GF(2^(sd)). Les mêmes paramètres Λ définissent un cap complet de F².

**Preuve du cap.** Si deux coefficients de (1) sont égaux, la symétrie permet de prendre λ=μ. Si ν=λ, l'équation donne a²+a=0 et les deux solutions sont interdites. Si ν≠λ, le critère de trace donne l'impossibilité : Tr_F(ν/λ)=d Tr_K(ν/λ)=1 puisque d est impair, alors que (1) exige Tr_F(ν/λ)=0. Si les trois coefficients sont distincts, P a degré exactement 3 et est irréductible sur K. Tout zéro sur F donnerait une inclusion K[X]/(P)⊂F, imposant 3|d par la formule des degrés. Impossible. Les permutations des coefficients ne nécessitent pas de vérification supplémentaire d'après la symétrie établie au §2.

**Complétude horizontale.** (D) est une identité dans K et reste vraie dans F. Le degré sd est pair. Le §3 couvre tous les points nécessaires.

**Complétude verticale.** Posons Q=|K|. Pour z∈K*, son caractère cubique dans F est

    z^((Q^d−1)/3)=(z^((Q−1)/3))^(1+Q+⋯+Q^(d−1)).

Q≡1 mod 3 ; l'exposant de droite est congru à d mod 3. Comme 3∤d, la mise à la puissance d permute les trois racines cubiques de l'unité, toutes dans K. Les trois classes restent distinctes dans F. Chaque point vertical non nul est ainsi couvert. □

Il ne suffit donc pas d'avoir un cap complet dans le corps de départ : la condition (D) garantit une couverture algébrique conservée par extension, au lieu de simples égalités d'ensembles de valeurs valables dans un petit corps.

## 5. Témoin fini certifié

Prendre s=16 et K=F2[θ]/(θ^16+θ^5+θ^3+θ²+1). Les entiers codent les polynômes en base θ, bit i = coefficient de θ^i. Le module vaut 65581 (0x1002d).

    Λ = [1,36402,29318,41058,42575]
    Λ^(-1) = [1,30522,45518,38952,24285].

La somme XOR de la seconde liste est nulle. La matrice (Tr(λ_i/λ_j)) est J+I (zéros diagonaux, uns partout ailleurs). Les valeurs du caractère cubique des différences sont exactement {1,44234,44235}; par exemple :

| paire | (λ+μ)^21845 |
|---|---:|
| 1,36402 | 44234 |
| 36402,29318 | 44235 |
| 36402,42575 | 1 |

Pour les dix triplets distincts, le PGCD de P(X) et X^65536−X vaut 1. Cela prouve l'absence de racine, donc l'irréductibilité de ces cubiques de degré 3. Les restes exacts sont disponibles dans `verify_algebraic.log`. Le test de Rabin de l'irréductibilité du module de degré 16 passe (X^(2^16)=X modulo p, et pgcd(X^(2^8)−X,p)=1, car 2 est le seul facteur premier de 16).

Deux vérifications exactes séparées : `verify_seed.py` (arithmétique décalage-XOR, énumération de toutes les évaluations des dix cubiques, vérification de toutes les images de paires, y compris les diagonales, et de leur couverture) ; `verify_algebraic.py` (multiplication polynomiale sans retenue puis réduction, PGCD polynomiaux). Aucun recours à l'algorithme de recherche, au hasard, aux flottants ou à une bibliothèque externe. Les deux programmes ont été exécutés avec succès. Les journaux sont inclus. Ce sont deux implémentations de contrôle dans la même session, pas deux expertises inter-modèles.

## 6. Passage du cap au groupe (preuve intégrale)

Choisir une base F2 de F. Noter x∧y le produit coordonnée par coordonnée dans cette base (bilinéaire, x∧x=x). Sur F×F×F définir

    (x,u,z)*(y,v,w)=(x+y,u+v+x∧y,z+w+xy²).

La correction β(x,y)=(x∧y,xy²) est F2-bilinéaire. Elle satisfait β(x,y)+β(x+y,h)=β(y,h)+β(x,y+h) par distributivité. Cette identité prouve l'associativité. Le neutre est (0,0,0), et l'inverse de (x,u,z) est (x,u+x,z+x³). On obtient un groupe G d'ordre |F|³. A={0}×F² est un sous-groupe central élémentaire abélien ; G/A est élémentaire abélien ; le groupe est de classe au plus 2 et d'exposant 4, car

    (x,u,z)^2=(0,x,x³).

Il est non abélien : pour x=1 et y∉{0,1}, la troisième coordonnée du commutateur est y²+y≠0. Ainsi sa classe est exactement 2.

Définir S={(0,x,λx³): x∈F*, λ∈Λ}. C'est un ensemble sans produit dans G, car il est dans A, où la loi est l'addition, et le cap C est sans somme. Montrons la maximalité locale directement pour chaque g∉S :

- g=1_G : son ajout crée 1_G·1_G=1_G.
- g∈A\(S∪{1_G}) : la complétude du cap donne g=s₁s₂ avec s₁,s₂∈S.
- g∉A : sa première coordonnée x est non nulle et g²=(0,x,x³)∈S car 1∈Λ. L'ajout de g crée g·g∈S. C'est précisément ici que la convention des facteurs égaux est indispensable.

Aucun élément extérieur ne peut être ajouté ; donc S est LMPFS. On ne confond pas avec un ensemble qui remplit G au sens de Street–Whitehead : S∪SS⊂A, et G est strictement plus grand.

En appliquant le §4 au témoin du §5 pour chaque d premier à 6, on obtient le théorème du §1. La suite d=6j+1 (j≥0) suffit à la limite. Pour k=5(q−1), q³/k³=(1/125)(q/(q−1))³→1/125 et q³/k²→∞. □

## 7. Traduction en codes

La matrice de contrôle binaire dont les colonnes sont les points du cap C a rang 2t : chaque vecteur est zéro, une colonne, ou la somme de deux colonnes. Son noyau est un code linéaire de longueur k, dimension k−2t, distance au moins 4 (aucune dépendance de 1, 2 ou 3 colonnes distinctes), rayon de couverture exactement 2 (tous les syndromes sont représentables, mais tous ne sont pas zéro ou une colonne). La distance est exactement 4 ici : si toutes les sommes non ordonnées de deux colonnes étaient distinctes, il faudrait binom(k,2)≤q²−1, ce qui est faux pour k=5(q−1), q≥65536. Une collision non triviale utilise quatre colonnes distinctes. En gardant seulement Q₁ comme matrice de contrôle, on retrouve la matrice usuelle à deux blocs du BCH binaire double-correcteur (colonnes (x,x³)). Cette traduction ne prétend pas que ces paramètres de codes sont nouveaux ; la contrainte de contenir précisément Q₁ est essentielle pour le groupe.

## 8. Provenance et portée

La construction de base du groupe, les orbites cyclotomiques et le critère (1) sont issus du dossier Claude phase 3A ; ils sont ici redémontrés. Le mécanisme (D), son lemme de prolongement, la recherche ciblée du témoin à cinq paramètres et ses deux vérifications ont été obtenus dans cette session GPT. Aucun recours au majorant candidat, aux valeurs N(4),N(5), ni à C-cyc pour tout t≥8. La preuve donne une sous-suite infinie, pas tous les degrés. Le résultat est assisté par calcul exact fini, suivi d'une preuve uniforme ; il n'est pas à ce stade certifié par Lean ni audité par un autre modèle ou un humain.
