# État de reprise — 30 novembre 2026

## Verdict

Résultat principal obtenu : famille infinie à cinq paramètres, t=16d, gcd(d,6)=1 ; N(5(2^t−1))≥2^(3t). Priorité historique non établie. La preuve n'utilise pas le majorant cubique candidat, qui est hors de cette mission. Le premier groupe a ordre 2^48 et l'ensemble a cardinal 327675. Le témoin à t=16 est recherché pour sa propriété structurelle et non pour battre le record ponctuel de Claude.

## Mécanismes examinés et obstructions démontrées

1. Un cap cyclotomique complet quelconque dans un corps de départ ne se prolonge pas automatiquement : l'absence de racines cubiques est préservée dans les extensions de degré premier à 3, mais la couverture des nouvelles valeurs n'est pas une conséquence de la couverture initiale. La dépendance réciproque impaire résout cette seconde difficulté par les seules orbites diagonales. Elle invalide l'heuristique d'indépendance des traces sur cette sous-famille : le produit de leurs caractères vaut toujours 1.
2. En degré pair, l'approche à trois paramètres par dépendance réciproque est impossible. En effet pour λ,μ,ν distincts non nuls avec 1/λ+1/μ+1/ν=0, on a ν=λμ/(λ+μ). Prendre a=μ/(λ+μ) (ni 0 ni 1). Alors λa³+μ(1+a)³=λμ/(λ+μ)=ν. Ceci produit un triple interdit dans n'importe quel corps de caractéristique 2. Une dépendance de longueur 1 est aussi impossible (inverse non nul). Cinq est donc le plus petit cardinal possible pour CE mécanisme, non pour toutes les constructions cyclotomiques.
3. Les extensions interdites échouent réellement pour le témoin : si d est pair, la trace de chaque ratio du corps de départ devient 0 ; deux coefficients distincts donnent une collision diagonale. Si 3|d, les cubiques irréductibles de degré 3 se scindent et donnent des collisions distinctes (ni 0 ni 1). L'exigence gcd(d,6)=1 est donc exacte pour prolonger ce témoin sans modifier Λ.
4. Produit direct naïf de deux constructions centrales : la somme directe des applications carrés a les trois valeurs Q₁(x)⊕0, 0⊕Q₂(y), Q₁(x)⊕Q₂(y) pour x,y non nuls. Ces valeurs doivent toutes appartenir au LMPFS central, ce qui viole la liberté de produit. Le doublement C×B avec B binaire reste cap complet, mais le groupe G×B a cardinal |G||B| et le nouvel ensemble k|B|, donc le rapport cubique est divisé par |B|². Aucun gain asymptotique par ce procédé.
5. Graphe seul Q₁ : cap (identité x³+y³+(x+y)³=xy(x+y)), mais il ne couvre aucun point vertical non nul par une somme de deux points. Une complétion arbitraire garantit seulement la maximalité, sans borne de cardinal adéquate. Une complétion gloutonne expérimentale n'est pas un argument asymptotique. Les estimations de Weil pour une famille croissante de conditions, envisagées par Claude, ne sont pas nécessaires ici.
6. Recherche aléatoire ciblée en C : fixer 1, choisir trois paramètres supplémentaires par contraintes de trace et PGCD de cubiques, forcer le cinquième par l'identité réciproque, vérifier les nouvelles contraintes puis les classes de cubes. À t=16, seed 1234567, le premier succès de cette exécution apparaît à l'essai indexé 15596, après 983 quadruplets admissibles. Ce n'est pas une preuve d'exhaustivité ni une estimation statistique. Le vérificateur de preuve n'utilise pas cette recherche. Les valeurs de k et l'ordre du groupe sont calculés analytiquement.

## Prochain audit recommandé (ne pas recommencer les grandes recherches)

- Reproduire les deux scripts, de préférence avec un troisième contrôleur Sage/GAP ou Lean, et vérifier la représentation du corps (65581).
- Auditer les étapes §3–4 de PROOF.md, notamment la permutation des coefficients, la trace relative, l'irréductibilité après extension et le caractère cubique. Contrôler le cas vertical indépendamment de l'horizontal.
- Auditer la loi de groupe et la condition C1 (g²∈S) pour tout élément extérieur à A ; aucune table de Cayley géante n'est requise.
- Recherche de priorité : poursuivre auprès des publications en géométrie finie et codes BCH quasi-parfaits, et des citations de Giudici–Hart et Anabanti. Ne pas revendiquer la nouveauté avant cette étape.
- Facultatif : chercher un meilleur coefficient (L=3 ou L=4 par un autre mécanisme de couverture ; la présente dépendance impaire ne le permet pas), ou étendre les valeurs de t. La conjecture C-cyc pour chaque t≥8 n'est pas résolue.

Aucune publication ou prise de contact. Aucun calcul de N(4), N(5), ni audit du majorant universel réalisé ici.
