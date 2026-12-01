# Programme groupes finis — phase asymptotique

Dossier privé, 2026-11-30. **Résultat candidat principal :** une famille infinie de LMPFS centraux de cardinal 5(2^(16d)−1) dans des groupes d'ordre 2^(48d), pour gcd(d,6)=1. D'où limsup N(k)/k³≥1/125. Preuve uniforme à partir d'un témoin exact ; aucune revendication définitive de priorité.

- `PROOF.md` : énoncé et preuve autonome, certificat, passage au groupe, traduction en codes.
- `RESEARCH_STATE.md` : pistes écartées, restrictions et état de reprise.
- `BIBLIOGRAPHY.md` : références, statut de consultation, limites.
- `seed.json` : témoin fini, base polynomiale binaire.
- `verify_seed.py`, `verify_algebraic.py` : contrôles indépendants de l'algorithme de recherche ; exécutés avec succès ; bibliothèque standard Python uniquement.
- `search_seed.c` : recherche ciblée reproductible (non exhaustive, non requise pour la preuve).
- `*.log` : sorties d'exécution ; `SHA256SUMS` : empreintes du dossier.

## Reproduction

Depuis le dossier (Python 3, gcc facultatif) :

```sh
sha256sum -c SHA256SUMS
python3 verify_seed.py
python3 verify_algebraic.py
# optionnel : reproduire la découverte du témoin
cc -O3 -Wall -Wextra search_seed.c -o search_seed
./search_seed 16 200000 1234567
```

Ne pas lancer les vérificateurs avec `python -O`, car les assertions sont des tests. Aucune dépendance externe ; pas de GAP ni de Lean requis. Les deux vérificateurs ne constituent pas une certification formelle de la preuve générale. Les dossiers fournis par la coordination n'ont pas besoin d'être présents pour la reproduction. La construction initiale de groupes et les caps cyclotomiques sont attribués à Claude ; l'argument de prolongement et le témoin spécialisé proviennent de cette session GPT. La coordination humaine supervise le programme ; il n'y a pas de validation mathématique humaine de ce dossier à ce stade.
