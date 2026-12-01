# Phase 5B — audit inter-modèles de l'optimalité asymptotique (Claude)

Dossier privé, 30 novembre 2026. Audit contradictoire de la démonstration GPT
(limsup N(k)/k³ ≥ 1/125), vérificateurs indépendants, antériorité, approfondissements.
**Rien n'a été publié ni envoyé ; personne n'a été contacté.**

## Livrables

| Livrable | Fichier |
|---|---|
| Rapport contradictoire et verdict par lemme | `RAPPORT_PHASE5B.md` |
| Démonstration reconstituée (redémontrée intégralement) | `proofs/PREUVE_RECONSTITUEE.md` |
| Nouveaux résultats démontrés (graines s = 14, minimalité, prop. B, théorème R, non-prolongement, piste 3-pour-1) | `proofs/NOUVEAUX_RESULTATS.md` |
| Vérificateur indépendant GAP (témoin, extensions de paramètres, groupe pc) | `verifiers/verify_gap.g` |
| Vérificateur par la définition (C) | `verifiers/brute2d.c` |
| Vérificateur PARI/GP (extensions d = 1, 2, 3, 5, 7) et outils génériques | `verifiers/verify_pari.gp`, `verifiers/verify_ext.gp`, `verifiers/run_ext.gp` |
| Recensement exhaustif des graines s ≤ 16 | `verifiers/seed_census.c` |
| Exploration « carré 3-pour-1 » (non utilisée dans les preuves) | `verifiers/suborbit_greedy.c` |
| Recherche d'antériorité | `lit/ANTERIORITE.md`, `lit/arxiv_queries.log` |
| Graines certifiées | `data/seeds.json` |
| Journaux | `logs/` |
| Dossier GPT conservé à l'identique | `inputs_gpt/asymptotic_groups/` (+ `inputs_gpt/ARCHIVE_RECUE.sha256`) |
| État de reprise | `RESEARCH_STATE.md` |
| Empreintes, archive | `SHA256SUMS`, `campaign_2026-11-30_phase5B_audit_claude.zip`, `ARCHIVE_SHA256.txt` |

## Reproduction (Ubuntu 24.04 : `apt-get install gap pari-gp`, gcc)

Tout relancer d'un coup (≈ 1,5 min ; ajouter `--census` pour le recensement s ≤ 16, ≈ 10 min) :

```bash
cd verifiers && ./run_all.sh
```

Les seules lignes `FAIL` attendues sont les deux contrôles négatifs de `logs/brute2d.log`
(obstruction de longueur 3 et témoin privé d'un élément). Commandes individuelles, depuis
`verifiers/` (les sorties de points sont écrites dans `../data/`) :

```bash
gap -q -o 8g verify_gap.g
```

```bash
gap -q -o 8g -c "T:=14;; MODULUS:=16427;; LAMINT:=[1,4865,5100,6331,13751];;" verify_gap.g
```

```bash
gcc -O3 -march=native -fopenmp -o brute2d brute2d.c && ./brute2d 16 65581 1,36402,29318,41058,42575 ../data/cap_points_c.txt
```

```bash
gp -q verify_pari.gp
```

```bash
gp -q run_ext.gp
```

```bash
gcc -O3 -march=native -fopenmp -o seed_census seed_census.c && ./seed_census 14 16427 && ./seed_census 16 65581 1,36402,29318,41058,42575
```

Durées (4 cœurs) : GAP 7 s ; force brute t = 16 : 27 s ; PARI < 2 s ; recensement s = 14 : 8 s,
s = 16 : ≈ 10 min. Les listes de points (régénérables, ≈ 10 Mo) ne sont pas conservées ; leurs
SHA-256 sont dans `logs/cap_points_sha256.txt` (GAP et C identiques). Empreintes du dossier :
`sha256sum -c SHA256SUMS`.
