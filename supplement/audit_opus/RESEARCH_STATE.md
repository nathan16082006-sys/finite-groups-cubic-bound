# RESEARCH_STATE — phase 5B (Claude), 30 novembre 2026

Branche : `claude/finite-groups-asymptotic-audit-hqnhhz`. Dossiers antérieurs du dépôt inchangés.

## État par piste

| Piste | État | Fichiers | Reprise |
|---|---|---|---|
| Audit de la preuve GPT (9 points) | **terminé : valide**, aucune erreur | `RAPPORT_PHASE5B.md` §3, `proofs/PREUVE_RECONSTITUEE.md` | relecture humaine experte ; formalisation Lean éventuelle (lemmes 0–6 sont élémentaires) |
| Vérificateurs indépendants | **terminés** (GAP, C, PARI ; ALL PASS) | `verifiers/`, `logs/` | — |
| Antériorité | recherche ouverte sans résultat contraire ; textes payants non lus | `lit/ANTERIORITE.md` §4 | GDT 1991, DT 1989, DFP 2005, Babai–Sós 1985, Carlet 2022 ; MathSciNet/zbMATH |
| Graines s = 14 (nouvelle famille 2^{42d}) | **démontré + certifié** | `proofs/NOUVEAUX_RESULTATS.md` §1, `data/seeds.json` | — |
| Minimalité de s = 14 | **calcul exhaustif** s ≤ 16 | `logs/seed_census.log` | 2e implémentation du recensement (facultatif) |
| Graines pour tout s pair ≥ 14 (C-graine) | [CONJ], heuristique en accord (140 vs ≈ 90 ; 6 640 vs ≈ 5 800) | idem §1 | preuve Lang–Weil/Chebotarev sur la variété (λ₂, λ₃, λ₄) ; **ne pas** lancer de campagne en degrés croissants |
| Prop. B (Berlekamp) ; théorème R (rigidité trace-linéaire) | **démontrés** | §2–3 | relecture ; vérifier l'emploi de la borne de Weil (Stichtenoth 3.7.8) |
| Non-prolongement sans (D) | certificats (5 cas) ; énoncé général [CONJ] | §4, `logs/run_ext.log` | Chebotarev pour corps de fonctions |
| Coefficient > 1/125 | ouvert ; piste 3-pour-1 réduite à un problème de caps, exploration négative à t ≤ 10 | §5, `logs/suborbit_greedy.log` | chercher un mécanisme exact non linéaire (cas « trois racines », caractères cubiques) |
| liminf N(k)/k³, densité en k | ouvert | — | aucun mécanisme d'ajustement de \|S\| connu |

## Graines aléatoires / non-déterminisme

`suborbit_greedy` (graines 1, 3, 7, 11) et `run_ext.gp` (`setrand(20261130)`) sont aléatoires ;
leurs résultats sont re-vérifiés (force brute ; certificats explicites imprimés). Tout le reste
est déterministe.

## Environnement

Ubuntu 24.04, GAP 4.12.1 et PARI/GP 2.15.4 (paquets apt `gap`, `pari-gp`), gcc 13 avec OpenMP,
4 cœurs, 15 Go. Aucune bibliothèque Python externe.
