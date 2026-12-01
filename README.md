# Locally maximal product-free sets in finite groups II

**Research Preview — not peer reviewed** · 1 December 2026

AI-generated research under the supervision of Nathan Bellavia. Mathematical proofs, computations and formalisation were performed by AI systems; no personal proof, verifier execution or specialist review by the supervisor is asserted.

For s in {14,16}, d ≥ 1 coprime to 6 and q = 2^(sd), the construction gives a group of order q³ with an LMPFS of size 5(q−1). The three seeds, existence statements, N(k) and 1/125 ≤ limsup N(k)/k³ ≤ 9, together with optimality of exponent three, are formalised in Lean 4. The central lift and square law are formalised; exact class and exponent are additional written-proof results. No claim for all k or optimal constant. Part I's written 27/8 upper coefficient is not certified here. No historical priority claim.

- [Article PDF](main.pdf) and [standalone LaTeX](main.tex)
- [Supplement PDF](supplement/supplement.pdf) and [reproduction guide](supplement/README.md)
- [Lean project and recorded logs](supplement/formalization/README.md)
- [Exact statement correspondence](registry/LEAN_CORRESPONDENCE.md), [theorems](registry/THEOREMS.md), [contributions](registry/CONTRIBUTIONS.md)
- [Licensing](LICENSE.md) and [third-party notices](THIRD_PARTY_NOTICES.md)

`sha256sum -c SHA256SUMS` verifies this distribution. `pdflatex -halt-on-error main.tex` twice rebuilds the article. The supplement is independently distributable and includes the Lean sources and dependencies' version pins, not vendored external packages. No remote repository, DOI, platform submission or publication has been created. Citation metadata is a local draft; update the URL only after a real release.
