# Theorem R — trace-linear rigidity (corrected, secondary only)

**Status:** Claude Opus Phase 5B proof, revised following GPT coordination `NOTES.md` (1 December 2026). Further independent review of this optional result is recommended. It is not a dependency of Part II, and no Lean or human certification is claimed. The original audit is archived unchanged.

## Notation and Proposition B

Let F = GF(2^t), t even, q = |F|, and Λ ⊂ F* with L = |Λ| ≥ 1. For distinct λ, μ put w = λμ/(λ+μ) and, for c ≠ w,

    θ_{λμ}(c) = w³/((λ+μ)(c+w)²).

For c outside {λ, μ}, the cubic P(X) = (λ+μ)X³ + μX² + μX + μ+c has neither 0 nor 1 as a root; its roots are precisely the permitted normalized sums. At c=w it has a double root in F, and otherwise it has exactly one F-root iff Tr(θ_{λμ}(c))=1 (else zero or three roots).

Proof (Claude's Proposition B): set α=μ/(λ+μ), γ=(μ+c)/(λ+μ). Dividing by λ+μ and substituting X=Y+α gives Y³+bY+e, where b=λμ/(λ+μ)²≠0 and e=(c+w)/(λ+μ). If e=0, Y(Y²+b) has a double root. Otherwise put Y=√b Z to obtain Z³+Z+u with u=e/b^(3/2). The classical binary cubic criterion (Berlekamp–Rumsey–Solomon, 1967; Williams, 1975, as cited in the audit) gives exactly one root iff Tr(1/u)≠Tr(1)=0. Since Tr(v²)=Tr(v), this is Tr(b³/e²)=1, as required.

## Definition

A trace-linear certificate is (I,J,ε), where I⊂Λ, J⊂ the unordered distinct pairs of Λ, ε∈F₂, ε≠|I| mod 2, and, for every c∈F\E with E=Λ ∪ {w_π : π∈J},

    Σ_{λ∈I} Tr(c/λ) + Σ_{π∈J} Tr(θ_π(c)) = ε.

It guarantees horizontal coverage: c∉Λ equal to an excluded w is covered by Proposition B, while otherwise failure of all diagonal terms would force each of their traces to equal 1 and failure of the off-diagonal sufficient tests forces each off-diagonal trace to equal 0. This contradicts ε≠|I| mod 2. Condition (D) with odd |Λ| is the special case I=Λ, J=∅, ε=0.

## Theorem R

If q≥16(L²+1)² and such a certificate exists, then Σ_{λ∈I} λ⁻¹=0, |I| is odd, ε=0, and the total off-diagonal trace contribution vanishes on F\E. If the union of full cubic graphs C(Λ) is a cap, then I=Λ, so (D) holds and L is odd and at least five.

### Corrected proof

Put κ_π=√(w_π³/(λ+μ)). Using Tr(z²)=Tr(z), the identity is Tr(h(c))=ε outside E, where

    h(X)=AX+Σ_w K_w/(X+w),
    A=Σ_{λ∈I} 1/λ,   K_w=Σ_{π∈J:w_π=w} κ_π.

The grouping by w is essential: distinct pairs can share a pole. If h≠0 it has r≥1 simple poles, all F-rational, including infinity if A≠0; r≤1+|J|≤L². It has no independent constant term. A simple pole rules out h=g²+g+constant over the algebraic closure, since any pole of g²+g has even order. The smooth projective Artin–Schreier curve Y²+Y=h(X) is geometrically irreducible, with genus r−1 (standard Artin–Schreier genus formula; see Stichtenoth, *Algebraic Function Fields and Codes*, Proposition 3.7.8, cited by the audit). Every pole is totally ramified with one rational point above it; every regular rational point of the projective line has 1+(-1)^Tr(h(c)) rational points above it. Consequently the Hasse–Weil bound gives

    |Σ_{c regular in P¹(F)} (-1)^Tr(h(c))| ≤ (2r−2)√q.

For the sum S_fin over **finite** nonpoles, the contribution of infinity, if regular, must be removed; its magnitude is 1. Therefore

    |S_fin| ≤ (2r−2)√q + 1.

This is the correction to the original proof. All finite poles lie in E, and the q−|E| terms outside E have the same sign. At most |E| terms in E can cancel them, so |S_fin|≥q−2|E|≥q−3L² (using |E|≤L+|J|≤L²). With x=√q≥4(L²+1), one has x²−3L²>2L²x+1: indeed x(x−2L²)≥4(L²+1)(2L²+4)>3L²+1. This contradicts the upper bound. Hence h=0. Uniqueness of the grouped partial fractions forces A=0 and every K_w=0. It does NOT force each κ_π to vanish separately. Since F\E is nonempty, ε=0 and |I| is odd.

In the cap case, the even-degree diagonal test gives Tr(μ/λ)=1 for distinct parameters and Tr(1)=0. For every μ∈Λ the relation A=0 gives 0=|I|−[μ∈I] mod 2. Since |I| is odd, every μ lies in I. Thus I=Λ. One parameter cannot sum reciprocally to zero, and three parameters satisfying reciprocal dependence necessarily form a forbidden triple: ν=λμ/(λ+μ), a=μ/(λ+μ) gives λa³+μ(1+a)³=ν. Therefore L≥5. ∎

## Scope

For the specific full-orbit group construction of Part II, |G|/|S|³ tends to 1/L³ along growing q with fixed L. Theorem R excludes improving the limiting coefficient beyond 1/125 **by the defined trace-linear certificates**, at its stated size threshold. Part II's five-parameter family attains that coefficient in this restricted class. This does not exclude other cyclotomic caps, other coverage certificates (e.g. involving three-root cases or multiplicative characters), other groups, or a larger global limsup. It does not show that all larger odd seeds in small degrees are absent, or that all seeds without (D) fail in all extensions. No result here is needed for the main lower bound.
