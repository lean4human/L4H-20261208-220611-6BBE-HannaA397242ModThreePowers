# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s residue-one conjecture modulo 3 for OEIS A397242

## Original statement

    Let $(a(m))_{m\ge 0}$ be the integer sequence A397242 with ordinary generating series $A(x)=\sum_{m\ge 0} a(m)x^m$ defined by the formal identity
    
    $$A(x)=\exp\!\left(x+\sum_{m\ge 2}\frac{m^2-1}{m^2}a(m)x^m\right).$$
    
    Paul D. Hanna conjectured that for every positive integer $n$,
    
    $$a(n)\equiv 1\pmod{3}\quad\Longleftrightarrow\quad \exists k\in\mathbb Z_{\ge 0},\ \bigl(n+2=3^k\ \text{or}\ n+2=2\cdot 3^k\bigr).$$

## Source or original work

    Paul D. Hanna added the conjecture in revision #2 of OEIS A397242 on 19 June 2026. The defining equation is the entry name and the original Formula (1). The conjecture is the second paragraph of COMMENTS and is retained in revision #23.

## Definitions and assumptions

    The defining identity is in $\mathbb Q[[x]]$. The sequence is indexed from $0$, the congruence is in $\mathbb Z$, and the exponent $k$ may be $0$.
