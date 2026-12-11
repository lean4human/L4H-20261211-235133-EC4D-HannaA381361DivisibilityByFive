# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s divisibility-by-five conjecture for OEIS A381361

## Original statement

    Let $A(x)$ be the formal power series specified below. Define the terms $a(n)$ of OEIS A381361 by its exponential generating function
    $$A(x)=\sum_{n\ge 0} a(n)\frac{x^n}{n!}.$$
    Show that $a(n)$ is divisible by $5$ for every natural number $n>4$.

## Source or original work

    Paul D. Hanna, OEIS entry A381361. Second comment in revision 25. The name gives the defining equation, the opening formula line gives the exponential generating function, and the offset gives the starting index.

## Definitions and assumptions

    Work in $\mathbb{Q}[[x]]$. The series $A$ has constant coefficient $1$ and is specified by
    $$A(x)=\exp\!\left(\int_0^x \operatorname{abs}\!\left((A(t)^2)^{-1}\right)\,dt\right).$$
    The integral denotes the formal antiderivative with zero constant coefficient, and $\operatorname{abs}$ takes the absolute value of each coefficient of a series.
