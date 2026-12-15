# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does transfinite diameter determine the infimum of polynomial unit sublevel areas?

## Original statement

    For any two closed infinite sets $F,G\subseteq\mathbb{C}$, does $d_\infty(F)=d_\infty(G)$ imply $\mu(F)=\mu(G)$?

## Source or original work

    Paul Erdős, Fritz Herzog and George Piranian, Metric properties of polynomials, Journal d’Analyse Mathématique 6 (1958), 125–148. DOI 10.1007/BF02790232. §4, Problem 4, printed p. 135, first question. Equation (1) on p. 125 and the opening of §4 give the polynomial and area conventions.

## Definitions and assumptions

    A root set $F\subseteq\mathbb{C}$ is closed and infinite. For every positive integer $m$ and tuple $(a_1,\ldots,a_m)\in F^m$, put $p_a(z)=\prod_{k=1}^{m}(z-a_k)$. Repeated roots are allowed. Let $\lambda_2$ be planar Lebesgue measure and define
    $$
    \mu(F)=\inf_{\substack{m\ge1\\a\in F^m}}\lambda_2\bigl(\{z\in\mathbb{C}:|p_a(z)|<1\}\bigr).
    $$
    For $n\ge2$ define the finite Fekete diameter $d_n(F)$ and the transfinite diameter $d_\infty(F)$ by
    $$
    d_n(F)=\sup_{(z_1,\ldots,z_n)\in F^n}\left(\prod_{1\le i<j\le n}|z_i-z_j|\right)^{1/\binom{n}{2}},
    \qquad d_\infty(F)=\lim_{n\to\infty}d_n(F).
    $$
    The suprema and limit use the extended nonnegative reals, so unbounded $F$ is included. The finite Fekete diameters are nonincreasing for $n\ge2$.
