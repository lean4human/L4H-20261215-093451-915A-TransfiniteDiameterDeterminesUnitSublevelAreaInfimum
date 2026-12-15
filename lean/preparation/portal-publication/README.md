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

## Source attribution

Authors: Paul Erdős, Fritz Herzog, George Piranian

Location: §4, Problem 4, printed p. 135, first question. Equation (1) on p. 125 and the opening of §4 give the polynomial and area conventions.

Tony Feng et al. report and check Aletheia’s capacity-zero counterexample. Subhajit Ghosh and Koushik Ramachandran give counterexamples at each positive capacity below one.

Previous manuscript commit: `af9002d06632afce7be2729cbacb9cce8b3ec72e`

## 中文题名

超限直径能否决定多项式单位次水平集面积的下确界？

## 中文题面

对任意两个闭无限集 $F,G\subseteq\mathbb{C}$，若 $d_\infty(F)=d_\infty(G)$，是否必有 $\mu(F)=\mu(G)$？

## 中文假设

设根集 $F\subseteq\mathbb{C}$ 闭且无限。对每个正整数 $m$ 和根组 $(a_1,\ldots,a_m)\in F^m$，令 $p_a(z)=\prod_{k=1}^{m}(z-a_k)$，允许重根。以 $\lambda_2$ 表示平面勒贝格测度，定义
$$
\mu(F)=\inf_{\substack{m\ge1\\a\in F^m}}\lambda_2\bigl(\{z\in\mathbb{C}:|p_a(z)|<1\}\bigr).
$$
对 $n\ge2$，有限费克特直径 $d_n(F)$ 和超限直径 $d_\infty(F)$ 定义为
$$
d_n(F)=\sup_{(z_1,\ldots,z_n)\in F^n}\left(\prod_{1\le i<j\le n}|z_i-z_j|\right)^{1/\binom{n}{2}},
\qquad d_\infty(F)=\lim_{n\to\infty}d_n(F).
$$
上确界和极限均在扩展非负实数中取，因此包括无界的 $F$。有限费克特直径从 $n\ge2$ 起单调不增。

## 中文来源说明

Paul Erdős、Fritz Herzog 与 George Piranian，《Metric properties of polynomials》，Journal d’Analyse Mathématique 第 6 卷（1958 年），第 125–148 页。DOI 10.1007/BF02790232。第 4 节第 4 题，印刷页 135，第一问。印刷页 125 的式（1）与第 4 节开头给出多项式和面积约定。

## Mathematical value

The target fixes precisely what determination by a single geometric invariant means, permitting a counterexample to certify the negative answer.

## 中文价值说明

把超限直径决定面积下确界的含义固定为全称命题，使反例可以直接核验原问的否定答案。
