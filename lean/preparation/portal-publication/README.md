# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Closed-form optimal success for equal-overlap ensembles, nonincreasing for overlaps between zero and one

## Original statement

    Let $n\ge1$ and let $\phi_1,\dots,\phi_n\in\mathbb C^d$ ($d$ arbitrary finite) be unit vectors with $\langle\phi_i|\phi_j\rangle=c$ for all $i\ne j$, i.e. Gram matrix $G=(1-c)I+cJ$ ($J$ the all-ones matrix). With equal priors $1/n$, the optimal success probability $\max_M\frac1n\sum_i\langle\phi_i|M_i|\phi_i\rangle$ over POVMs equals $F_n(c)=\frac{\bigl(\sqrt{1+(n-1)c}+(n-1)\sqrt{1-c}\bigr)^2}{n^2}$, including the singular cases $c=1$ and $c=-1/(n-1)$. Moreover, for every $n\ge1$, $F_n$ is nonincreasing on $[0,1]$.

## Source or original work

    The cited manuscript, version 3.

## Definitions and assumptions

    Gram matrix $(1-c)I+cJ$ (positive semidefiniteness is automatic for a Gram matrix, i.e. $-1/(n-1)\le c\le1$); equal priors $1/n$; there are $n\ge1$ states.
