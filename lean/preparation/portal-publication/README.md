# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zhang’s Question 3 on eventual ℓ-complexity stability

## Original statement

    Fix an integer $\ell>1$. For a positive multiple $n$ of $\ell$, the $\ell$-complexity $\lVert n\rVert_\ell$ is the least number of copies of $\ell$ needed to express $n$ using only addition, multiplication, and parentheses. Define
    $$
    A_\ell=\{n\in\ell\mathbb Z_{>0}\mid \lVert\ell^m n\rVert_\ell=m+\lVert n\rVert_\ell\ \text{for every integer } m\ge 0\}.
    $$
    For every integer $\ell>1$ and every $n\in\ell\mathbb Z_{>0}$, does there exist an integer $m_0\ge 0$ such that $\ell^{m_0}n\in A_\ell$?

## Source or original work

    Pengcheng Zhang, The 2-complexity of even positive integers, arXiv:2411.19364v1 (28 November 2024), Integers 24 (2024), A109. §4 “Further Questions,” Question 3, p. 10, the sentence asking whether every positive multiple reaches Aₗ after multiplication by a nonnegative power of ℓ. The definition of Aₗ immediately precedes the question. The definition of ℓ-complexity appears in §1, p. 2.

## Definitions and assumptions

    The expressions are finite, with a copy of $\ell$ at each leaf and addition or multiplication at each internal node. Both exponents range over the nonnegative integers, including zero.
