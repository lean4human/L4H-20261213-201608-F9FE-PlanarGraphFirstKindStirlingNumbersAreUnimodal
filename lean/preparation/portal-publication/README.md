# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Unimodality of Graphical Stirling Numbers of the First Kind for Planar Graphs

## Original statement

    For every planar graph $G$ on $n$ vertices, there exists an integer $k_0$ with $1\le k_0\le n$ such that
    $$s(G,1)\le \cdots \le s(G,k_0)\ge \cdots \ge s(G,n).$$

## Source or original work

    Daniel Yaqubi and Madjid Mirzavaziri, On the Graphical r-Stirling Numbers of the First Kind for Specific Graph Families, arXiv preprint, version one, 2026. Section 6, Further Work and Open Problems, Conjecture 6.1, page 24.

## Definitions and assumptions

    Let $G$ be a finite simple planar graph with $n\ge 1$ vertices. The graph may be disconnected.
    
    The graphical Stirling number of the first kind $s(G,k)$ counts permutations of the vertex set having exactly $k$ cycles, including fixed points as one-cycles. Each nonfixed vertex must be adjacent to its image under the permutation. An edge thus supports one two-cycle. In a cycle of length at least three, cyclic rotations give the same cycle and opposite orientations count separately.

## Source attribution

Authors: Daniel Yaqubi, Madjid Mirzavaziri

Location: Section 6, Conjecture 6.1, p. 24, and Theorem 3.7, p. 5, in arXiv:2602.02046v1.

Registration kind: `written-result`

Daniel Yaqubi and Madjid Mirzavaziri posed Conjecture 6.1. Their Theorem 3.7 gives the first-kind cycle-count sequence 2, 0, 5, 5, 1 for the planar five-cycle. That dip and later rise refute the claimed unimodality.

Previous manuscript commit: `71a97bddcd78c17217778357c67d90509259e39c`

## 中文题面

对每个有 $n$ 个顶点的平面图 $G$，存在整数 $k_0$ 满足 $1\le k_0\le n$，使得
$$s(G,1)\le \cdots \le s(G,k_0)\ge \cdots \ge s(G,n).$$
