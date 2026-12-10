# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Klanderman et al.’s Conjecture 4.2 on Transfer System Compatibility

## Original statement

    Let $G$ be a finite group, let $e$ be its trivial subgroup, and let $T$ be a $G$-transfer system. Suppose the graph of transfer arrows has exactly two connected components, one containing $e$ and the other containing $G$, and the only arrow in the latter component is $G\to G$. Then $T$ is not lesser simply paired (LSP), and $(T,U)$ is a compatible pair, where $U$ is the least $G$-transfer system containing $T$ and the arrow $e\to G$.

## Source or original work

    Klanderman, Lewis, Monson, Shibata and Van Niel, Characterizing Transfer Systems for Non-Abelian Groups, arXiv:2511.13439v2. §4, Conjecture 4.2, printed p. 15 (PDF p. 15), both conclusions.

## Definitions and assumptions

    A $G$-transfer system is a relation on all subgroups of $G$. Its arrows $K\to H$ satisfy $K\le H$. The relation is reflexive, transitive and closed under conjugation. It is closed under restriction, meaning that $K\to H$ and $L\le H$ imply $K\cap L\to L$. Connected components are taken in the undirected graph with the subgroups as vertices and an edge for each transfer arrow between distinct subgroups.
    
    By Definition 2.14, an ordered pair $(T,U)$ is compatible if $T\subseteq U$ and, for all $B,C\le A\le G$, $B\to A$ in $T$ and $B\cap C\to B$ in $U$ imply $C\to A$ in $U$. A transfer system is saturated if $L\le K\le H$ and $L\to H$ imply $K\to H$. By Definitions 2.16–2.17, $T$ is LSP if every $U$ compatible with $T$ in this order is either the least saturated extension of $T$ or the complete transfer system of all subgroup inclusions.
