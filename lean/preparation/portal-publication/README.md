# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do 1-sums or bridge joins preserve graphical symplectic matroid representability? (Ganguly, Question 9.2)

## Original statement

    Let \(F\) be a field of characteristic \(2\) with at least four elements. For a finite multigraph \(G\), write \(\mathcal S(G)\) for Chow's graphical symplectic matroid. Take two finite multigraphs with an arbitrary designated vertex in each, and suppose both of their graphical symplectic matroids are representable over the same field \(F\).
    
    A \(1\)-sum identifies the two designated vertices in the disjoint union and keeps all the original edge IDs. A bridge join keeps the two vertex sets disjoint and adds one new edge between the designated vertices.
    
    Question 9.2 asks about preservation under each operation. Is there any such field \(F\) over which the \(1\)-sum is \(F\)-representable for every such pair and choice of vertices, or over which the bridge join is \(F\)-representable for every such pair and choice of vertices? In each case, it is the graphical symplectic matroid of the resulting graph whose representability is required.

## Source or original work

    Sayantan Ganguly, Representability of Graphical Symplectic Matroids, arXiv:2611.01241v2 (2026). Question 9.2 in §9 (printed p. 39), with Definitions 2.9–2.10 (pp. 9–10).

## Definitions and assumptions

    The multigraphs may have loops and parallel edges. For each edge \(e\), an admissible selection contains at most one of \(e\) and \(e^*\). The selection is independent in \(\mathcal S(G)\) if each component of the resulting spanning subgraph is a tree or is unicyclic with an odd number of starred edges on its unique cycle. Isolated vertices count as trees. A loop counts as a cycle of length one, and two parallel edges can form a cycle of length two.
    
    An \(F\)-representation is a full-row-rank matrix \(H=[X\mid Z]\) with \(k=\operatorname{rank}\mathcal S(G)\) rows and \(XZ^{\mathsf T}=ZX^{\mathsf T}\), with columns paired by edge. Its nonzero admissible \(k\)-column minors must be exactly the bases of \(\mathcal S(G)\). The field may be finite or infinite.
