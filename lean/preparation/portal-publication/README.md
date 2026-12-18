# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact vertex-weighted graph burning at cubic-root growth

## Original statement

    Let \(G\) be a nonempty finite simple connected graph with a positive integer delay \(w(v)\) at each vertex. Write \(n=|V(G)|\) and \(w_{\max}=\max_{v\in V(G)}w(v)\). Let \(b_w(G)\) be the earliest round by which a legal source calendar can activate every vertex.
    
    Is it true that for every real \(C>0\) there is a nonnegative integer \(N\) such that every such weighted graph with \(n\ge N\) and \(w_{\max}\le C n^{1/3}\) satisfies
    \[
    b_w(G)\le \left\lceil\sqrt{n w_{\max}}\right\rceil
    \]
    ?

## Source or original work

    Tianxing Yu, Disproving the Vertex-Weighted Graph Burning Conjecture and Tighter General Upper Bounds, arXiv 2612.24508v1, Section 5, Question 5.2, page 10. This is the asymptotic cubic-root clause.

## Definitions and assumptions

    Rounds are numbered \(1,2,\ldots\), and all vertices start inactive. In round \(t\), the calendar can choose no source or choose one vertex that is inactive at the start of the round. Source selection and transmission occur concurrently. A selected source activates in that round, and a vertex receiving fire activates in the round it receives it. A vertex \(v\) first activated in round \(t\) transmits to all its neighbors in round \(t+w(v)\). Activated vertices stay active. A calendar completes by round \(k\) if every vertex is active at the end of that round.
