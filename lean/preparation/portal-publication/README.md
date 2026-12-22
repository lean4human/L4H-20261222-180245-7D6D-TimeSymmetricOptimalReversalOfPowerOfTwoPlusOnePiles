# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A time-symmetric optimal reversal of one more than a power of two piles of two cards

## Original statement

    Let $m\ge1$, $n=2^m+1$ and $W=\lceil n(2n-1)/3\rceil$. There are positions $P_0,P_1,\dots,P_W$ such that $P_0$ is the start $\{1,1\},\dots,\{n,n\}$, $P_W$ is the reversed position, each $P_{t+1}$ arises from $P_t$ by one move, and $P_{W-t}=\sigma(P_t)$ for every $0\le t\le W$, where $\sigma$ renames every card $v$ to $n+1-v$.

## Source or original work

    Martin Strehler, arXiv 2612.11309 version 1, Section 1, list of results, item 2; construction in Section 4.

## Definitions and assumptions

    Cards are named by their starting pile, so pile $i$ starts as $\{i,i\}$ and must end as $\{n+1-i,n+1-i\}$. A move exchanges a card $x$ of pile $i$ with a card $y\ne x$ of pile $i+1$. The renaming $\sigma$ exchanges the start and the reversed position.
