# A time-symmetric optimal reversal of one more than a power of two piles of two cards

## Original statement

Let $m\ge1$, $n=2^m+1$ and $W=\lceil n(2n-1)/3\rceil$. There are positions $P_0,P_1,\dots,P_W$ such that $P_0$ is the start $\{1,1\},\dots,\{n,n\}$, $P_W$ is the reversed position, each $P_{t+1}$ arises from $P_t$ by one move, and $P_{W-t}=\sigma(P_t)$ for every $0\le t\le W$, where $\sigma$ renames every card $v$ to $n+1-v$.

## Source or original work

Martin Strehler, arXiv 2612.11309 version 1, Section 1, list of results, item 2; construction in Section 4.

## Definitions and assumptions

Cards are named by their starting pile, so pile $i$ starts as $\{i,i\}$ and must end as $\{n+1-i,n+1-i\}$. A move exchanges a card $x$ of pile $i$ with a card $y\ne x$ of pile $i+1$. The renaming $\sigma$ exchanges the start and the reversed position.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 1, Introduction

https://arxiv.org/pdf/2612.11309v1

Paper 6b2a01fcc055d8e48efa95e3 / 9 / s1

SHA-256: 14a0a0020f6a06114448902fc4dbec09adad6d8dd83f56253509fbefbd46edc4

Page 1, Section 1, list of results, item 2

2. a new construction for n = 2^m + 1 that is invariant under time reversal combined with renaming v ↦ n + 1 − v, with a complete proof (Theorem 12);
