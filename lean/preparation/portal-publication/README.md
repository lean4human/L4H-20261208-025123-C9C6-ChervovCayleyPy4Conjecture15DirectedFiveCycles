# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    CayleyPy-4 Conjecture 15 for directed consecutive 5-cycles

## Original statement

    Does there exist a fixed rotation convention and a fixed interpretation of $D$ for which the printed period-four formula in the $k=5$ clause of Conjecture 15 holds for every pair of integers $L\ge4$ and $N\ge L+9$?
    
    $$
    D(L,N)=L\left\lfloor\frac{t+1}{4}\right\rfloor+
    \mathbf{1}_{(t+1)\equiv0\pmod 4},
    \qquad t=N-(L+1).
    $$
    
    Here $D$ is either the maximum directed distance from the central word to a vertex or the maximum directed distance over all ordered pairs of vertices. The same rotation convention and interpretation must work for every pair $(L,N)$.

## Source or original work

    A. Chervov et al., CayleyPy-4, arXiv:2603.22195v1, §8.8, Conjecture 15, k = 5 clause (printed p. 74). Section 4.2.1 defines the consecutive cycles. Definitions 2–4 in §10.1 distinguish diameter from eccentricity at a basepoint.

## Definitions and assumptions

    The vertices of the Schreier coset graph $S_N/(S_L\times S_{N-L})$ are the binary words of length $N$ with exactly $L$ zeros. The central word is $0^L1^{N-L}$. For each $0\le i\le N-5$, the cycle on positions $i,\ldots,i+4$ acts by rotating that window one place to the left, or one place to the right under the other convention. Fix that direction for all windows. The windows stay within the word, and each generator contributes only its chosen directed move. A directed distance is the length of a shortest directed path. In Lean the proposed value is expressed as the least common upper bound on the number of moves needed to reach every target in the chosen reading.
