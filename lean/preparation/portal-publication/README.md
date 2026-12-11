# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Matrix measure for the Jacq–Lardizabal triangular pair on the half-line

## Original statement

    Do the blocks of this half-line walk meet the existence criterion in Theorem One dot One for a matrix measure on the real line with positive definite Hankel matrices of every order, for which the polynomials of the block three-term recurrence are orthogonal?
    
    Precisely, are $A$ and $C$ nonsingular, and is there a sequence $(S_n)_{n\ge0}$ of real $4\times4$ matrices, with $S_n$ nonsingular for every $n\ge0$, such that
    $$
    S_n^{\mathsf T}S_n = C^{-n}(S_0^{\mathsf T}S_0)A^n
    \qquad\text{for every integer }n\ge1?
    $$
    The symmetry condition of the theorem is automatic because every diagonal block is zero. If the criterion is met, the authors also ask for an explicit expression for the matrix measure.

## Source or original work

    Thomas S. Jacq and Carlos F. Lardizabal. Open Quantum Random Walks on the Half-Line: The Karlin–McGregor Formula, Path Counting and Foster’s Theorem. Journal of Statistical Physics, volume 169, pages 547–594, 2017. Section Seven, item three, final three sentences, on page twenty-three of the third arXiv version.

## Definitions and assumptions

    On the nonnegative integers, use the absorbing-boundary block matrix of Equation Three dot One. Its diagonal blocks are zero, its upper blocks are $[R]$, and its lower blocks are $[L]$. The two transition matrices in Equation Five dot Thirty-One are
    $$
    L=\frac1{\sqrt3}\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
    R=\frac1{\sqrt3}\begin{pmatrix}1&0\\-1&1\end{pmatrix}.
    $$
    For either real matrix $B=L,R$, the block $[B]=B\otimes B$ represents $X\mapsto BXB^*$ in the paper’s vectorization. Put $A=[R]$ and $C=[L]^{\mathsf T}$ so that the lower block in Theorem One dot One is $C^{\mathsf T}$.
