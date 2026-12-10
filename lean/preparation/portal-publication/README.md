# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Critical values of two-qubit Pauli rotation circuits (Conjecture 3)

## Original statement

    Choose an ordered list $P=(P_1,\ldots,P_{15})$ of two-qubit Pauli words $A\otimes B$ with $A,B\in\{I,X,Y,Z\}$ and $A\otimes B\ne I_4$. With one independent angle per rotation, define
    $$
    F_P(\theta)=\prod_{j=1}^{15}\left(\cos(\theta_j/2) I_4-i\sin(\theta_j/2)P_j\right)\in SU(4),
    $$
    where the factors are multiplied from left to right in increasing order of $j$. Let $C_P=\{\theta:\operatorname{rank}_{\mathbb R}DF_P(\theta)<15\}$.
    
    For every such list $P$, if $\operatorname{rank}_{\mathbb R}DF_P(\theta)=15$ for almost every $\theta$, must the critical values satisfy $\dim_{\mathrm H} F_P(C_P)\le13$?

## Source or original work

    David Wierichs, Korbinian Kottmann, and Nathan Killoran, Unitary synthesis with optimal brick wall circuits, arXiv:2511.16736v1 (20 November 2025). §V, Conjecture 3, printed p. 9 (PDF p. 9), following the discussion of Fig. 8(b–c). This entry concerns the two-qubit Pauli product rotation case with target group $SU(4)$.

## Definitions and assumptions

    The Pauli words may repeat. Each angle is taken modulo $4\pi$, which makes the half-angle matrix formula periodic in each input. Almost everywhere refers to Haar measure on the torus. The Lean target uses the lift to $\mathbb R^{15}$ with Lebesgue measure. The lift preserves derivative ranks and the image of the critical set. Hausdorff dimension is measured in the Frobenius metric on complex matrices.
