# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Two cubic baths uniquely select all five modes

## Original statement

    Let $J_3(x)=|x|^3\operatorname{sgn}(x)$ (so $J_3(0)=0$). For energies $\varepsilon\in\mathbb R^5$ and positive weights $F,G$, put $f_i=F_i/\sum_jF_j$, $g_i=G_i/\sum_jG_j$ and $A_{ij}=J_3(\varepsilon_j-\varepsilon_i)(f_if_j-g_ig_j)$. A nonempty set $S\subseteq\{1,\dots,5\}$ is selected if some $\eta$ satisfies $(A\eta)_i=0,\ \eta_i>0$ for $i\in S$ and $(A\eta)_i<0,\ \eta_i=0$ for $i\notin S$; its occupation vector is normalized by $\sum_i\eta_i=1$. Claim: at $\varepsilon=(1,2,3,4,5)$, $F=(5,4,4,4,4)$, $G=(6,6,3,3,3)$ (i.e. $f=(5,4,4,4,4)/21$, $g=(6,6,3,3,3)/21$) the only selected set is $\{1,\dots,5\}$, and its unique normalized selection vector is $\eta=(14,56,21,8,1)/100$. Moreover there is a nonempty open set $U$ of parameters $(\varepsilon,F,G)\in(\mathbb R^5)^3$, all with strictly increasing energies and positive $F,G$, such that at every point of $U$ the only selected set is the full set and it has exactly one normalized selection vector. Hence $M_S=5>3=2M_B-1$ for $M_B=2$.

## Source or original work

    The cited manuscript, version 2.

## Definitions and assumptions

    Fixed parameters $\varepsilon=(1,2,3,4,5)$, $f=(5,4,4,4,4)/21$, $g=(6,6,3,3,3)/21$ (given via $F=(5,4,4,4,4)$, $G=(6,6,3,3,3)$ and normalization, as in the proof), $d=3$.
