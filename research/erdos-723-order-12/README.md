# Ternary dual code constraints for a projective plane of order 12

Erdős Problem 723 asks whether every finite projective plane has prime-power order. The order-12 existence question remains open. Hall and Wilkinson studied the ternary and binary codes of a hypothetical plane of order 12. [Problem statement](https://www.erdosproblems.com/723) · [Hall and Wilkinson, 1984](https://doi.org/10.1016/0097-3165(84)90004-9)

Assume a projective plane of order 12 exists. Write a ternary word as disjoint sets $S$ and $T$ of points labelled $+1$ and $-1$. All other points have label $0$. For a line $\ell$, write $a_\ell=|S\cap\ell|$ and $b_\ell=|T\cap\ell|$. The word belongs to the dual incidence code when $a_\ell\equiv b_\ell\pmod 3$ for every line.

**The minimum nonzero support size is 18 or 24.** At size 18 there are nine points of each sign. The line counts $(a_\ell,b_\ell)$ are among $(0,0)$, $(1,1)$, $(3,0)$, and $(0,3)$. Equivalently, a size-18 word is specified by two disjoint nine-point sets in which every secant of either set contains exactly three points of that set and misses the other set. The size-18 case remains open here.

## Counting on the lines through a point

Let $A=|S|$ and $B=|T|$. Put $u_\ell=\max(0,(a_\ell+2b_\ell)/3-1)$ and $v_\ell=\max(0,(2a_\ell+b_\ell)/3-1)$. There are 13 lines through each point, and each other point lies on exactly one of them. Thus

$$
\sum_{\ell\ni x}u_\ell=\frac{A+2B-27}{3}\quad(x\in S),
\qquad
\sum_{\ell\ni y}v_\ell=\frac{2A+B-27}{3}\quad(y\in T).
$$

If both signs occur, the nonnegativity of both sums gives $A+B\ge 18$. With a single sign the corresponding sum gives a lower bound of 27. Equality at 18 forces $A=B=9$ and both sums to vanish. This gives the four line types above. Conversely, if both nine-point sets satisfy the secant condition, every line through $x\in S$ has $a_\ell+2b_\ell\le 3$. The sum of these weighted counts through $x$ is $39$, so each one is $3$. The corresponding count through a point of $T$ handles the lines that miss $S$.

Counting ordered pairs of points on lines gives

$$
\sum_\ell(a_\ell+2b_\ell)^2=(A+2B)^2+12(A+4B).
$$

The line congruence makes the left side a multiple of 9. The preceding sums through points give $3\mid A+2B$, so $3\mid A+B$. A word of size 24 comes from subtracting the incidence vectors of two distinct lines. Their common point cancels, and each line contributes twelve points.

## Why size 21 is impossible

Assume $A+B=21$ and exchange the signs if needed so that $A\le B$. The sum through a point of $T$ gives $2A+B\ge27$ and $2A+B\equiv0\pmod3$. Hence $(A,B)$ is either $(6,15)$ or $(9,12)$.

With $(6,15)$ the sum of $v_\ell$ through each negative point is zero. Every mixed line then has one point of each sign. A positive point would need 15 distinct lines to join the negative points, but only 13 pass through it.

With $(9,12)$ the sum of $u_\ell$ through a positive point is 2, and the sum of $v_\ell$ through a negative point is 1. Summing over the two sign sets gives $\sum_\ell a_\ell u_\ell=18$ and $\sum_\ell b_\ell v_\ell=12$. A mixed line can have counts $(1,1)$, $(1,4)$, or $(2,2)$, because $v_\ell\le1$ on any line meeting $T$. Each of these types has $a_\ell u_\ell\le b_\ell v_\ell$. A line containing only positive points contributes to the first sum only if it contains at least six of them. Therefore at least one such line exists.

If a positive point were off that line, its joins to the six or more points on the line would be distinct. At most two joins could have $u_\ell>0$. Each other join would be a positive triple and would require another positive point off the line, with at most two such points available. Thus all nine positive points lie on one line. That line accounts for the full sum of $u_\ell$ at each positive point, so each mixed line has type $(1,1)$.

Each negative point must now lie on exactly one pure negative line containing six negative points. These sextuples partition the twelve negative points into two sets. A line joining a negative point in each set meets the negative support in exactly two points. Mixed lines contain only one negative point, so the join is pure negative, contradicting the line congruence.

## Lean verification

The Lean file gives the proofs for Mathlib's `Configuration.ProjectivePlane`. The declarations `ternary_dual_minimum_support`, `no_support_twenty_one`, `support_eighteen_structure`, and `balance_iff_disjoint_triple_systems` depend on `propext`, `Classical.choice`, and `Quot.sound`. [Lean source](OrderTwelveTernary.lean)

The file was checked with Lean 4.33.1 in the dependency environment pinned by Formal Conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From that checkout, with its Mathlib dependencies installed, run the following command with the path to the Lean source. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/723.lean#L62-L65)

```sh
lake env lean -DwarningAsError=true /path/to/OrderTwelveTernary.lean
```
