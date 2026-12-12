# Written on the Wall II — Conjecture 434d (Lean 4 Formal Proof)

**Author:** Ryan Bethencourt (`rbethencourt`)  
**Status:** Complete, zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), verified by `lake comparator --paranoid` (6 independent kernels).  
**Registry Submission:** Prepared for the [Palomar Registry](https://submit.palomar-registry.org/).

## Theorem Proved

For every finite simple connected graph $G = (V, E)$ on $n > 3$ vertices,

$$i(G) \le \mathrm{SW}(G^c) - c\bigl(G[N[B]]\bigr) + 2,$$

where:
- $i(G)$ is the independent domination number of $G$,
- $\mathrm{SW}(G^c) = \max_{\emptyset \ne S \subseteq V} \delta(G^c[S]) = \max_{\emptyset \ne S \subseteq V}\bigl(|S| - 1 - \Delta(G[S])\bigr)$ is the Szekeres–Wilf number of the complement graph $G^c$,
- $B = \{v \in V : \operatorname{ecc}_G(v) = \operatorname{diam}(G)\}$ is the periphery (vertices of maximum eccentricity),
- $N[B] = B \cup N(B)$ is the closed neighbourhood of $B$, and
- $c(G[N[B]])$ is the number of connected components of the induced subgraph $G[N[B]]$.

In fact, `WOWII434d.indepDominationNumber_le_sw_sub_packing` proves a strictly stronger, connectivity-free theorem: for *every* nonempty finite simple graph $G$ and *every* set $P \subseteq V$ of non-isolated vertices whose closed neighbourhoods are pairwise disjoint and non-adjacent ($\operatorname{dist}_G(b_1, b_2) \ge 4$),

$$i(G) \le \mathrm{SW}(G^c) - |P| + 2.$$

This inequality is tight for every $k = |P| \ge 1$ and $m \ge 0$ on $G = k K_2 \sqcup m K_1$, and implies Conjecture 434d for *any* vertex subset $B \subseteq V$ (not only maximum-eccentricity vertices).

## Proof Idea (15-Line Minimal-Set + Pigeonhole Book Proof)

1. Consider all subsets $S \subseteq V$ containing $\bigcup_{b \in P} N[b]$ such that every vertex $d \in V \setminus S$ satisfies $N(b) \subseteq N(d)$ for at least **two** vertices $b \in P$. Choose a **minimum-cardinality** such $S$.
2. Let $v^* \in S$ maximize degree in $H = G[S]$, and set $R = S \setminus N_H[v^*]$. By definition of the Szekeres–Wilf number of $G^c$, $|R| = |S| - 1 - \Delta(G[S]) \le \mathrm{SW}(G^c)$.
3. By minimality of $S$, at most one $b \in P$ loses all its neighbours in $R$ (either $v^* \in N[b_0]$ for a unique $b_0 \in P$, or $v^* \notin \bigcup_{b \in P} N[b]$ and $N(b) \subseteq N(v^*)$ for at most one $b \in P$). Hence there is a subset $J \subseteq P$ with $|J| \ge |P| - 1$ such that every $b \in J$ lies in $R$ and has a neighbour $a_b \in R$.
4. The set $A = \{a_b : b \in J\} \subseteq R$ is independent (as $N[b]$ are pairwise non-adjacent). Extend $A$ to a maximal independent subset $I_R \subseteq R$, and set $I = \{v^*\} \cup I_R$.
5. Then $I$ is independent in $G$, dominates $S$ (via $v^*$ and $I_R$), and dominates every $d \in V \setminus S$ by the **pigeonhole principle**: $d$ covers $N(b)$ for at least two $b \in P$ while $|P \setminus J| \le 1$, so some $b \in J$ has $a_b \in A \subseteq I$ adjacent to $d$.
6. Finally, $J \subseteq R \setminus I_R$ (since $b \sim a_b \in I_R$), giving $|I| = 1 + |I_R| \le 1 + |R| - |J| \le \mathrm{SW}(G^c) - |P| + 2$.

## Repository Layout

- [`Challenge.lean`](Challenge.lean) — Self-contained Mathlib-only statement (`WOWII434d.conjecture434d`).
- [`Solution.lean`](Solution.lean) — Connects `WOWII434d.conjecture434d` to the complete proof.
- [`WOWII434d/Defs.lean`](WOWII434d/Defs.lean) — Exact definitions matching `Challenge.lean` and `FormalConjecturesForMathlib`.
- [`WOWII434d/Proof.lean`](WOWII434d/Proof.lean) — Complete zero-`sorry` proof of both the general 3-packing theorem and Conjecture 434d.
- [`paper/conjecture434d.tex`](paper/conjecture434d.tex) & [`paper/conjecture434d.md`](paper/conjecture434d.md) — Short mathematical paper describing the proof and Open RSI + Lean 4 methodology.
- [`comparator.json`](comparator.json) & [`formalization.yaml`](formalization.yaml) — Palomar Registry verification and metadata manifests.

## Local Verification

```bash
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
bash scripts/verify-comparator.sh   # Linux (with bwrap); on macOS: lake comparator --inadvisably-no-sandbox --paranoid
```

## License

Apache-2.0. See [`LICENSE`](LICENSE).
