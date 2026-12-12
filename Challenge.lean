module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

/-!
# Advertised Statement: Written on the Wall II, Conjecture 434d

For every finite simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \mathrm{SW}(G^c) - c(G[N[B]]) + 2,$$
where $i(G)$ is the independent domination number of $G$, $\mathrm{SW}(G^c)$ is the
Szekeres–Wilf number of the complement graph $G^c$ (the maximum minimum degree over
all nonempty induced subgraphs of $G^c$), $B$ is the set of vertices of maximum
eccentricity (the periphery of $G$), $N[B]$ is the closed neighbourhood of $B$, and
$c(G[N[B]])$ is the number of connected components of the induced subgraph $G[N[B]]$.

*Source:* E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc* (Conjecture 434d),
and Google DeepMind `formal-conjectures` (`FormalConjectures.WrittenOnTheWallII.GraphConjecture434d`).
-/

@[expose] public section

namespace WOWII434d

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in `D`
or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-independent dominating set is an independent dominating set of cardinality `n`. -/
@[mk_iff]
structure IsNIndepDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : IsDominating G D
  card_eq : D.card = n

/-- The independent domination number `i(G)`: minimum size of an independent dominating set. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsNIndepDominatingSet G n D}

/-- The Szekeres–Wilf number of `G`: the largest minimum degree of a nonempty induced subgraph. -/
def szekeresWilfNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.powerset.sup fun S =>
    if h : S.Nonempty then S.inf' h fun v => (S.filter (G.Adj v)).card else 0

/-- The set of vertices of maximum eccentricity (the periphery of `G`). -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

theorem conjecture434d (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let B := WOWII434d.maxEccentricityVertices G
    let NB : Set α := B ∪ {v | ∃ u ∈ B, G.Adj u v}
    (WOWII434d.indepDominationNumber G : ℤ) ≤
      WOWII434d.szekeresWilfNumber Gᶜ - Nat.card (G.induce NB).ConnectedComponent + 2 := by
  sorry

end WOWII434d
