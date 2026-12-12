module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

/-!
# Definitions for Written on the Wall II, Conjecture 434d

These definitions match the corresponding declarations in `Challenge.lean` and Google DeepMind's
`formal-conjectures` library (`FormalConjecturesForMathlib.Combinatorics.SimpleGraph`):

* `WOWII434d.IsDominating`
* `WOWII434d.IsNIndepDominatingSet`
* `WOWII434d.indepDominationNumber`
* `WOWII434d.szekeresWilfNumber`
* `WOWII434d.maxEccentricityVertices`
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

end WOWII434d
