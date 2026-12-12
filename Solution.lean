module

public import WOWII434d

@[expose] public section

/-!
# Proved Solution: Written on the Wall II, Conjecture 434d

This module connects `WOWII434d.conjecture434d` to its kernel-verified proof in `WOWII434d.Proof`.
-/

open SimpleGraph

theorem WOWII434d.conjecture434d {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let B := WOWII434d.maxEccentricityVertices G
    let NB : Set α := B ∪ {v | ∃ u ∈ B, G.Adj u v}
    (WOWII434d.indepDominationNumber G : ℤ) ≤
      WOWII434d.szekeresWilfNumber Gᶜ - Nat.card (G.induce NB).ConnectedComponent + 2 :=
  WOWII434d.conjecture434d_proof G h hn
