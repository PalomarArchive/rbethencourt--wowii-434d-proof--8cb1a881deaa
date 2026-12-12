module

public import WOWII434d.Defs

/-!
# Proof of Written on the Wall II, Conjecture 434d

We prove a strictly stronger, connectivity-free theorem:

**Non-Isolated 3-Packing Szekeres–Wilf Complement Theorem.**
For every nonempty finite simple graph $G = (V, E)$ and every set $P \subseteq V$ of
non-isolated vertices whose closed neighbourhoods $N[b]$ ($b \in P$) are pairwise disjoint
and have no edges between them (equivalently, $\operatorname{dist}_G(b_1, b_2) \ge 4$ for
distinct $b_1, b_2 \in P$),
$$i(G) \le \mathrm{SW}(G^c) - |P| + 2.$$

Applying this theorem to one vertex $b_C \in B$ from each connected component $C$ of $G[N[B]]$
yields Written on the Wall II Conjecture 434d:
$$i(G) \le \mathrm{SW}(G^c) - c(G[N[B]]) + 2$$
for every connected graph $G$ on $n > 3$ vertices (and in fact for any subset $B \subseteq V$).
-/

@[expose] public section

namespace WOWII434d

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- Any independent subset `A ⊆ R` extends to an independent subset `I ⊆ R` containing `A`
that dominates every vertex of `R`. -/
private lemma exists_max_indep_subset (G : SimpleGraph α) {R A : Finset α}
    (hAR : A ⊆ R) (hA : G.IsIndepSet (A : Set α)) :
    ∃ I : Finset α, A ⊆ I ∧ I ⊆ R ∧ G.IsIndepSet (I : Set α) ∧
      ∀ u ∈ R, u ∈ I ∨ ∃ w ∈ I, G.Adj u w := by
  classical
  let cands := R.powerset.filter fun I => A ⊆ I ∧ G.IsIndepSet (I : Set α)
  have hA_mem : A ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAR, Finset.Subset.refl _, hA⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image cands Finset.card ⟨A, hA_mem⟩
  obtain ⟨hIR_pow, hAI, hI_ind⟩ := Finset.mem_filter.mp hI_mem
  have hIR : I ⊆ R := Finset.mem_powerset.mp hIR_pow
  refine ⟨I, hAI, hIR, hI_ind, ?_⟩
  intro u huR
  by_cases huI : u ∈ I
  · exact Or.inl huI
  · by_contra hno
    push Not at hno
    have hI'_ind : G.IsIndepSet ((insert u I : Finset α) : Set α) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact hno.2 y hy
      · exact fun hadj => hno.2 x hx hadj.symm
      · exact hI_ind hx hy hxy
    have hI'_mem : insert u I ∈ cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset huR hIR),
        hAI.trans (Finset.subset_insert u I), hI'_ind⟩
    have hle := hI_max (insert u I) hI'_mem
    rw [Finset.card_insert_of_notMem huI] at hle
    omega

/-- For any nonempty vertex subset `S` and vertex `v ∈ S` maximizing degree inside `S`,
`|S \ N_{G[S]}[v]| ≤ SW(Gᶜ)`. -/
private lemma card_nonneighbors_le_sw_compl (G : SimpleGraph α) [DecidableRel G.Adj]
    {S : Finset α} (hS : S.Nonempty) {v : α} (hv : v ∈ S)
    (hmax : ∀ u ∈ S, (S.filter (G.Adj u)).card ≤ (S.filter (G.Adj v)).card) :
    (S.filter fun u => u ≠ v ∧ ¬G.Adj v u).card ≤ WOWII434d.szekeresWilfNumber Gᶜ := by
  have hcard_eq : ∀ u ∈ S,
      (S.filter (Gᶜ.Adj u)).card = S.card - 1 - (S.filter (G.Adj u)).card := by
    intro u hu
    have hdisj : Disjoint (S.filter (G.Adj u)) (S.filter (Gᶜ.Adj u)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_filter.mp hw2).2.2 (Finset.mem_filter.mp hw1).2
    have hunion : S.filter (G.Adj u) ∪ S.filter (Gᶜ.Adj u) = S.erase u := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]
      constructor
      · rintro (⟨hwS, hadj⟩ | ⟨hwS, hne, _⟩)
        · exact ⟨hadj.ne', hwS⟩
        · exact ⟨Ne.symm hne, hwS⟩
      · rintro ⟨hne, hwS⟩
        by_cases hadj : G.Adj u w
        · exact Or.inl ⟨hwS, hadj⟩
        · exact Or.inr ⟨hwS, Ne.symm hne, hadj⟩
    have hsum : (S.filter (G.Adj u)).card + (S.filter (Gᶜ.Adj u)).card = S.card - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hu]
    omega
  have hR_eq : (S.filter fun u => u ≠ v ∧ ¬G.Adj v u).card = (S.filter (Gᶜ.Adj v)).card := by
    congr 1
    ext u
    simp [SimpleGraph.compl_adj, eq_comm]
  rw [hR_eq]
  have hinf : (S.filter (Gᶜ.Adj v)).card ≤ S.inf' hS fun u => (S.filter (Gᶜ.Adj u)).card := by
    rw [Finset.le_inf'_iff]
    intro u hu
    rw [hcard_eq v hv, hcard_eq u hu]
    have := hmax u hu
    omega
  calc
    (S.filter (Gᶜ.Adj v)).card
        ≤ S.inf' hS fun u => (S.filter (Gᶜ.Adj u)).card := hinf
    _ = if h : S.Nonempty then S.inf' h fun u => (S.filter (Gᶜ.Adj u)).card else 0 := by
        simp [hS]
    _ ≤ WOWII434d.szekeresWilfNumber Gᶜ := by
        unfold WOWII434d.szekeresWilfNumber
        exact Finset.le_sup (f := fun T : Finset α =>
          if h : T.Nonempty then T.inf' h fun u => (T.filter (Gᶜ.Adj u)).card else 0)
          (Finset.mem_powerset.mpr (Finset.subset_univ S))

/-- **Non-Isolated 3-Packing Szekeres–Wilf Complement Theorem.**
For any nonempty finite simple graph `G` and any set `P` of non-isolated vertices whose closed
neighbourhoods are pairwise disjoint and non-adjacent,
`i(G) ≤ SW(Gᶜ) - |P| + 2`. -/
theorem indepDominationNumber_le_sw_sub_packing (G : SimpleGraph α) [DecidableRel G.Adj]
    [Nonempty α] (P : Finset α)
    (hnoniso : ∀ b ∈ P, ∃ a, G.Adj b a)
    (hsep : ∀ b₁ ∈ P, ∀ b₂ ∈ P, b₁ ≠ b₂ →
      ∀ x, (x = b₁ ∨ G.Adj b₁ x) → ∀ y, (y = b₂ ∨ G.Adj b₂ y) → x ≠ y ∧ ¬G.Adj x y) :
    (WOWII434d.indepDominationNumber G : ℤ) ≤ WOWII434d.szekeresWilfNumber Gᶜ - P.card + 2 := by
  classical
  let Good (S : Finset α) : Prop :=
    (∀ b ∈ P, b ∈ S ∧ ∀ a, G.Adj b a → a ∈ S) ∧
    (∀ d, d ∉ S → 2 ≤ (P.filter fun b => ∀ a, G.Adj b a → G.Adj d a).card)
  let cands := Finset.univ.powerset.filter Good
  have huniv_good : Finset.univ ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_, ?_⟩
    · intro b _; exact ⟨Finset.mem_univ b, fun a _ => Finset.mem_univ a⟩
    · intro d hd; exact (hd (Finset.mem_univ d)).elim
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image cands Finset.card ⟨Finset.univ, huniv_good⟩
  have hS_good : Good S := (Finset.mem_filter.mp hS_mem).2
  have hS_nonempty : S.Nonempty := by
    by_cases hP : P.Nonempty
    · obtain ⟨b, hb⟩ := hP
      exact ⟨b, (hS_good.1 b hb).1⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      have hS_eq : S = Finset.univ := by
        by_contra hne
        have : ∃ d, d ∉ S := by
          by_contra hall
          push Not at hall
          exact hne (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨d, hd⟩ := this
        have h2 := hS_good.2 d hd
        simp [hP] at h2
      rw [hS_eq]
      exact Finset.univ_nonempty
  obtain ⟨v, hvS, hv_max⟩ := Finset.exists_max_image S (fun u => (S.filter (G.Adj u)).card) hS_nonempty
  let R : Finset α := S.filter fun u => u ≠ v ∧ ¬G.Adj v u
  have hR_le_sw : R.card ≤ WOWII434d.szekeresWilfNumber Gᶜ :=
    card_nonneighbors_le_sw_compl G hS_nonempty hvS hv_max
  have hJ_exists : ∃ J : Finset α, J ⊆ P ∧ P.card - 1 ≤ J.card ∧
      ∀ b ∈ J, b ∈ R ∧ ∃ a ∈ R, G.Adj b a := by
    by_cases hv_hit : ∃ b₀ ∈ P, v = b₀ ∨ G.Adj b₀ v
    · obtain ⟨b₀, hb₀P, hvb₀⟩ := hv_hit
      refine ⟨P.erase b₀, Finset.erase_subset b₀ P, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hb₀P]
      · intro b hb
        have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
        have hbP : b ∈ P := (Finset.mem_erase.mp hb).2
        have hsep_b := hsep b₀ hb₀P b hbP (Ne.symm hne) v hvb₀
        have hbR : b ∈ R := by
          refine Finset.mem_filter.mpr ⟨(hS_good.1 b hbP).1, ?_, ?_⟩
          · exact Ne.symm (hsep_b b (Or.inl rfl)).1
          · exact (hsep_b b (Or.inl rfl)).2
        obtain ⟨a, hba⟩ := hnoniso b hbP
        have haR : a ∈ R := by
          refine Finset.mem_filter.mpr ⟨(hS_good.1 b hbP).2 a hba, ?_, ?_⟩
          · exact Ne.symm (hsep_b a (Or.inr hba)).1
          · exact (hsep_b a (Or.inr hba)).2
        exact ⟨hbR, a, haR, hba⟩
    · push Not at hv_hit
      have hbad_lt : (P.filter fun b => ∀ a, G.Adj b a → G.Adj v a).card < 2 := by
        by_contra hge
        push Not at hge
        have herase_good : Good (S.erase v) := by
          refine ⟨?_, ?_⟩
          · intro b hbP
            refine ⟨Finset.mem_erase.mpr ⟨(hv_hit b hbP).1.symm, (hS_good.1 b hbP).1⟩, ?_⟩
            intro a hba
            refine Finset.mem_erase.mpr ⟨?_, (hS_good.1 b hbP).2 a hba⟩
            rintro rfl
            exact (hv_hit b hbP).2 hba
          · intro d hd
            by_cases hdv : d = v
            · subst hdv; exact hge
            · have hdS : d ∉ S := fun h => hd (Finset.mem_erase.mpr ⟨hdv, h⟩)
              exact hS_good.2 d hdS
        have herase_mem : S.erase v ∈ cands :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), herase_good⟩
        have hle := hS_min (S.erase v) herase_mem
        rw [Finset.card_erase_of_mem hvS] at hle
        have hpos : 0 < S.card := Finset.card_pos.mpr hS_nonempty
        omega
      let J := P.filter fun b => ¬∀ a, G.Adj b a → G.Adj v a
      refine ⟨J, Finset.filter_subset _ P, ?_, ?_⟩
      · have hpart := Finset.card_filter_add_card_filter_not
          (s := P) (p := fun b => ∀ a, G.Adj b a → G.Adj v a)
        dsimp only [J]
        omega
      · intro b hbJ
        obtain ⟨hbP, hnot⟩ := Finset.mem_filter.mp hbJ
        push Not at hnot
        obtain ⟨a, hba, hnva⟩ := hnot
        have hbR : b ∈ R := Finset.mem_filter.mpr
          ⟨(hS_good.1 b hbP).1, (hv_hit b hbP).1.symm, fun hadj => (hv_hit b hbP).2 hadj.symm⟩
        have hav : a ≠ v := by
          rintro rfl
          exact (hv_hit b hbP).2 hba
        have haR : a ∈ R := Finset.mem_filter.mpr ⟨(hS_good.1 b hbP).2 a hba, hav, hnva⟩
        exact ⟨hbR, a, haR, hba⟩
  obtain ⟨J, hJP, hJ_card, hJ_prop⟩ := hJ_exists
  let f : α → α := fun b =>
    if h : ∃ a ∈ R, G.Adj b a then Classical.choose h else b
  have hf_spec : ∀ b ∈ J, f b ∈ R ∧ G.Adj b (f b) := by
    intro b hbJ
    have hex : ∃ a ∈ R, G.Adj b a := (hJ_prop b hbJ).2
    simpa only [f, dite_eq_left hex] using Classical.choose_spec hex
  let A : Finset α := J.image f
  have hAR : A ⊆ R := by
    intro x hx
    obtain ⟨b, hbJ, rfl⟩ := Finset.mem_image.mp hx
    exact (hf_spec b hbJ).1
  have hA_ind : G.IsIndepSet (A : Set α) := by
    intro x hx y hy hxy
    obtain ⟨b₁, hb₁J, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b₂, hb₂J, rfl⟩ := Finset.mem_image.mp hy
    have hbne : b₁ ≠ b₂ := by rintro rfl; exact hxy rfl
    exact (hsep b₁ (hJP hb₁J) b₂ (hJP hb₂J) hbne
      (f b₁) (Or.inr (hf_spec b₁ hb₁J).2) (f b₂) (Or.inr (hf_spec b₂ hb₂J).2)).2
  obtain ⟨I_R, hAI_R, hI_RR, hI_R_ind, hI_R_dom⟩ := exists_max_indep_subset G hAR hA_ind
  let I : Finset α := insert v I_R
  have hv_not_IR : v ∉ I_R := fun h => (Finset.mem_filter.mp (hI_RR h)).2.1 rfl
  have hI_ind : G.IsIndepSet (I : Set α) := by
    intro x hx y hy hxy
    simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact (Finset.mem_filter.mp (hI_RR hy)).2.2
    · exact fun hadj => (Finset.mem_filter.mp (hI_RR hx)).2.2 hadj.symm
    · exact hI_R_ind hx hy hxy
  have hI_dom : WOWII434d.IsDominating G (I : Set α) := by
    intro u
    by_cases huS : u ∈ S
    · by_cases huv : u = v
      · exact Or.inl (by simp [I, huv])
      · by_cases hadj : G.Adj v u
        · exact Or.inr ⟨v, by simp [I], hadj.symm⟩
        · have huR : u ∈ R := Finset.mem_filter.mpr ⟨huS, huv, hadj⟩
          rcases hI_R_dom u huR with huIR | ⟨w, hwIR, huw⟩
          · exact Or.inl (by simp [I, huIR])
          · exact Or.inr ⟨w, by simp [I, hwIR], huw⟩
    · let Pu := P.filter fun b => ∀ a, G.Adj b a → G.Adj u a
      have hPu_card : 2 ≤ Pu.card := hS_good.2 u huS
      have hPu_sub : Pu ⊆ P := Finset.filter_subset _ P
      have hnot_sub : ¬Pu ⊆ P \ J := by
        intro hsub
        have h1 : Pu.card ≤ (P \ J).card := Finset.card_le_card hsub
        have h2 : (P \ J).card = P.card - J.card := Finset.card_sdiff_of_subset hJP
        omega
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨b, hbPu, hbnot⟩ := hnot_sub
      have hbP : b ∈ P := hPu_sub hbPu
      have hbJ : b ∈ J := by
        by_contra h
        exact hbnot (Finset.mem_sdiff.mpr ⟨hbP, h⟩)
      have hfb_mem : f b ∈ I := Finset.mem_insert_of_mem (hAI_R (Finset.mem_image_of_mem f hbJ))
      have hufb : G.Adj u (f b) := (Finset.mem_filter.mp hbPu).2 (f b) (hf_spec b hbJ).2
      exact Or.inr ⟨f b, hfb_mem, hufb⟩
  have hJ_disj : Disjoint J I_R := by
    rw [Finset.disjoint_left]
    intro b hbJ hbIR
    have hfb_mem : f b ∈ I_R := hAI_R (Finset.mem_image_of_mem f hbJ)
    have hba : G.Adj b (f b) := (hf_spec b hbJ).2
    exact hI_R_ind hbIR hfb_mem hba.ne hba
  have hJ_sub_R : J ⊆ R := fun b hbJ => (hJ_prop b hbJ).1
  have hcard_sum : J.card + I_R.card ≤ R.card := by
    rw [← Finset.card_union_of_disjoint hJ_disj]
    exact Finset.card_le_card (Finset.union_subset hJ_sub_R hI_RR)
  have hi_le : WOWII434d.indepDominationNumber G ≤ I.card :=
    Nat.sInf_le ⟨I, ⟨hI_ind, hI_dom, rfl⟩⟩
  have hI_card : I.card = I_R.card + 1 := Finset.card_insert_of_notMem hv_not_IR
  omega

/-- Full proof of Written on the Wall II, Conjecture 434d. -/
theorem conjecture434d_proof (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let B := WOWII434d.maxEccentricityVertices G
    let NB : Set α := B ∪ {v | ∃ u ∈ B, G.Adj u v}
    (WOWII434d.indepDominationNumber G : ℤ) ≤
      WOWII434d.szekeresWilfNumber Gᶜ - Nat.card (G.induce NB).ConnectedComponent + 2 := by
  classical
  intro B NB
  have : Nonempty α := h.nonempty
  have hnoniso_all : ∀ v : α, ∃ a, G.Adj v a := by
    intro v
    have hgt1 : 1 < Fintype.card α := by omega
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hgt1 v
    obtain ⟨p⟩ := h.preconnected v w
    cases p with
    | nil => exact (hw rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  have hcomp_B : ∀ C : (G.induce NB).ConnectedComponent,
      ∃ b : NB, b.1 ∈ B ∧ (G.induce NB).connectedComponentMk b = C := by
    intro C
    obtain ⟨x, hx⟩ := C.exists_rep
    rcases x.2 with hxB | ⟨b, hbB, hbx⟩
    · exact ⟨x, hxB, hx⟩
    · let b' : NB := ⟨b, Or.inl hbB⟩
      have hadj : (G.induce NB).Adj b' x := hbx
      refine ⟨b', hbB, ?_⟩
      rw [← hx]
      exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj)
  let pick : (G.induce NB).ConnectedComponent → α :=
    fun C => (Classical.choose (hcomp_B C)).1
  have hpick_mem : ∀ C, pick C ∈ B := fun C => (Classical.choose_spec (hcomp_B C)).1
  have hpick_comp : ∀ C,
      (G.induce NB).connectedComponentMk (Classical.choose (hcomp_B C)) = C :=
    fun C => (Classical.choose_spec (hcomp_B C)).2
  have hpick_inj : Function.Injective pick := by
    intro C₁ C₂ heq
    have hsub : Classical.choose (hcomp_B C₁) = Classical.choose (hcomp_B C₂) :=
      Subtype.ext heq
    rw [← hpick_comp C₁, ← hpick_comp C₂, hsub]
  have : Finite (G.induce NB).ConnectedComponent := Finite.of_injective pick hpick_inj
  have : Fintype (G.induce NB).ConnectedComponent := Fintype.ofFinite _
  let P : Finset α := Finset.univ.image pick
  have hP_card : P.card = Nat.card (G.induce NB).ConnectedComponent := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Nat.card_eq_fintype_card]
  have hsep : ∀ b₁ ∈ P, ∀ b₂ ∈ P, b₁ ≠ b₂ →
      ∀ x, (x = b₁ ∨ G.Adj b₁ x) → ∀ y, (y = b₂ ∨ G.Adj b₂ y) → x ≠ y ∧ ¬G.Adj x y := by
    intro b₁ hb₁ b₂ hb₂ hne x hx y hy
    obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp hb₂
    have hCne : C₁ ≠ C₂ := fun hC => hne (congrArg pick hC)
    let u₁ : NB := Classical.choose (hcomp_B C₁)
    let u₂ : NB := Classical.choose (hcomp_B C₂)
    have hxNB : x ∈ NB := by
      rcases hx with rfl | hadj
      · exact Or.inl (hpick_mem C₁)
      · exact Or.inr ⟨pick C₁, hpick_mem C₁, hadj⟩
    have hyNB : y ∈ NB := by
      rcases hy with rfl | hadj
      · exact Or.inl (hpick_mem C₂)
      · exact Or.inr ⟨pick C₂, hpick_mem C₂, hadj⟩
    let x' : NB := ⟨x, hxNB⟩
    let y' : NB := ⟨y, hyNB⟩
    have hrx : (G.induce NB).Reachable u₁ x' := by
      rcases hx with hxeq | hadj
      · have : u₁ = x' := Subtype.ext hxeq.symm
        rw [this]
      · exact SimpleGraph.Adj.reachable hadj
    have hry : (G.induce NB).Reachable u₂ y' := by
      rcases hy with hyeq | hadj
      · have : u₂ = y' := Subtype.ext hyeq.symm
        rw [this]
      · exact SimpleGraph.Adj.reachable hadj
    refine ⟨?_, ?_⟩
    · intro hxy
      have hxy' : x' = y' := Subtype.ext hxy
      have hreach : (G.induce NB).Reachable u₁ u₂ := hrx.trans (hxy' ▸ hry.symm)
      have hcomp_eq : (G.induce NB).connectedComponentMk u₁ =
          (G.induce NB).connectedComponentMk u₂ :=
        SimpleGraph.ConnectedComponent.eq.mpr hreach
      exact hCne ((hpick_comp C₁).symm.trans (hcomp_eq.trans (hpick_comp C₂)))
    · intro hxy
      have hadj' : (G.induce NB).Adj x' y' := hxy
      have hreach : (G.induce NB).Reachable u₁ u₂ :=
        (hrx.trans (SimpleGraph.Adj.reachable hadj')).trans hry.symm
      have hcomp_eq : (G.induce NB).connectedComponentMk u₁ =
          (G.induce NB).connectedComponentMk u₂ :=
        SimpleGraph.ConnectedComponent.eq.mpr hreach
      exact hCne ((hpick_comp C₁).symm.trans (hcomp_eq.trans (hpick_comp C₂)))
  have hmain := indepDominationNumber_le_sw_sub_packing G P (fun b _ => hnoniso_all b) hsep
  simpa only [hP_card] using hmain

end WOWII434d
