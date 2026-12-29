import CriticalFK.P457Tree

/-! # P457, part 2. The numbering of the beads does not matter -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P457
open S42

variable {N N' : Nest}

abbrev Node (N : Nest) := {σ // (N σ).isSome}

/-- The clauses of `SameNest` for a given bijection. -/
structure Iso (N N' : Nest) (e : Node N ≃ Node N') : Prop where
  len : ∀ σ, (e σ).1.length = σ.1.length
  par : ∀ σ τ : Node N, ∀ k, σ.1 = k :: τ.1 → ∃ k', (e σ).1 = k' :: (e τ).1
  val : ∀ σ, ((N σ.1).get σ.2).2 = ((N' (e σ).1).get (e σ).2).2
  ord : ∀ σ σ' : Node N, ∀ k k' τ, σ.1 = k :: τ → σ'.1 = k' :: τ →
    (((N σ.1).get σ.2).1 < ((N σ'.1).get σ'.2).1 ↔
      ((N' (e σ).1).get (e σ).2).1 < ((N' (e σ').1).get (e σ').2).1)

lemma sameNest_iff : SameNest N N' ↔ ∃ e, Iso N N' e :=
  ⟨fun ⟨e, a, b, c, d⟩ => ⟨e, a, b, c, d⟩, fun ⟨e, h⟩ => ⟨e, h.len, h.par, h.val, h.ord⟩⟩

lemma node_parent (hF : Fills N) (σ : Node N) (h : σ.1.length ≠ 0) : ∃ (k : ℕ) (τ : Node N), σ.1 = k :: τ.1 := by
  obtain ⟨σ, hσ⟩ := σ
  cases σ with
  | nil => simp at h
  | cons k τ =>
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hσ
    obtain ⟨p, hp⟩ := parent hF hq
    exact ⟨k, ⟨τ, by simp [hp]⟩, rfl⟩

/-- A child of an image is the image of a child. -/
lemma Iso.child {e : Node N ≃ Node N'} (H : Iso N N' e) (hF : Fills N) (ρ' : Node N') {k' : ℕ} {τ' : List ℕ} (h : ρ'.1 = k' :: τ') :
    ∃ (k : ℕ) (τ : Node N), (e.symm ρ').1 = k :: τ.1 ∧ (e τ).1 = τ' := by
  have h1 := H.len (e.symm ρ')
  rw [e.apply_symm_apply, h] at h1
  obtain ⟨k, τ, hk⟩ := node_parent hF (e.symm ρ') (by rw [← h1]; simp)
  obtain ⟨j, hj⟩ := H.par _ τ k hk
  rw [e.apply_symm_apply, h] at hj
  exact ⟨k, τ, hk, ((List.cons.inj hj).2).symm⟩

lemma Iso.symm {e : Node N ≃ Node N'} (H : Iso N N' e) (hF : Fills N) : Iso N' N e.symm where
  len σ := by simpa using (H.len (e.symm σ)).symm
  par σ τ k h := by
    obtain ⟨j, t, h1, h2⟩ := H.child hF σ h
    have : e t = τ := Subtype.ext h2
    exact ⟨j, by rw [h1, ← this, e.symm_apply_apply]⟩
  val σ := by
    have := H.val (e.symm σ)
    rw [this]; simp only [e.apply_symm_apply]
  ord σ σ' k k' τ h h' := by
    obtain ⟨j, t, h1, h2⟩ := H.child hF σ h
    obtain ⟨j', t', h1', h2'⟩ := H.child hF σ' h'
    have ht : t = t' := e.injective (Subtype.ext (h2.trans h2'.symm))
    subst ht
    have := H.ord _ _ j j' t.1 h1 h1'
    simp only [e.apply_symm_apply] at this
    exact this.symm

/-! ## Children -/

abbrev Kid (N : Nest) (σ : List ℕ) := {k : ℕ // (N (k :: σ)).isSome}

lemma Iso.kids {e : Node N ≃ Node N'} (H : Iso N N' e) (hF : Fills N) (σ : Node N) :
    ∃ c : Kid N σ.1 ≃ Kid N' (e σ).1, ∀ k : Kid N σ.1, (e ⟨k.1 :: σ.1, k.2⟩).1 = (c k).1 :: (e σ).1 := by
  choose f hf using fun k : Kid N σ.1 => H.par ⟨k.1 :: σ.1, k.2⟩ σ k.1 rfl
  let g : Kid N σ.1 → Kid N' (e σ).1 := fun k => ⟨f k, by rw [← hf k]; exact (e _).2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro j k h
      have h1 : f j = f k := congrArg Subtype.val h
      have h2 : e ⟨j.1 :: σ.1, j.2⟩ = e ⟨k.1 :: σ.1, k.2⟩ := Subtype.ext (by rw [hf j, hf k, h1])
      have h3 := congrArg Subtype.val (e.injective h2)
      exact Subtype.ext (List.cons.inj h3).1
    · rintro ⟨k', hk'⟩
      obtain ⟨k, τ, h1, h2⟩ := H.child hF ⟨k' :: (e σ).1, hk'⟩ rfl
      have ht : τ = σ := e.injective (Subtype.ext h2)
      subst ht
      have hk : (N (k :: τ.1)).isSome := by rw [← h1]; exact (e.symm _).2
      refine ⟨⟨k, hk⟩, Subtype.ext ?_⟩
      have h3 : (⟨k :: τ.1, hk⟩ : Node N) = e.symm ⟨k' :: (e τ).1, hk'⟩ := Subtype.ext h1.symm
      have h4 := hf ⟨k, hk⟩
      rw [h3, e.apply_symm_apply] at h4
      exact ((List.cons.inj h4).1).symm
  exact ⟨Equiv.ofBijective g hg, fun k => hf k⟩

lemma tsum_kids {σ : List ℕ} {g : ℕ → ℝ≥0∞} (h : ∀ k, N (k :: σ) = none → g k = 0) : ∑' k, g k = ∑' k : Kid N σ, g k.1 := by
  refine (tsum_subtype_eq_of_support_subset (s := {k | (N (k :: σ)).isSome}) fun k hk => ?_).symm
  by_contra hn
  exact hk (h k (by simpa using hn))

lemma lab_get {σ : List ℕ} {k : ℕ} (h : (N (k :: σ)).isSome) : lab (N.row σ) k = ((N (k :: σ)).get h).1 := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  simp [lab, Nest.row, hq]

lemma wO_get {σ : List ℕ} {k : ℕ} (h : (N (k :: σ)).isSome) : wO (N.row σ) k = ENNReal.ofReal ((N (k :: σ)).get h).2.1 := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  simp [wO, Nest.row, hq]

lemma wT_get {σ : List ℕ} {k : ℕ} (h : (N (k :: σ)).isSome) : wT (N.row σ) k = ENNReal.ofReal ((N (k :: σ)).get h).2.2 := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  simp [wT, Nest.row, hq]

lemma get_congr {σ τ : List ℕ} (h : σ = τ) (h1 : (N σ).isSome) (h2 : (N τ).isSome) : (N σ).get h1 = (N τ).get h2 := by
  subst h; rfl

section Kids
variable {e : Node N ≃ Node N'} (H : Iso N N' e) {σ : Node N} {c : Kid N σ.1 ≃ Kid N' (e σ).1}
  (hc : ∀ k : Kid N σ.1, (e ⟨k.1 :: σ.1, k.2⟩).1 = (c k).1 :: (e σ).1)
include H hc

lemma kid_val (k : Kid N σ.1) : ((N (k.1 :: σ.1)).get k.2).2 = ((N' ((c k).1 :: (e σ).1)).get (c k).2).2 := by
  rw [H.val ⟨k.1 :: σ.1, k.2⟩, get_congr (hc k) _ (c k).2]

lemma kid_lab (j k : Kid N σ.1) : lab (N.row σ.1) j.1 < lab (N.row σ.1) k.1 ↔
    lab (N'.row (e σ).1) (c j).1 < lab (N'.row (e σ).1) (c k).1 := by
  rw [lab_get j.2, lab_get k.2, lab_get (c j).2, lab_get (c k).2,
    H.ord ⟨j.1 :: σ.1, j.2⟩ ⟨k.1 :: σ.1, k.2⟩ j.1 k.1 σ.1 rfl rfl, get_congr (hc j) _ (c j).2, get_congr (hc k) _ (c k).2]

lemma kid_wO (k : Kid N σ.1) : wO (N.row σ.1) k.1 = wO (N'.row (e σ).1) (c k).1 := by
  rw [wO_get k.2, wO_get (c k).2, kid_val H hc k]

lemma kid_wT (k : Kid N σ.1) : wT (N.row σ.1) k.1 = wT (N'.row (e σ).1) (c k).1 := by
  rw [wT_get k.2, wT_get (c k).2, kid_val H hc k]

lemma kid_sum {f f' : ℕ → ℝ≥0∞} (h0 : ∀ k, N (k :: σ.1) = none → f k = 0) (h0' : ∀ k, N' (k :: (e σ).1) = none → f' k = 0)
    (h : ∀ k : Kid N σ.1, f k.1 = f' (c k).1) : ∑' k, f k = ∑' k, f' k := by
  rw [tsum_kids h0, tsum_kids h0', ← c.tsum_eq]
  exact tsum_congr h

lemma kid_bef {f f' : ℕ → ℝ≥0∞} (h0 : ∀ k, N (k :: σ.1) = none → f k = 0) (h0' : ∀ k, N' (k :: (e σ).1) = none → f' k = 0)
    (h : ∀ k : Kid N σ.1, f k.1 = f' (c k).1) (k : Kid N σ.1) :
    bef f (lab (N.row σ.1)) k.1 = bef f' (lab (N'.row (e σ).1)) (c k).1 := by
  refine kid_sum H hc (fun j hj => by simp [h0 j hj]) (fun j hj => by simp [h0' j hj]) fun j => ?_
  simp only [kid_lab H hc j k, h j]

end Kids

lemma wO_none {σ : List ℕ} (k : ℕ) (h : N (k :: σ) = none) : wO (N.row σ) k = 0 := by simp [wO, Nest.row, h]
lemma wT_none {σ : List ℕ} (k : ℕ) (h : N (k :: σ) = none) : wT (N.row σ) k = 0 := by simp [wT, Nest.row, h]

section Main
variable {e : Node N ≃ Node N'} (H : Iso N N' e) (hF : Fills N)
include H hF

lemma outer_eq (σ : Node N) : outer (N'.row (e σ).1) = outer (N.row σ.1) := by
  obtain ⟨c, hc⟩ := H.kids hF σ
  exact (kid_sum H hc wO_none wO_none (kid_wO H hc)).symm

lemma trunk_eq (σ : Node N) : trunk (N'.row (e σ).1) = trunk (N.row σ.1) := by
  obtain ⟨c, hc⟩ := H.kids hF σ
  exact (kid_sum H hc wT_none wT_none (kid_wT H hc)).symm

lemma start_base_eq : ∀ (n : ℕ) (σ : Node N), σ.1.length = n →
    N'.start (e σ).1 = N.start σ.1 ∧ N'.base (e σ).1 = N.base σ.1 := by
  intro n
  induction n with
  | zero =>
    intro σ hσ
    have h1 : σ.1 = [] := List.length_eq_zero_iff.1 hσ
    have h2 : (e σ).1 = [] := List.length_eq_zero_iff.1 ((H.len σ).trans hσ)
    rw [h1, h2]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro ρ hρ
    obtain ⟨k, σ, hk⟩ := node_parent hF ρ (by omega)
    have hk2 : (N (k :: σ.1)).isSome := by rw [← hk]; exact ρ.2
    have hρe : ρ = ⟨k :: σ.1, hk2⟩ := Subtype.ext hk
    subst hρe
    obtain ⟨i1, i2⟩ := ih σ (by simpa using hρ)
    obtain ⟨c, hc⟩ := H.kids hF σ
    have h1 := kid_bef H hc wT_none wT_none (kid_wT H hc) ⟨k, hk2⟩
    have h2 := kid_bef H hc wO_none wO_none (kid_wO H hc) ⟨k, hk2⟩
    have h3 := kid_val H hc ⟨k, hk2⟩
    have g : ∀ (M : Nest) (τ : List ℕ) (h : (M τ).isSome), ((M τ).map fun p => p.2.1).getD 0 = ((M τ).get h).2.1 := by
      intro M τ h
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
      simp [hq]
    rw [hc ⟨k, hk2⟩]
    constructor
    · change N'.start (e σ).1 + trunkBefore _ _ = N.start σ.1 + trunkBefore _ _
      rw [i1, trunkBefore_eq, trunkBefore_eq, h1]
    · rw [Nest.base, Nest.base, i2, H.len σ, outerBefore_eq, outerBefore_eq, outer_eq H hF σ, ← h2, g N' _ (c ⟨k, hk2⟩).2, g N _ hk2, ← h3]

lemma fills_of : Fills N' := by
  have key : ∀ σ' p', N' σ' = some p' → ∃ σ : Node N, (e σ).1 = σ' ∧ ((N σ.1).get σ.2).2 = p'.2 := by
    intro σ' p' h
    refine ⟨e.symm ⟨σ', by simp [h]⟩, by simp, ?_⟩
    rw [H.val]
    simp [h]
  constructor
  · intro σ' k' h
    by_contra hn
    obtain ⟨k, τ, -, h2⟩ := H.child hF ⟨k' :: σ', Option.isSome_iff_ne_none.2 hn⟩ rfl
    have := (e τ).2
    rw [h2, h] at this
    simp at this
  · intro σ' p' h
    obtain ⟨σ, -, h2⟩ := key σ' p' h
    rw [← h2]
    exact hF.pos σ.1 _ (Option.some_get σ.2).symm
  · intro σ' p' h
    obtain ⟨σ, rfl, h2⟩ := key σ' p' h
    rw [← h2, trunk_eq H hF]
    exact hF.trunk σ.1 _ (Option.some_get σ.2).symm
  · intro σ' p' h
    obtain ⟨σ, rfl, h2⟩ := key σ' p' h
    rw [outer_eq H hF]
    exact hF.outer σ.1 _ (Option.some_get σ.2).symm
  · intro σ' j' k' hj hk hl
    obtain ⟨p', hp'⟩ : ∃ p', N' σ' = some p' := by
      obtain ⟨k, τ, -, h2⟩ := H.child hF ⟨j' :: σ', hj⟩ rfl
      rw [← h2]; exact Option.isSome_iff_exists.1 (e τ).2
    obtain ⟨σ, rfl, -⟩ := key σ' p' hp'
    obtain ⟨c, hc⟩ := H.kids hF σ
    obtain ⟨j, hj'⟩ := c.surjective ⟨j', hj⟩
    obtain ⟨k, hk'⟩ := c.surjective ⟨k', hk⟩
    have h1 := kid_lab H hc j k
    have h2 := kid_lab H hc k j
    rw [hj', hk'] at h1 h2
    have h3 : lab (N.row σ.1) j.1 = lab (N.row σ.1) k.1 :=
      le_antisymm (not_lt.1 fun h => (h2.1 h).ne hl.symm) (not_lt.1 fun h => (h1.1 h).ne hl)
    have h4 : j = k := Subtype.ext (hF.labels σ.1 j.1 k.1 j.2 k.2 h3)
    rw [h4, hk'] at hj'
    exact (congrArg Subtype.val hj').symm

lemma traces_of {x : ℝ → ℝ} (hT : Traces N x) : Traces N' x := by
  intro k' σ' u' l t h
  obtain ⟨k, σ, h1, h2⟩ := H.child hF ⟨k' :: σ', by simp [h]⟩ rfl
  have hk2 : (N (k :: σ.1)).isSome := by rw [← h1]; exact (e.symm _).2
  have h3 : e ⟨k :: σ.1, hk2⟩ = ⟨k' :: σ', by simp [h]⟩ := by
    rw [← e.apply_symm_apply ⟨k' :: σ', by simp [h]⟩]
    exact congrArg e (Subtype.ext h1.symm)
  have h3' := congrArg Subtype.val h3
  dsimp only at h3'
  have h4 := H.val ⟨k :: σ.1, hk2⟩
  rw [get_congr h3' _ (by simp [h])] at h4
  simp only [h, Option.get_some] at h4
  obtain ⟨i1, i2⟩ := start_base_eq H hF _ ⟨k :: σ.1, hk2⟩ rfl
  have i3 := outer_eq H hF ⟨k :: σ.1, hk2⟩
  rw [h3'] at i1 i2 i3
  have i4 : σ'.length = σ.1.length := by rw [← h2]; exact H.len σ
  have h5 := hT k σ.1 _ l t (show N (k :: σ.1) = some (((N (k :: σ.1)).get hk2).1, (l, t)) by
    rw [← h4]; exact (Option.some_get hk2).symm)
  rw [i1, i2, i3, i4]
  exact h5

lemma shrinks_of_iso (hS : Shrinks N) : Shrinks N' := by
  intro ε hε
  obtain ⟨n, hn⟩ := hS ε hε
  refine ⟨n, fun σ' hσ' p' h => ?_⟩
  have h1 := H.val (e.symm ⟨σ', by simp [h]⟩)
  simp only [e.apply_symm_apply, h, Option.get_some] at h1
  rw [← h1]
  refine hn (e.symm ⟨σ', by simp [h]⟩).1 ?_ _ (Option.some_get (e.symm ⟨σ', by simp [h]⟩).2).symm
  rw [← H.len, e.apply_symm_apply]; exact hσ'

end Main

/-- **`S42.Q12_read`**, without hypotheses. -/
theorem Q12_read_of : S42.Q12_read := by
  refine ⟨fun N a T x y h0 hF hS hx hy hTx hTy => read_one a T x y h0 hF hS hx hy hTx hTy, fun N N' x hF hs => ?_⟩
  obtain ⟨e, H⟩ := sameNest_iff.1 hs
  have hF' := fills_of H hF
  have H' := H.symm hF
  exact ⟨hF', ⟨traces_of H hF, traces_of H' hF'⟩, ⟨shrinks_of_iso H hF, shrinks_of_iso H' hF'⟩⟩

end CriticalFK.P457
