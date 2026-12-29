import CriticalFK.P1291Sweep

/-! P1291: the entry of rank i of a block. Its perimeter is macroscopic, so it is one of finitely
many primary callers, or the stopped entry of a primary caller. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1291
open S08 I01 P1153 P1311

section list
/-- With more than r large elements the element of rank r is large. -/
theorem sorted_big {α : Type*} (f : α → ℕ) (L : List α) {δ : ℝ} {r : ℕ}
    (hc : r < L.countP (fun x => decide (δ ≤ (f x : ℝ)))) {y : α}
    (hy : (L.mergeSort (fun x y => decide (f x ≥ f y)))[r]? = some y) : δ ≤ (f y : ℝ) := by
  set S := L.mergeSort (fun x y => decide (f x ≥ f y)) with hS
  have hp : S.Pairwise fun a b => decide (f a ≥ f b) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  rw [← (List.mergeSort_perm L (fun x y => decide (f x ≥ f y))).countP_eq, ← hS] at hc
  by_contra hlt
  obtain ⟨hr, hy'⟩ := List.getElem?_eq_some_iff.1 hy
  have h0 : (S.drop r).countP (fun x => decide (δ ≤ (f x : ℝ))) = 0 := by
    refine List.countP_eq_zero.2 fun x hx h => hlt ((of_decide_eq_true h).trans ?_)
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
    rw [List.getElem?_drop] at hn
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hn
    rcases Nat.eq_zero_or_pos n with rfl | h3
    · have : x = y := by rw [← h2, ← hy']; rfl
      rw [this]
    · have := List.pairwise_iff_getElem.1 hp r (r + n) hr h1 (by omega)
      rw [h2, hy', decide_eq_true_eq] at this
      exact_mod_cast this
  rw [← List.take_append_drop r S, List.countP_append, h0, Nat.add_zero] at hc
  have := (List.countP_le_length (p := fun x => decide (δ ≤ (f x : ℝ))) (l := S.take r))
  rw [List.length_take] at this
  omega

theorem count_ofFn {α : Type*} {n : ℕ} (g : Fin n → α) (q : α → Bool) (s : Finset ℕ)
    (hs : ∀ k ∈ s, ∃ h : k < n, q (g ⟨k, h⟩) = true) : s.card ≤ (List.ofFn g).countP q := by
  have h1 : (List.ofFn g).countP q = (Finset.univ.filter fun i => q (g i) = true).card := by
    rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext i; simp
  rw [h1]
  refine (Finset.card_le_card (t := (Finset.univ.filter fun i => q (g i) = true).image Fin.val)
    fun k hk => ?_).trans Finset.card_image_le
  obtain ⟨h, hq⟩ := hs k hk
  exact Finset.mem_image.2 ⟨⟨k, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩
end list

section common
/-- A common constant for finitely many eventual bounds. -/
theorem common {ι : Type*} [Finite ι] {Q : ι → ℝ → ℕ → Prop}
    (mono : ∀ r δ δ' j, δ' ≤ δ → Q r δ j → Q r δ' j)
    (h : ∀ r, ∃ δ > 0, ∀ᶠ j in atTop, Q r δ j) : ∃ δ > 0, ∀ᶠ j in atTop, ∀ r, Q r δ j := by
  choose δ hδ hQ using h
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨1, one_pos, Eventually.of_forall fun j r => isEmptyElim r⟩
  | inr _ =>
    obtain ⟨r₀, h0⟩ := Finite.exists_min δ
    exact ⟨δ r₀, hδ r₀, (eventually_all.2 hQ).mono fun j hj r => mono r _ _ j (h0 r) (hj r)⟩
end common

/-- The request behind the sweep number s does not depend on the map. -/
theorem sweep_request (h s : ℕ) :
    (∀ (x : PalmSample) P m, pieceWithSweep (finiteMosaicPieces x P h m) s = none) ∨
    ∃ i n t u, (mosaicRequests h)[i]? = some (.sweep n t u) ∧ ∀ (x : PalmSample) P m,
      pieceWithSweep (finiteMosaicPieces x P h m) s =
        some (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)) := by
  have key : ∀ (x : PalmSample) P m, pieceWithSweep (finiteMosaicPieces x P h m) s =
      (((mosaicRequests h).zipIdx.filter fun z => z.1.isSweep)[s]?).map
        fun z => readMosaicPiece x P (mosaicRequests h) m z.2 z.1 := by
    intro x P m
    unfold pieceWithSweep finiteMosaicPieces
    rw [List.filter_map, List.getElem?_map]
    congr 2
    refine List.filter_congr fun z _ => ?_
    simp only [Function.comp, P873.read_request]
  cases hz : ((mosaicRequests h).zipIdx.filter fun z => z.1.isSweep)[s]? with
  | none => exact .inl fun x P m => by rw [key, hz]; rfl
  | some z =>
    right
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_of_getElem? hz)
    obtain ⟨q, i⟩ := z
    have h3 : (mosaicRequests h)[i]? = some q := List.mem_zipIdx_iff_getElem?.1 h1
    cases q <;> try cases h2
    exact ⟨i, _, _, _, h3, fun x P m => by rw [key, hz]; rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- The limit paths stay positive before their ends. -/
def Upright (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ a v, (p.limit ω).tree a = .inr v → ∀ t : ℝ≥0, (t : ℝ≥0∞) < life v →
    ∃ δ > 0, Held (path v) t δ

theorem StepFirm.mono {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}
    {P : ℝ} (hP : 0 ≤ P) {ε : ℝ≥0} {δ δ' : ℝ} (hδ : δ' ≤ δ) (h : StepFirm x c P ε δ) :
    StepFirm x c P ε δ' := fun n hn a => (mul_le_mul_of_nonneg_right hδ hP).trans (h n hn a)

/-- The primary caller at one address. -/
def FirmAt (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (ε : ℝ≥0) (δ : ℝ) (j : ℕ) : Prop :=
  0 ≤ p.scale j → ∀ c, finiteCaller (p.finite j ω) a = some c →
    StepFirm (p.finite j ω).2.1 c (p.scale j) ε δ

theorem address_firm (g : P1311.Good p ω) (hu : Upright p ω) (a : S12.Address) {ε : ℝ≥0}
    (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ j in atTop, FirmAt p ω a ε δ j := by
  rcases ht : (p.limit ω).tree a with ⟨⟩ | v
  · refine ⟨1, one_pos, ((P872.present_ae (g.node a)).1 ht).mono fun j hj _ c hc => ?_⟩
    rw [hj] at hc; cases hc
  · obtain ⟨δ, hδ, h⟩ := node_firm g.scale ht (g.node a) (g.life a v ht) (hu a v ht) hε
    exact ⟨δ, hδ, h.mono fun j hj _ => hj⟩

/-- **Children of macroscopic perimeter** are among finitely many primary callers. -/
theorem children_firm (g : P1311.Good p ω) (hu : Upright p ω) {a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) {ε : ℝ≥0} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ j in atTop, ∀ c e, finiteCaller (p.finite j ω) a = some c →
      e ∈ requestTrace (p.finite j ω) a → η * p.scale j ≤ e.child.filling.1 →
      StepFirm (p.finite j ω).2.1 (detachedCaller (p.finite j ω).2.1 c e) (p.scale j) ε δ := by
  set N := (finite_big (path v) ((life v).toReal + 2).toNNReal
    (show 0 < η / 4 by positivity)).toFinset with hN
  obtain ⟨δ, hδ, h⟩ := common (ι := Fin (N.card + 1))
    (Q := fun i δ j => FirmAt p ω (P873.child a i) ε δ j)
    (fun r δ δ' j h1 h2 hP c hc => (h2 hP c hc).mono hP h1)
    (fun r => address_firm g hu (P873.child a r) hε)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, good_matched g hv (show 0 < η / 4 by positivity),
    g.scale.eventually_gt_atTop 0, g.ring a (η / 2) (by positivity)] with j h1 ⟨R, M⟩ hP hr c e hc he hbig
  obtain ⟨i₀, hi⟩ := List.getElem?_of_mem he
  have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by
    simp [requestTrace, hc]
  have h2 := (child_size (ht ▸ he) (by positivity) (hr e he)).1
  obtain ⟨i, h3, h4⟩ := child_rank M hP hc (δ := η / 2) (m := η / 2) (by positivity) (by positivity)
    hr (N := N) (fun τ h5 h6 => by
      rw [hN, Set.Finite.mem_toFinset]; exact ⟨h5, by linarith⟩) hi
    (by rw [add_halves]; exact hbig.trans h2)
  exact h1 ⟨i, by omega⟩ hP.le _ h4

end CriticalFK.P1291
