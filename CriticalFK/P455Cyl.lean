import CriticalFK.P455Basic

/-! # P455, part 8. Cylinder events of a path which vanishes from its lifetime on, and the prefixes -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P455

/-- The values at the times `I` lie in given sets. -/
def Cyl (I : Finset ℝ≥0) (S : ℝ≥0 → Set ℝ) : Set SP := {x | ∀ r ∈ I, x.val r ∈ S r}

/-- The same for a path which is 0 after `t`, read from the prefix up to `t`. -/
def Pre (I : Finset ℝ≥0) (S : ℝ≥0 → Set ℝ) (t : ℝ≥0) : Set SP :=
  {x | ∀ r ∈ I, (r ≤ t → x.val r ∈ S r) ∧ (t < r → (0 : ℝ) ∈ S r)}

/-- `t` is the last time of `I` before `T`. -/
def Last (I : Finset ℝ≥0) (t : ℝ≥0) : Set ℝ := {T | (t : ℝ) < T ∧ ∀ r ∈ I, (r : ℝ) < T → r ≤ t}

lemma measurableSet_Cyl (I : Finset ℝ≥0) {S : ℝ≥0 → Set ℝ} (hS : ∀ r, MeasurableSet (S r)) :
    MeasurableSet (Cyl I S) := by
  have : Cyl I S = ⋂ r ∈ I, {x : SP | x.val r ∈ S r} := by ext x; simp [Cyl]
  rw [this]
  exact Finset.measurableSet_biInter _ fun r _ => measurable_ev r (hS r)

lemma measurableSet_Pre (I : Finset ℝ≥0) {S : ℝ≥0 → Set ℝ} (hS : ∀ r, MeasurableSet (S r)) (t : ℝ≥0) :
    MeasurableSet (Pre I S t) := by
  have : Pre I S t = ⋂ r ∈ I, (({x : SP | r ≤ t}ᶜ ∪ {x : SP | x.val r ∈ S r}) ∩ {_x : SP | t < r → (0 : ℝ) ∈ S r}) := by
    ext x; simp [Pre, imp_iff_not_or]
  rw [this]
  exact Finset.measurableSet_biInter _ fun r _ =>
    ((MeasurableSet.const _).compl.union (measurable_ev r (hS r))).inter (.const _)

lemma measurableSet_Last (I : Finset ℝ≥0) (t : ℝ≥0) : MeasurableSet (Last I t) := by
  have : Last I t = Ioi (t : ℝ) ∩ ⋂ r ∈ I, ((Ioi (r : ℝ))ᶜ ∪ {_T : ℝ | r ≤ t}) := by
    ext T; simp [Last, imp_iff_not_or]
  rw [this]
  exact measurableSet_Ioi.inter (Finset.measurableSet_biInter _ fun r _ => measurableSet_Ioi.compl.union (.const _))

lemma cyl_iff {I : Finset ℝ≥0} {S : ℝ≥0 → Set ℝ} {t : ℝ≥0} {T : ℝ} (ht : T ∈ Last I t) {x : SP}
    (hx : ∀ r : ℝ≥0, T ≤ (r : ℝ) → x.val r = 0) : x ∈ Cyl I S ↔ stop t x ∈ Pre I S t := by
  refine forall₂_congr fun r hr => ?_
  rcases le_or_gt r t with h | h
  · simp [h, not_lt.2 h]
  · have : x.val r = 0 := hx r (not_lt.1 fun hc => not_le.2 h (ht.2 r hr hc))
    simp [h, not_le.2 h, this]

/-- **Two cylinder events as a sum over the last time before `T`.** -/
theorem cyl_sum {I : Finset ℝ≥0} (h0 : (0 : ℝ≥0) ∈ I) (S1 S2 : ℝ≥0 → Set ℝ) {T : ℝ} (hT : 0 < T) {x y : SP}
    (hx : ∀ r : ℝ≥0, T ≤ (r : ℝ) → x.val r = 0) (hy : ∀ r : ℝ≥0, T ≤ (r : ℝ) → y.val r = 0) :
    (Cyl I S1).indicator (1 : SP → ℝ≥0∞) x * (Cyl I S2).indicator 1 y =
      ∑ t ∈ I, (Last I t).indicator (1 : ℝ → ℝ≥0∞) T *
        ((Pre I S1 t).indicator 1 (stop t x) * (Pre I S2 t).indicator 1 (stop t y)) := by
  have hne : (I.filter fun r : ℝ≥0 => (r : ℝ) < T).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, by simpa using hT⟩⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image _ id hne
  rw [Finset.mem_filter] at ht
  have hl : T ∈ Last I t := ⟨ht.2, fun r hr hrT => hmax r (Finset.mem_filter.2 ⟨hr, hrT⟩)⟩
  rw [Finset.sum_eq_single t]
  · rw [indicator_of_mem hl]
    simp only [indicator, cyl_iff hl hx, cyl_iff hl hy, Pi.one_apply, one_mul]
  · intro s hs hst
    have : T ∉ Last I s := fun h => hst (le_antisymm (hl.2 s hs h.1) (h.2 t ht.1 ht.2))
    rw [indicator_of_notMem this, zero_mul]
  · exact fun h => absurd ht.1 h

/-- Finite measures on the path space which agree on cylinders are equal. -/
theorem sp_ext_cyl {A B : Measure SP} [IsFiniteMeasure A]
    (h : ∀ (I : Finset ℝ≥0) (S : ℝ≥0 → Set ℝ), (0 : ℝ≥0) ∈ I → (∀ r, MeasurableSet (S r)) → A (Cyl I S) = B (Cyl I S)) :
    A = B := by
  apply P143.measure_ext_val
  refine ext_of_generate_finite _ (generateFrom_squareCylinders (α := fun _ : ℝ≥0 => ℝ)).symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_ ?_
  · rintro _ ⟨s, S, hS, rfl⟩
    have hS : ∀ r, MeasurableSet (S r) := fun r => hS r (mem_univ r)
    have hm : MeasurableSet ((s : Set ℝ≥0).pi S) := .pi s.countable_toSet fun r _ => hS r
    rw [Measure.map_apply measurable_subtype_coe hm, Measure.map_apply measurable_subtype_coe hm]
    have e : (fun w : SP => w.val) ⁻¹' ((s : Set ℝ≥0).pi S) =
        Cyl (insert 0 s) fun r => if r ∈ s then S r else univ := by
      ext x
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Cyl, mem_ofPred_eq]
      constructor
      · intro hx r _
        split_ifs with hr
        · exact hx r hr
        · exact mem_univ _
      · intro hx r hr
        have := hx r (Finset.mem_insert_of_mem hr)
        rwa [if_pos hr] at this
    rw [e]
    refine h _ _ (Finset.mem_insert_self _ _) fun r => ?_
    split_ifs
    · exact hS r
    · exact .univ
  · rw [Measure.map_apply measurable_subtype_coe .univ, Measure.map_apply measurable_subtype_coe .univ]
    have := h {0} (fun _ => univ) (by simp) fun _ => .univ
    simpa [Cyl] using this

/-- A test of a path is a test of its values. -/
lemma exists_ext {F : SP → ℝ≥0∞} (hF : Measurable F) :
    ∃ F' : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable F' ∧ F = fun x => F' x.val := by
  have h : Measurable[MeasurableSpace.comap (fun w : SP => w.val) MeasurableSpace.pi] F := hF
  obtain ⟨F', h1, h2⟩ := h.exists_eq_measurable_comp
  exact ⟨F', h1, h2⟩

lemma cyl_extend {I I' : Finset ℝ≥0} (h : I ⊆ I') (S : ℝ≥0 → Set ℝ) :
    Cyl I S = Cyl I' fun r => if r ∈ I then S r else univ := by
  ext x
  constructor
  · intro hx r _
    dsimp only
    split_ifs with hr
    · exact hx r hr
    · exact mem_univ _
  · intro hx r hr
    have := hx r (h hr)
    dsimp only at this
    rwa [if_pos hr] at this

/-- Finite measures on `Z × path × path` which agree on boxes over cylinders with common times are equal. -/
theorem triple_ext {Z : Type*} [MeasurableSpace Z] {A B : Measure (Z × SP × SP)} [IsFiniteMeasure A] [IsFiniteMeasure B]
    (h : ∀ (C : Set Z) (I : Finset ℝ≥0) (S1 S2 : ℝ≥0 → Set ℝ), MeasurableSet C → (0 : ℝ≥0) ∈ I →
      (∀ r, MeasurableSet (S1 r)) → (∀ r, MeasurableSet (S2 r)) →
      A (C ×ˢ Cyl I S1 ×ˢ Cyl I S2) = B (C ×ˢ Cyl I S1 ×ˢ Cyl I S2)) : A = B := by
  have h1 : ∀ (C : Set Z) (I1 I2 : Finset ℝ≥0) (S1 S2 : ℝ≥0 → Set ℝ), MeasurableSet C → (0 : ℝ≥0) ∈ I1 →
      (∀ r, MeasurableSet (S1 r)) → (∀ r, MeasurableSet (S2 r)) →
      A (C ×ˢ Cyl I1 S1 ×ˢ Cyl I2 S2) = B (C ×ˢ Cyl I1 S1 ×ˢ Cyl I2 S2) := by
    intro C I1 I2 S1 S2 hC h0 hS1 hS2
    rw [cyl_extend (Finset.subset_union_left (s₂ := I2)) S1, cyl_extend (Finset.subset_union_right (s₁ := I1)) S2]
    refine h _ _ _ _ hC (Finset.mem_union_left _ h0) (fun r => ?_) fun r => ?_
    · split_ifs; exacts [hS1 r, .univ]
    · split_ifs; exacts [hS2 r, .univ]
  have hp1 : Measurable fun q : Z × SP × SP => q.2.1 := measurable_snd.fst
  have hp2 : Measurable fun q : Z × SP × SP => q.2.2 := measurable_snd.snd
  have h2 : ∀ (C : Set Z) (I2 : Finset ℝ≥0) (S2 : ℝ≥0 → Set ℝ), MeasurableSet C → (∀ r, MeasurableSet (S2 r)) →
      ∀ E1 : Set SP, MeasurableSet E1 → A (C ×ˢ E1 ×ˢ Cyl I2 S2) = B (C ×ˢ E1 ×ˢ Cyl I2 S2) := by
    intro C I2 S2 hC hS2 E1 hE1
    have hD : MeasurableSet (C ×ˢ (univ : Set SP) ×ˢ Cyl I2 S2) := hC.prod (.prod .univ (measurableSet_Cyl I2 hS2))
    have e : ∀ E : Set SP, C ×ˢ E ×ˢ Cyl I2 S2 =
        (fun q : Z × SP × SP => q.2.1) ⁻¹' E ∩ (C ×ˢ (univ : Set SP) ×ˢ Cyl I2 S2) := by
      intro E; ext q; simp; tauto
    have := sp_ext_cyl (A := (A.restrict (C ×ˢ (univ : Set SP) ×ˢ Cyl I2 S2)).map fun q => q.2.1)
      (B := (B.restrict (C ×ˢ (univ : Set SP) ×ˢ Cyl I2 S2)).map fun q => q.2.1) (fun I S h0 hS => by
        rw [Measure.map_apply hp1 (measurableSet_Cyl I hS), Measure.map_apply hp1 (measurableSet_Cyl I hS),
          Measure.restrict_apply (hp1 (measurableSet_Cyl I hS)), Measure.restrict_apply (hp1 (measurableSet_Cyl I hS)),
          ← e]
        exact h1 C I I2 S S2 hC h0 hS hS2)
    have := congrArg (fun ν : Measure SP => ν E1) this
    rwa [Measure.map_apply hp1 hE1, Measure.map_apply hp1 hE1, Measure.restrict_apply (hp1 hE1),
      Measure.restrict_apply (hp1 hE1), ← e] at this
  refine Measure.ext_prod₃ fun {C E1 E2} hC hE1 hE2 => ?_
  have hD : MeasurableSet (C ×ˢ E1 ×ˢ (univ : Set SP)) := hC.prod (hE1.prod .univ)
  have e : ∀ E : Set SP, C ×ˢ E1 ×ˢ E = (fun q : Z × SP × SP => q.2.2) ⁻¹' E ∩ (C ×ˢ E1 ×ˢ (univ : Set SP)) := by
    intro E; ext q; simp; tauto
  have := sp_ext_cyl (A := (A.restrict (C ×ˢ E1 ×ˢ (univ : Set SP))).map fun q => q.2.2)
    (B := (B.restrict (C ×ˢ E1 ×ˢ (univ : Set SP))).map fun q => q.2.2) (fun I S _ hS => by
      rw [Measure.map_apply hp2 (measurableSet_Cyl I hS), Measure.map_apply hp2 (measurableSet_Cyl I hS),
        Measure.restrict_apply (hp2 (measurableSet_Cyl I hS)), Measure.restrict_apply (hp2 (measurableSet_Cyl I hS)),
        ← e]
      exact h2 C I S hC hS E1 hE1)
  have := congrArg (fun ν : Measure SP => ν E2) this
  rwa [Measure.map_apply hp2 hE2, Measure.map_apply hp2 hE2, Measure.restrict_apply (hp2 hE2),
    Measure.restrict_apply (hp2 hE2), ← e] at this

end CriticalFK.P455
