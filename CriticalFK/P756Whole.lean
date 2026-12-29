import CriticalFK.P756Transfer

/-! From tests before fixed times to selectors and events of the whole path. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P756
open S07 P145

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → CriticalBranch} {n : ℕ}

/-- The law of the path weighted by a function of the sample. -/
def wt (μ : Measure Ω) (X : Ω → CriticalBranch) (g : Ω → ℝ≥0∞) : Measure CornerPath :=
  (μ.withDensity g).map fun ω => branchPath (X ω)

theorem wt_apply (hX : AEMeasurable X μ) (g : Ω → ℝ≥0∞) {B : Set CornerPath}
    (hB : MeasurableSet B) :
    wt μ X g B = ∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' B, g ω ∂μ := by
  unfold wt
  rw [Measure.map_apply_of_aemeasurable
    ((aem_path hX).mono_ac (withDensity_absolutelyContinuous _ _)) hB,
    withDensity_apply₀ _ ((aem_path hX).nullMeasurable hB)]

theorem wt_ac (hX : AEMeasurable X μ) (g : Ω → ℝ≥0∞) :
    wt μ X g ≪ μ.map fun ω => branchPath (X ω) := by
  refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
  rw [Measure.map_apply_of_aemeasurable (aem_path hX) hB] at h0
  rw [wt_apply hX g hB]
  exact setLIntegral_measure_zero _ _ h0

theorem wt_finite [IsFiniteMeasure μ] {g : Ω → ℝ≥0∞} (hg : ∀ ω, g ω ≤ 1) :
    IsFiniteMeasure (wt μ X g) := by
  have : IsFiniteMeasure (μ.withDensity g) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top μ univ) ?_)
    calc ∫⁻ ω, g ω ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono hg
      _ = μ univ := lintegral_one
  unfold wt
  infer_instance

/-- The selection event without a bound for the total length. -/
def Sel0 (T : ℝ≥0) (P : RawPath → Fin n → Mark) (A : Set RawPath) : Set CornerPath :=
  {v | (T : ℝ≥0∞) < v.1} ∩ ({v | stopPath T v.2 ∈ A} ∩ Jumps T P)

/-- The identity up to all times and for all bounds of the total length. -/
def Horizons (μ : Measure Ω) (X : Ω → CriticalBranch) (f : Fin n → S05.D → ℝ≥0∞) : Prop :=
  ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ P : RawPath → Fin n → Mark, Measurable P →
    ∀ A : Set RawPath, MeasurableSet A →
    ∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' Sel T ε P A,
        pay X (fun v => P (stopPath T v.2)) f ω ∂μ =
      ∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' Sel T ε P A,
        ker X (fun v => P (stopPath T v.2)) f ω ∂μ

theorem remove_bound (hX : AEMeasurable X μ)
    (hreg : ∀ᵐ v ∂μ.map (fun ω => branchPath (X ω)), CornerRegular v)
    {f : Fin n → S05.D → ℝ≥0∞} (hH : Horizons μ X f)
    (T : ℝ≥0) {P : RawPath → Fin n → Mark} (hP : Measurable P)
    {A : Set RawPath} (hA : MeasurableSet A) :
    wt μ X (pay X (fun v => P (stopPath T v.2)) f) (Sel0 T P A) =
      wt μ X (ker X (fun v => P (stopPath T v.2)) f) (Sel0 T P A) := by
  let S : ℕ → Set CornerPath := fun k => Sel T (1 / ((k : ℝ) + 1)) P A
  have hS : ∀ k, MeasurableSet (S k) := fun k => measurable_Sel T _ hP hA
  have hmono : Monotone S := fun j k hjk v hv =>
    ⟨⟨hv.1.1, (one_div_le_one_div_of_le (by positivity)
      (by have := Nat.cast_le (α := ℝ).2 hjk; linarith)).trans hv.1.2⟩, hv.2⟩
  have key : ∀ g, wt μ X g (Sel0 T P A) = ⨆ k, wt μ X g (S k) := by
    intro g
    rw [← hmono.measure_iUnion]
    refine measure_congr ?_
    filter_upwards [(wt_ac hX g).ae_le hreg] with v hv
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have hp := hv.2.2.2.1 T h.1
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < perimeter v T from add_pos hp.1 hp.2)
      exact mem_iUnion.2 ⟨k, ⟨h.1, hk.le⟩, h.2⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact ⟨hk.1.1, hk.2⟩
  rw [key, key]
  refine iSup_congr fun k => ?_
  rw [wt_apply hX _ (hS k), wt_apply hX _ (hS k)]
  exact hH T _ (by positivity) P hP A hA

/-- For a selector which reads the path up to `T`, all events of the whole path. -/
theorem whole_event [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hreg : ∀ᵐ v ∂μ.map (fun ω => branchPath (X ω)), CornerRegular v)
    {f : Fin n → S05.D → ℝ≥0∞} (hf1 : ∀ i d, f i d ≤ 1) (hH : Horizons μ X f)
    (T : ℝ≥0) {P : RawPath → Fin n → Mark} (hP : Measurable P) :
    (wt μ X (pay X (fun v => P (stopPath T v.2)) f)).restrict
        ({v | (T : ℝ≥0∞) < v.1} ∩ Jumps T P) =
      (wt μ X (ker X (fun v => P (stopPath T v.2)) f)).restrict
        ({v | (T : ℝ≥0∞) < v.1} ∩ Jumps T P) := by
  have hJ : MeasurableSet ({v : CornerPath | (T : ℝ≥0∞) < v.1} ∩ Jumps T P) :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurable_Jumps T hP)
  have hfin := wt_finite (μ := μ) (X := X) (pay_le (X := X)
    (p := fun v => P (stopPath T v.2)) hf1)
  have hdead : ∀ g, ∀ᵐ v ∂(wt μ X g).restrict ({v | (T : ℝ≥0∞) < v.1} ∩ Jumps T P),
      ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0 := fun g =>
    ae_restrict_of_ae (by
      filter_upwards [(wt_ac hX g).ae_le hreg] with v hv using hv.2.2.2.2.2.1)
  have hT : ∀ g, ∀ᵐ v ∂(wt μ X g).restrict ({v | (T : ℝ≥0∞) < v.1} ∩ Jumps T P),
      (T : ℝ≥0∞) < v.1 := fun g => (ae_restrict_mem hJ).mono fun v hv => hv.1
  refine measure_eq_of_cylinders (hdead _) (hdead _) (hT _) (hT _) fun t ht A hA => ?_
  have hB : MeasurableSet {v : CornerPath | (t : ℝ≥0∞) < v.1 ∧ stopPath t v.2 ∈ A} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurable_stopPath t).comp measurable_snd hA)
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  -- the same event at the horizon `t`
  let P' : RawPath → Fin n → Mark := fun w => P (stopPath T w)
  have hP' : Measurable P' := hP.comp (measurable_stopPath T)
  let A' : Set RawPath := A ∩ {w | ∀ i, (P' w i).1 ≤ T}
  have hA' : MeasurableSet A' := by
    refine hA.inter ?_
    have e : {w | ∀ i, (P' w i).1 ≤ T} = ⋂ i, {w | (P' w i).1 ≤ T} := by ext; simp
    rw [e]
    exact .iInter fun i => measurableSet_le (measurable_pi_iff.1 hP' i).fst measurable_const
  have eP : ∀ v : CornerPath, P' (stopPath t v.2) = P (stopPath T v.2) := fun v =>
    congrArg P (P149.stopPath_stopPath ht v.2)
  have eS : {v : CornerPath | (t : ℝ≥0∞) < v.1 ∧ stopPath t v.2 ∈ A} ∩
      ({v | (T : ℝ≥0∞) < v.1} ∩ Jumps T P) = Sel0 t P' A' := by
    ext v
    simp only [Sel0, Jumps, A', mem_inter_iff, mem_ofPred_eq, eP]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h4, h5⟩
      exact ⟨h1, ⟨h2, fun i => (h5 i).2⟩, h4, fun i => ⟨(h5 i).1, (h5 i).2.trans ht⟩⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
      exact ⟨⟨h1, h2⟩, (ENNReal.coe_le_coe.2 ht).trans_lt h1, h4, fun i => ⟨(h5 i).1, h3 i⟩⟩
  have h := remove_bound hX hreg hH t hP' hA'
  simp only [eP] at h
  rw [eS]
  exact h

/-- The jumps before `T` with the numbers `m`, read from the stopped path. -/
def numbered (m : Fin n → ℕ) (w : RawPath) (i : Fin n) : Mark :=
  (P142.code (jumpEnumeration (⊤, w) (m i))).2

theorem measurable_numbered (m : Fin n → ℕ) : Measurable (numbered m) :=
  measurable_pi_iff.2 fun i =>
    ((P142.measurable_code (m i)).comp (measurable_const.prodMk measurable_id)).snd

/-- **All selectors and all events of the whole path.** -/
theorem full_of_horizons [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hreg : ∀ᵐ v ∂μ.map (fun ω => branchPath (X ω)), CornerRegular v)
    (hH : ∀ (n : ℕ) (f : Fin n → S05.D → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∀ i, S05.RootInvariant 2 (f i)) → (∀ i d, f i d ≤ 1) → Horizons μ X f) :
    FullMarkedLaw μ X := by
  intro n pick hp hi f hf hfi hf1 A hA hj
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hH := hH n f hf hfi hf1
  let D : ℚ × (Fin n → ℕ) → Set CornerPath := fun k =>
    A ∩ {v | ((Real.toNNReal k.1 : ℝ≥0) : ℝ≥0∞) < v.1 ∧
      ∀ i, jumpEnumeration (stp (Real.toNNReal k.1) v.2) (k.2 i) = some (pick v i)}
  have hpi : ∀ i, Measurable fun v => pick v i := measurable_pi_iff.1 hp
  have hD : ∀ k, MeasurableSet (D k) := fun k => by
    refine hA.inter ((measurableSet_lt measurable_const measurable_fst).inter ?_)
    have hc : ∀ i, Measurable fun v : CornerPath =>
        P142.code (jumpEnumeration (stp (Real.toNNReal k.1) v.2) (k.2 i)) := fun i =>
      (P142.measurable_code (k.2 i)).comp ((measurable_stp _).comp measurable_snd)
    have e : {v : CornerPath | ∀ i, jumpEnumeration (stp (Real.toNNReal k.1) v.2) (k.2 i) =
        some (pick v i)} = ⋂ i,
        ({v | (P142.code (jumpEnumeration (stp (Real.toNNReal k.1) v.2) (k.2 i))).1 = 1} ∩
          {v | (P142.code (jumpEnumeration (stp (Real.toNNReal k.1) v.2) (k.2 i))).2 =
            pick v i}) := by
      ext v
      simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]
      refine forall_congr' fun i => ?_
      rcases jumpEnumeration (stp (Real.toNNReal k.1) v.2) (k.2 i) with _ | j <;>
        simp [P142.code]
    change MeasurableSet {v : CornerPath | ∀ i,
      jumpEnumeration (stp (Real.toNNReal k.1) v.2) (k.2 i) = some (pick v i)}
    rw [e]
    exact .iInter fun i => ((hc i).fst (measurableSet_singleton 1)).inter
      (measurable_mark_eq (hc i).snd (hpi i))
  have hcover : A = ⋃ k, D k := by
    refine Subset.antisymm (fun v hv => ?_) (iUnion_subset fun k => inter_subset_left)
    have h0 : (0 : ℝ≥0∞) < v.1 := (zero_le).trans_lt (hj v hv ⟨0, hn⟩).2.1
    have hsup : (Finset.univ.sup fun i => ((pick v i).1 : ℝ≥0∞)) < v.1 :=
      (Finset.sup_lt_iff h0).2 fun i _ => (hj v hv i).2.1
    obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hsup
    have hnum : ∀ i, ∃ m, jumpEnumeration (stp (Real.toNNReal q) v.2) m = some (pick v i) :=
      fun i => ((P142.isJumpEnumeration.2 _).1 _).1 ((stp_isJump h2 _).2 ⟨hj v hv i,
        ENNReal.coe_le_coe.1 ((Finset.le_sup (f := fun i => ((pick v i).1 : ℝ≥0∞))
          (Finset.mem_univ i)).trans h1.le)⟩)
    choose m hm using hnum
    exact mem_iUnion.2 ⟨(q, m), hv, h2, hm⟩
  have hmain : (wt μ X (pay X pick f)).restrict (⋃ k, D k) =
      (wt μ X (ker X pick f)).restrict (⋃ k, D k) := by
    refine Measure.restrict_iUnion_congr.2 fun k => ?_
    let T := Real.toNNReal k.1
    let p : CornerPath → Fin n → Mark := fun v => numbered k.2 (stopPath T v.2)
    have hpk : ∀ v ∈ D k, p v = pick v := fun v hv => by
      funext i
      change (P142.code (jumpEnumeration (stp T v.2) (k.2 i))).2 = _
      rw [hv.2.2 i]; rfl
    have hsub : D k ⊆ {v | (T : ℝ≥0∞) < v.1} ∩ Jumps T (numbered k.2) := fun v hv => by
      have e : numbered k.2 (stopPath T v.2) = pick v := hpk v hv
      refine ⟨hv.2.1, ?_, fun i => ?_⟩
      · rw [e]; exact hi v
      · rw [e]
        exact (stp_isJump hv.2.1 _).1 (((P142.isJumpEnumeration.2 _).1 _).2 ⟨_, hv.2.2 i⟩)
    have hcongr : ∀ R : (CornerPath → Fin n → Mark) → Ω → ℝ≥0∞,
        (∀ ω, branchPath (X ω) ∈ D k → R p ω = R pick ω) →
        (wt μ X (R p)).restrict (D k) = (wt μ X (R pick)).restrict (D k) := fun R hR => by
      refine Measure.ext fun B hB => ?_
      rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
        wt_apply hX _ (hB.inter (hD k)), wt_apply hX _ (hB.inter (hD k))]
      exact lintegral_congr_ae ((ae_restrict_iff'₀
        ((aem_path hX).nullMeasurable (hB.inter (hD k)))).2
          (ae_of_all _ fun ω hω => hR ω hω.2))
    have c1 := hcongr (fun p => pay X p f) fun ω hω => by unfold pay; rw [hpk _ hω]
    have c2 := hcongr (fun p => ker X p f) fun ω hω => by unfold ker; rw [hpk _ hω]
    rw [← c1, ← c2]
    exact Measure.restrict_congr_mono hsub
      (whole_event hX hreg hf1 hH T (measurable_numbered k.2))
  rw [← hcover] at hmain
  have h := congrArg (fun M : Measure CornerPath => M A) hmain
  simp only [Measure.restrict_apply hA, inter_self] at h
  rw [wt_apply hX _ hA, wt_apply hX _ hA] at h
  exact h

#print axioms full_of_horizons
end CriticalFK.P756
