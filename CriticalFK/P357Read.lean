import CriticalFK.P357Local
import CriticalFK.P357Points
import CriticalFK.P11MeasurableScalar

/-! U8.6c, and the second clause of U8.6d. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P357
open P356 S01

/-- **Third clause of U8.6c.** -/
theorem local_reader (U : Window) (P : Measure (Fld U)) [IsProbabilityMeasure P] (hP : LocalAC U P) :
    S16.HasReader P criticalChaos id := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _
  have hL := L2_2_proved U P inferInstance hP
  obtain ⟨V, ρ, hc, hV⟩ := hP
  have h1 : ∀ᵐ g ∂P, ∀ n, (points (V n)).Nonempty →
      Rec rad (V n) ((criticalChaos g).restrict (points (V n))) (restrictField (V n) g) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : (points (V n)).Nonempty
    · obtain ⟨a, b⟩ := hV n hn
      filter_upwards [local_ok a b, (hL.2.1 (V n) a.1).2] with g h e _
      rw [← e]; exact h.2
    · exact ae_of_all _ fun g h => (hn h).elim
  refine reader_of_code (P53.measurable_criticalChaos U) (measurable_code V) h1 fun g hg g' hg' e => ?_
  refine glue (fun n : {n // (points (V n)).Nonempty} => V n.1) (fun n => (hV n.1 n.2).1.1)
    (fun z hz => ?_) g g' fun n => ?_
  · rw [hc] at hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    exact ⟨⟨n, z, hn⟩, hn⟩
  · refine fam_sep fun j hj => tendsto_nhds_unique (hg n.1 n.2 j hj).2 ?_
    refine (hg' n.1 n.2 j hj).2.congr fun k => ?_
    exact (congrFun e (n.1, k, j)).symm

/-- The disk of the first two clauses. -/
abbrev dsk : Window := win (Metric.ball (0 : ℂ) (1 / 2))

/-- **U8.6c.** No hypothesis. -/
theorem U8_6c_of : S16.U8_6c := by
  refine ⟨fun φ => ?_, ?_, fun U P _ hP => ⟨P53.measurable_criticalChaos U, local_reader U P hP⟩⟩
  · have hφ : (⇑(asTest ⊤ φ) : ℂ → ℝ) = ⇑φ := funext (asTest_of φ (subset_univ _))
    have h := plane_tendsto (asTest ⊤ φ)
    refine h.congr fun η => ?_
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    show |S16.testedLogBallReader (criticalChaos h) m0 η (asTest ⊤ φ) - h (asTest ⊤ φ)| ^ 2 =
      |S16.testedLogBallReader (criticalChaos h) m0 η φ - (restrictField dsk h) φ| ^ 2
    rw [hφ, MoT.S03F1.restrict_eval le_top]
  · let ψ : ℕ → Test dsk := fun j =>
      if tsupport (fun z => fam j z) ⊆ points dsk then asTest dsk (fam j) else 0
    refine ⟨rad, ψ, rad_pos, rad_lim, fun h g H => fam_sep fun j hj => ?_, ?_⟩
    · have := H j
      simpa only [ψ, ite_eq_left hj] using this
    · filter_upwards [plane_rec] with h hh j
      by_cases hj : tsupport (fun z => fam j z) ⊆ points dsk
      · have e : ψ j = asTest dsk (fam j) := ite_eq_left hj
        have e2 : (⇑(ψ j) : ℂ → ℝ) = ⇑(fam j) := by
          rw [e]; exact funext (asTest_of _ hj)
        have h1 := (hh j (subset_univ _)).2
        rw [MoT.S03F1.restrict_eval le_top, e2, Lib.N2_3.asTest_self]
        rw [Lib.N2_3.asTest_self] at h1
        exact h1
      · have e : ψ j = 0 := ite_eq_right hj
        rw [e, map_zero]
        refine tendsto_const_nhds.congr fun k => ?_
        show (0 : ℝ) = ∫ z, (0 : ℝ) * _
        simp

/-- Elements of `H^{-1}` whose local fields agree on the windows of a cover of the complement of a set. -/
theorem agree_of {E : Set ℂ} {H K : ST2.HMinusOne} {ι : Type} (V : ι → Window)
    (hc : ∀ z ∉ E, ∃ i, z ∈ points (V i))
    (h : ∀ i, restrictField (V i) (ST2.localField 2 H) = restrictField (V i) (ST2.localField 2 K)) :
    S16.AgreeOff E H K := by
  intro φ hφ
  let U : Window := ⟨⋃ i, points (V i), isOpen_iUnion fun i => (V i).isOpen⟩
  have hV : ∀ i, V i ≤ U := fun i => subset_iUnion (fun i => points (V i)) i
  have h1 : restrictField U (ST2.localField 2 H) = restrictField U (ST2.localField 2 K) :=
    glue V hV (fun z hz => mem_iUnion.1 hz) _ _ fun i => by
      rw [MoT.S03S2.rest_rest (hV i) le_top, MoT.S03S2.rest_rest (hV i) le_top, h i]
  let ψ : PlaneTest := P10.mulTestCLM ST2.ground P10.ground_smooth φ
  have hψ : ∀ z, ψ z = ST2.ground z * φ z := fun z => by simp [ψ, mul_comm]
  have hd : ST2.dividedTest ψ = φ := by
    ext z
    rw [ST2.dividedTest_apply, hψ, mul_div_cancel_left₀ _ (P10.ground_pos z).ne']
  have hs : tsupport (fun z => ψ z) ⊆ points U := by
    have a : tsupport (fun z => ψ z) ⊆ tsupport fun z => φ z := by
      refine closure_mono fun z hz h0 => hz ?_
      show ψ z = 0
      rw [hψ, show φ z = 0 from h0, mul_zero]
    exact fun z hz => mem_iUnion.2 (hc z (disjoint_left.1 hφ (a hz)))
  have h2 := congrArg (fun k : Fld U => k (asTest U ψ)) h1
  simp only [MoT.S03F1.restrict_eval (le_top : U ≤ ⊤)] at h2
  have e : asTest ⊤ (asTest U ψ) = ψ := by
    refine TestFunction.ext fun z => ?_
    rw [asTest_of _ (subset_univ _), asTest_of _ hs]
  rw [e] at h2
  have h3 : ST2.scalarPlane H ψ = ST2.scalarPlane K ψ := add_right_cancel h2
  rwa [ST2.scalarPlane_spec H ψ, ST2.scalarPlane_spec K ψ, hd] at h3

theorem ac_smul {U : Window} {P : Measure (Fld U)} (h : LocalAC U P) (a : ℝ≥0∞) : LocalAC U (a • P) := by
  obtain ⟨V, ρ, hc, hV⟩ := h
  refine ⟨V, ρ, hc, fun n hn => ⟨⟨(hV n hn).1.1, (hV n hn).1.2.1, ?_⟩, (hV n hn).2⟩⟩
  exact ((Measure.smul_absolutelyContinuous).map (hV n hn).2).trans (hV n hn).1.2.2

theorem rr (V : Window) (μ : Measure ℂ) (s : Set ℂ) :
    (μ.restrict s).restrict (points V) = μ.restrict (points V ∩ s) :=
  Measure.restrict_restrict V.isOpen.measurableSet

/-- Locality of the chaos for a finite measure. -/
theorem local_eq {U V : Window} (hVU : V ≤ U) {P : Measure (Fld U)} [IsFiniteMeasure P]
    (hP : LocalAC U P) :
    ∀ᵐ h ∂P, criticalChaos (restrictField V h) = (criticalChaos h).restrict (points V) := by
  by_cases h0 : P = 0
  · rw [h0]; simp
  have : NeZero P := ⟨h0⟩
  have h1 := ((L2_2_proved U ((P univ)⁻¹ • P) inferInstance (ac_smul hP _)).2.1 V hVU).2
  have h2 : P ≪ (P univ)⁻¹ • P := Measure.absolutelyContinuous_smul
    (ENNReal.inv_ne_zero.2 (measure_ne_top P _))
  exact h2 h1

/-- **Second clause of U8.6d.** -/
theorem global_reader (P : Measure ST2.HMinusOne) [IsProbabilityMeasure P]
    (μ : ST2.HMinusOne → Measure ℂ) (h : S16.GlobalReaderInput P μ) :
    Measurable μ ∧ S16.HasReader P μ id := by
  refine ⟨h.1, ?_⟩
  obtain ⟨hμ, V, O, hV, hf⟩ := h
  have : PolishSpace ST2.HMinusOne := P11.hMinusOne_polish
  choose W ρ hc hW using fun n => (hV n).2.2.1
  let R : ST2.HMinusOne → ℕ → ℕ → Prop := fun H n m =>
    Rec rad (W n m) ((μ H).restrict (points (W n m))) (restrictField (W n m) (ST2.localField 2 H))
  have h1 : ∀ᵐ H ∂P, ∀ n, H ∈ O n → ∀ m, (points (W n m)).Nonempty → R H n m := by
    refine ae_all_iff.2 fun n => (ae_restrict_iff' (hV n).1).1 (ae_all_iff.2 fun m => ?_)
    by_cases hn : (points (W n m)).Nonempty
    · obtain ⟨a, b⟩ := hW n m hn
      have h2 := ae_of_ae_map (hV n).2.1.aemeasurable (local_ok a b)
      have h3 := ae_of_ae_map (hV n).2.1.aemeasurable (local_eq a.1 (hV n).2.2.1)
      filter_upwards [h2, h3, (hV n).2.2.2] with H u v w _
      have hu := u.2
      rw [v, ← w, rr (W n m),
        inter_eq_left.2 (show points (W n m) ⊆ points (V n) from a.1),
        MoT.S03S2.rest_rest a.1 le_top] at hu
      exact hu
    · exact ae_of_all _ fun g h => (hn h).elim
  let d := Denumerable.eqv ((ℕ × ℕ) × (ℕ × ℕ))
  let Z : (ℕ × ℕ) × (ℕ × ℕ) → Window := fun i => W i.1.1 i.1.2 ⊓ W i.2.1 i.2.2
  refine reader_of_code hμ (measurable_code fun k => Z (d.symm k)) (hf.and h1) fun H hH K hK e => ?_
  let E : ST2.HMinusOne → Set ℂ := fun H => univ \ ⋃ n, if H ∈ O n then points (V n) else ∅
  have hE : ∀ (H : ST2.HMinusOne) (z : ℂ), z ∉ E H → ∃ n m, H ∈ O n ∧ z ∈ points (W n m) := by
    intro H z hz
    have : z ∈ ⋃ n, if H ∈ O n then points (V n) else ∅ := by_contra fun h => hz ⟨mem_univ _, h⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 this
    by_cases hO : H ∈ O n
    · rw [ite_eq_left hO, hc n] at hn
      obtain ⟨m, hm⟩ := mem_iUnion.1 hn
      exact ⟨n, m, hO, hm⟩
    · rw [ite_eq_right hO] at hn; exact hn.elim
  refine finite_points (E H ∪ E K) H K (hH.1.union hK.1) ?_
  let ι := {i : (ℕ × ℕ) × (ℕ × ℕ) // H ∈ O i.1.1 ∧ K ∈ O i.2.1 ∧ (points (Z i)).Nonempty}
  refine agree_of (fun i : ι => Z i.1) (fun z hz => ?_) fun i => ?_
  · obtain ⟨n, m, a, b⟩ := hE H z fun h => hz (Or.inl h)
    obtain ⟨n', m', a', b'⟩ := hE K z fun h => hz (Or.inr h)
    exact ⟨⟨((n, m), (n', m')), a, a', z, b, b'⟩, b, b'⟩
  · obtain ⟨i, a, a', z, hz⟩ := i
    have b1 : Z i ≤ W i.1.1 i.1.2 := inf_le_left
    have b2 : Z i ≤ W i.2.1 i.2.2 := inf_le_right
    have r1 := (hH.2 _ a i.1.2 ⟨z, b1 hz⟩).restrict rad_pos rad_lim b1
    have r2 := (hK.2 _ a' i.2.2 ⟨z, b2 hz⟩).restrict rad_pos rad_lim b2
    rw [rr (Z i),
      inter_eq_left.2 (show points (Z i) ⊆ points (W i.1.1 i.1.2) from b1),
      MoT.S03S2.rest_rest b1 le_top] at r1
    rw [rr (Z i),
      inter_eq_left.2 (show points (Z i) ⊆ points (W i.2.1 i.2.2) from b2),
      MoT.S03S2.rest_rest b2 le_top] at r2
    refine fam_sep fun j hj => tendsto_nhds_unique (r1 j hj).2 ((r2 j hj).2.congr fun k => ?_)
    have := congrFun e (d i, k, j)
    simp only [code, Equiv.symm_apply_apply] at this
    exact this.symm

end CriticalFK.P357
