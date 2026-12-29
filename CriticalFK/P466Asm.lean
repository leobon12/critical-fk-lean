import CriticalFK.P466Meas

/-!
# From the fibres to the field: fixed marks

`null_ev`, `aem_fld`: the clause and the field of the rest are measurable up to null sets. `one_ev`, `one_law`: the two clauses of `S44.Q13_restart`
for fixed marks and a fixed stopping time.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S10
open S07 (SignedRecord signedStopPast geometricMarks)
open S05 (parentTrace Geometry)

section General
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ] {c : ℝ} {x y : Y → ℂ} {J : Y → Fld dWin} {t : Y → ℝ≥0}

/-- The set of good points. -/
theorem good_part (h : ∀ᵐ w ∂μ, GoodMarks (x w) (y w) ∧ P106.Gen (geo c (x w) (y w) (J w))) :
    ∃ S : Set Y, MeasurableSet S ∧ (∀ᵐ w ∂μ, w ∈ S) ∧ ∀ w ∈ S, GoodMarks (x w) (y w) ∧ P106.Gen (geo c (x w) (y w) (J w)) := by
  obtain ⟨T, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Tᶜ, h2.compl, ae_iff.2 (by simpa using h3), fun w hw => not_not.1 fun hn => hw (h1 hn)⟩

variable (hF : Measurable signedExplorationFamily) (mx : Measurable x) (my : Measurable y) (mJ : Measurable J) (mt : Measurable t)
  (h : ∀ᵐ w ∂μ, GoodMarks (x w) (y w) ∧ P106.Gen (geo c (x w) (y w) (J w)))
include hF mx my mJ mt h

theorem null_ev : NullMeasurableSet {w | ∃ α, EvR c (x w) (y w) (J w) (t w) α} μ := by
  obtain ⟨S, h1, h2, h3⟩ := good_part h
  have D : Dat (S := S) c (fun s => x s) (fun s => y s) (fun s => J s) (fun s => t s) :=
    ⟨hF, mx.comp measurable_subtype_coe, my.comp measurable_subtype_coe, mJ.comp measurable_subtype_coe, mt.comp measurable_subtype_coe,
      fun s => (h3 s s.2).1, fun s => (h3 s s.2).2⟩
  have hm : MeasurableSet {r : Y × ℝ≥0 | r.1 ∈ S ∧ EvR c (x r.1) (y r.1) (J r.1) (t r.1) r.2} := by
    have := ((MeasurableEmbedding.subtype_coe h1).prodMap (MeasurableEmbedding.id (α := ℝ≥0))).measurableSet_image.2 D.ev_meas
    convert this using 1
    ext ⟨w, α⟩
    constructor
    · rintro ⟨h4, h5⟩; exact ⟨(⟨w, h4⟩, α), h5, rfl⟩
    · rintro ⟨⟨s, β⟩, h4, h5⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
      exact ⟨s.2, h4⟩
  refine (P106.null_exists μ (E := fun w α => w ∈ S ∧ EvR c (x w) (y w) (J w) (t w) α) hm).congr ?_
  filter_upwards [h2] with w hw
  exact propext (exists_congr fun α => and_iff_right hw)

theorem aem_fld : AEMeasurable (fun w => pullAdd dWin (restChart (x w) (y w) (geo c (x w) (y w) (J w)) (t w)) (fun _ => 0) (J w)) μ := by
  obtain ⟨S, h1, h2, h3⟩ := good_part h
  have D : Dat (S := S) c (fun s => x s) (fun s => y s) (fun s => J s) (fun s => t s) :=
    ⟨hF, mx.comp measurable_subtype_coe, my.comp measurable_subtype_coe, mJ.comp measurable_subtype_coe, mt.comp measurable_subtype_coe,
      fun s => (h3 s s.2).1, fun s => (h3 s s.2).2⟩
  rw [← Measure.restrict_eq_self_of_ae_mem h2]
  exact aemeasurable_restrict_of_measurable_subtype h1 D.fld_meas

end General

section Kernel
variable {Ω : Type} {ℋ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_of_fibres (hle : ℋ ≤ mΩ) {E : Set Ω} (hE : NullMeasurableSet E P) (h : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P ℋ ω₀, ω ∈ E) : ∀ᵐ ω ∂P, ω ∈ E := by
  obtain ⟨T, h1, h2⟩ := hE
  have h3 := InteractingSLE.Sec7.Aux122Disint.ae_ae_condExpKernel hle h2.mem_iff
  have h4 : ∀ᵐ ω ∂P, ω ∈ T := by
    refine ae_iff.2 (show P Tᶜ = 0 from ?_)
    rw [← Lib.CondKernelAe.lintegral_condExpKernel (P := P) (m := ℋ) h1.compl]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h, h3] with ω₀ a b
    have k : ∀ᵐ ω ∂condExpKernel P ℋ ω₀, ω ∈ T := by filter_upwards [a, b] with ω a b using b.1 a
    exact ae_iff.1 k
  filter_upwards [h2.mem_iff, h4] with ω a b
  exact a.2 b

/-- The law of a variable which has the same law on every fibre. -/
theorem fibre_law (hle : ℋ ≤ mΩ) {Z : Type*} [MeasurableSpace Z] {H : Ω → Z} (hH : AEMeasurable H P) {ρ : Measure Z}
    (h : ∀ᵐ ω₀ ∂P, ∃ H₀ : Ω → Z, Measurable H₀ ∧ (condExpKernel P ℋ ω₀).map H₀ = ρ ∧ ∀ᵐ ω ∂condExpKernel P ℋ ω₀, H ω = H₀ ω)
    {A : Set Ω} (hA : MeasurableSet[ℋ] A) : (P.restrict A).map H = P A • ρ := by
  obtain ⟨H', m', e'⟩ := hH
  have e1 := InteractingSLE.Sec7.Aux122Disint.ae_ae_condExpKernel hle e'
  rw [Measure.map_congr (ae_restrict_of_ae e')]
  ext M hM
  rw [Measure.map_apply m' hM, Measure.restrict_apply (m' hM), inter_comm, Measure.smul_apply, smul_eq_mul]
  have k : ∀ᵐ ω₀ ∂P, condExpKernel P ℋ ω₀ (H' ⁻¹' M) = ρ M := by
    filter_upwards [e1, h] with ω₀ a ⟨H₀, m₀, l₀, b⟩
    rw [← l₀, Measure.map_apply m₀ hM]
    refine measure_congr ?_
    filter_upwards [a, b] with ω c d
    exact propext (by show H' ω ∈ M ↔ H₀ ω ∈ M; rw [← c, d])
  have hA' := hle A hA
  rw [← Lib.CondKernelAe.lintegral_condExpKernel (m := ℋ) (hA'.inter (m' hM)), mul_comm, ← setLIntegral_const, ← lintegral_indicator hA']
  refine lintegral_congr_ae ?_
  filter_upwards [k, InteractingSLE.Sec7.Aux122Disint.ae_condExpKernel_apply_eq_indicator hle hA] with ω₀ a b
  by_cases hω : ω₀ ∈ A
  · rw [indicator_of_mem hω] at b ⊢
    rw [← a]
    refine measure_congr ?_
    have : ∀ᵐ ω ∂condExpKernel P ℋ ω₀, ω ∈ A := (prob_compl_eq_zero_iff hA').2 b
    filter_upwards [this] with ω c
    exact propext (and_iff_right c)
  · rw [indicator_of_notMem hω] at b ⊢
    exact measure_mono_null inter_subset_left b

theorem ae_map_null {Z : Type*} [MeasurableSpace Z] {f : Ω → Z} (hf : Measurable f) {E : Set Z} (hE : NullMeasurableSet E (P.map f))
    (h : ∀ᵐ ω ∂P, f ω ∈ E) : ∀ᵐ z ∂P.map f, z ∈ E := by
  obtain ⟨T, h1, h2⟩ := hE
  have h3 := ae_of_ae_map hf.aemeasurable h2.mem_iff
  have h4 : ∀ᵐ z ∂P.map f, z ∈ T := (ae_map_iff hf.aemeasurable h1).2 (by filter_upwards [h, h3] with ω a b using b.1 a)
  filter_upwards [h2.mem_iff, h4] with z a b using a.2 b

end Kernel

/-! ## Fixed marks -/

variable {c : ℝ} {x y : ℂ} {τ : SignedRecord → ℝ≥0}

/-- What the theorem uses of the statements before it. -/
structure Use : Prop where
  tv : P201.TV
  chart : Q13_chart
  tr : Q13_transport
  stop : Q13_stop
  hs : ∀ᵐ k ∂zeroLaw, Hs k (crit k)

theorem Use.field (U : Use) (c : ℝ) (hd : GoodMarks x y) {p : HField → Prop} (h : ∀ᵐ k ∂zeroLaw, p k) : ∀ᵐ J ∂levelLaw c, p (chordField c x y J) := by
  rw [show zeroLaw = _ from (U.tr.2.1 c x y hd).2.symm] at h
  exact ae_of_ae_map (U.tr.2.1 c x y hd).1.aemeasurable h

theorem geo_crit (c : ℝ) (hd : GoodMarks x y) (J : Fld dWin) : geo c x y J = crit (chordField c x y J) := geometry_eq _ _ _ _ hd

theorem Use.good (U : Use) (c : ℝ) (hd : GoodMarks x y) : ∀ᵐ J ∂levelLaw c, GoodMarks x y ∧ P106.Gen (geo c x y J) :=
  (U.field c hd U.hs).mono fun J h => ⟨hd, by rw [geo_crit c hd]; exact h.tour.fine.gen⟩

/-- The time of the stop, read from the field. -/
def tj (c : ℝ) (x y : ℂ) (τ : SignedRecord → ℝ≥0) (J : Fld dWin) : ℝ≥0 := τ (signedExploration c x y J)

theorem Use.se_meas (U : Use) (c : ℝ) (x y : ℂ) : Measurable (signedExploration c x y) :=
  U.tr.1.comp (f := fun J : Fld dWin => (c, x, y, J)) (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-- The free times, in the half-plane. -/
theorem Use.free (U : Use) (hd : GoodMarks x y) (hf : ∀ᵐ J ∂levelLaw c, Free (signedExploration c x y J) (τ (signedExploration c x y J))) :
    ∀ᵐ k ∂zeroLaw, ¬ InTour (crit k) (tim c x y τ k) ∧ ¬ StartsTour (crit k) (tim c x y τ k) := by
  rw [← back_law U.tr hd] at hf
  filter_upwards [ae_of_ae_map (back_meas hd).aemeasurable hf, U.hs] with k a b
  obtain ⟨a1, a2⟩ := a
  have e : (signedExploration c x y (back c x y k)).geometry = crit k := geo_back hd k
  rw [e] at a1 a2
  exact ⟨(b.tour.zeroGap_iff _).1 a1, a2⟩

/-- **The rest continues, for fixed marks.** -/
theorem Use.one_ev (U : Use) (hd : GoodMarks x y) (hτ : AEStop c x y τ)
    (hf : ∀ᵐ J ∂levelLaw c, Free (signedExploration c x y J) (τ (signedExploration c x y J))) :
    ∀ᵐ J ∂levelLaw c, ∃ α, EvR c x y J (tj c x y τ J) α := by
  obtain ⟨Ω, mΩ, hS, P, hP, X, h, 𝓕, B, C⟩ := exists_trunk
  have hL := U.stop c x y hd τ hτ hf
  have mh := C.mh
  have hle := past_le (c := c) U.tr hd hτ.1 mh
  have mb : Measurable fun ω => back c x y (h ω) := (back_meas hd).comp mh
  have lb : P.map (fun ω => back c x y (h ω)) = levelLaw c := by
    rw [← back_law U.tr hd, ← C.law, Measure.map_map (back_meas hd) mh]; rfl
  have mt : Measurable (tj c x y τ) := hτ.1.comp (U.se_meas c x y)
  have good := U.good c hd
  have n1 := null_ev (μ := levelLaw c) (c := c) (x := fun _ => x) (y := fun _ => y) (J := fun J => J) (t := tj c x y τ) U.tr.1 measurable_const
    measurable_const measurable_id mt good
  rw [← lb] at good
  have n2 := null_ev (μ := P) (c := c) (x := fun _ => x) (y := fun _ => y) (J := fun ω => back c x y (h ω)) (t := fun ω => tj c x y τ (back c x y (h ω)))
    U.tr.1 measurable_const measurable_const mb (mt.comp mb) (ae_of_ae_map mb.aemeasurable good)
  rw [← lb] at n1 ⊢
  refine ae_map_null mb n1 (ae_of_fibres hle n2 ?_)
  filter_upwards [ae_fibre U.tv U.chart U.tr hd hτ.1 hL U.hs C (U.free hd hf)] with ω₀ k
  filter_upwards [k.2] with ω ⟨a, _, b1, b2⟩
  obtain ⟨-, -, α, hα, a1, a2⟩ := a
  have hr := (rest_marks hd b1.tour.fine.gen (tim c x y τ (h ω))).1
  refine ⟨α, ?_⟩
  have e := geo_back (c := c) hd (h ω)
  have d1 := (Hs.sam_crit (c := c) hd b1).toSam.dis
  have d2 := (Hs.sam hr b2).toSam.dis
  show EvR c x y (back c x y (h ω)) (tim c x y τ (h ω)) α
  unfold EvR
  simp only [e]
  exact ev_of hα d1 d2 a1 a2

/-- **The field of the rest is free and independent of the past.** -/
theorem Use.one_law (U : Use) (hd : GoodMarks x y) (hτ : AEStop c x y τ)
    (hf : ∀ᵐ J ∂levelLaw c, Free (signedExploration c x y J) (τ (signedExploration c x y J)))
    {S : Set SignedRecord} (hS : MeasurableSet[signedStopPast τ] S) {Φ : Fld dWin → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ J in signedExploration c x y ⁻¹' S, Φ (pullAdd dWin (restChart x y (geo c x y J) (τ (signedExploration c x y J))) (fun _ => 0) J) ∂levelLaw c =
      levelLaw c (signedExploration c x y ⁻¹' S) * ∫⁻ k, Φ k ∂levelLaw c := by
  obtain ⟨Ω, mΩ, hSt, P, hP, X, h, 𝓕, B, C⟩ := exists_trunk
  have hL := U.stop c x y hd τ hτ hf
  have mh := C.mh
  have hle := past_le (c := c) U.tr hd hτ.1 mh
  have mb : Measurable fun ω => back c x y (h ω) := (back_meas hd).comp mh
  have lb : P.map (fun ω => back c x y (h ω)) = levelLaw c := by
    rw [← back_law U.tr hd, ← C.law, Measure.map_map (back_meas hd) mh]; rfl
  have mt : Measurable (tj c x y τ) := hτ.1.comp (U.se_meas c x y)
  have good := U.good c hd
  have a1 : AEMeasurable (fun J => pullAdd dWin (restChart x y (geo c x y J) (tj c x y τ J)) (fun _ => 0) J) (levelLaw c) :=
    aem_fld (μ := levelLaw c) (c := c) (x := fun _ => x) (y := fun _ => y) (J := fun J => J) (t := tj c x y τ) U.tr.1 measurable_const
      measurable_const measurable_id mt good
  set F : Fld dWin → Fld dWin := fun J => pullAdd dWin (restChart x y (geo c x y J) (tj c x y τ J)) (fun _ => 0) J with hFd
  have mS : MeasurableSet (signedExploration c x y ⁻¹' S) := past_meas U.tr.1 hd (U.tr.2.1 c x y hd).1 hτ.1 hS
  have a2 : AEMeasurable (fun ω => F (back c x y (h ω))) P := by
    rw [← lb] at a1; exact a1.comp_measurable mb
  have key : (P.restrict ((fun ω => back c x y (h ω)) ⁻¹' (signedExploration c x y ⁻¹' S))).map (fun ω => F (back c x y (h ω))) =
      P ((fun ω => back c x y (h ω)) ⁻¹' (signedExploration c x y ⁻¹' S)) • levelLaw c := by
    refine fibre_law hle a2 ?_ ⟨S, hS, rfl⟩
    filter_upwards [ae_fibre U.tv U.chart U.tr hd hτ.1 hL U.hs C (U.free hd hf),
      ae_of_ae_map C.mh.aemeasurable (C.law ▸ U.hs : ∀ᵐ k ∂P.map h, Hs k (crit k))] with ω₀ k k0
    have hc := rest_cht hd k0.tour.fine.gen (tim c x y τ (h ω₀))
    refine ⟨_, (P213.measurable_pullAdd (U := dWin) (V := dWin) (by rw [ptsD]; exact hc.diff) (by rw [ptsD]; exact hc.bij.injOn)
      (by rw [ptsD]; exact hc.bij.mapsTo.mono_right (rest_sub hd k0.tour.fine.gen _)) continuousOn_const).comp mb, k.1, ?_⟩
    filter_upwards [k.2] with ω ⟨_, b, _, _⟩
    have e := geo_back (c := c) hd (h ω)
    show pullAdd dWin (restChart x y (geo c x y (back c x y (h ω))) (tim c x y τ (h ω))) (fun _ => 0) (back c x y (h ω)) = _
    rw [e, b]; rfl
  have e1 : (levelLaw c).restrict (signedExploration c x y ⁻¹' S) =
      (P.restrict ((fun ω => back c x y (h ω)) ⁻¹' (signedExploration c x y ⁻¹' S))).map fun ω => back c x y (h ω) := by
    rw [← lb, Measure.restrict_map mb mS]
  have e2 : ((levelLaw c).restrict (signedExploration c x y ⁻¹' S)).map F = levelLaw c (signedExploration c x y ⁻¹' S) • levelLaw c := by
    have e3 : levelLaw c (signedExploration c x y ⁻¹' S) = P ((fun ω => back c x y (h ω)) ⁻¹' (signedExploration c x y ⁻¹' S)) := by
      rw [← lb, Measure.map_apply mb mS]
    rw [e3, ← key, e1, AEMeasurable.map_map_of_aemeasurable ?_ mb.aemeasurable]; · rfl
    rw [← e1]; exact a1.restrict
  calc _ = ∫⁻ k, Φ k ∂((levelLaw c).restrict (signedExploration c x y ⁻¹' S)).map F := (lintegral_map' hΦ.aemeasurable a1.restrict).symm
    _ = _ := by rw [e2, lintegral_smul_measure, smul_eq_mul]

end CriticalFK.P466
