import CriticalFK.P475Read
import CriticalFK.P475Pair

/-! P475: **the remaining disk is jointly measurable in sample and time**, up to null sets, for every law of the marked disk (from the stages of
`P463`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P475
open S05
open S07 (cutReadout)
open S44 (critLaw)
open P463 (Smp clB clE clP)

/-- As `cs_ae`, for functions of sample and time. -/
theorem cs_joint (H : S44.CritMap_exists) {Z : Type} [MeasurableSpace Z] (F : MarkedD → Geometry → ℝ≥0 → Z)
    (h : ∀ (Y : Type) [MeasurableSpace Y] (R : Smp Y), (Measurable fun p : Y × ℝ≥0 => R.cp 2 p.1 p.2) → Measurable (R.du 2) →
      Measurable fun q : Y × ℝ≥0 => F (R.D q.1) (R.G q.1) q.2) {ν : Measure MarkedD} [IsFiniteMeasure ν]
    (hν : ∀ᵐ d ∂ν, P112.Marks d) (m : Measure ℝ≥0) [SFinite m] :
    AEMeasurable (fun q : Cs × ℝ≥0 => F q.1.1 q.1.2 q.2) ((ν.prod critLaw).prod m) := by
  have := S44.critLaw_prob
  have hae : ∀ᵐ p ∂ν.prod critLaw, P112.Marks p.1 ∧ P106.Gen p.2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := critLaw)).ae hν,
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := critLaw)).ae (S44.critLaw_fine H)] with p h1 h2 using ⟨h1, h2.gen⟩
  obtain ⟨S, h0, mS, hS⟩ := hae.exists_measurable_mem
  have := P463.finite_sub (μ := ν.prod critLaw) mS
  let R : Smp S := ⟨fun p => p.1.1, fun p => p.1.2, measurable_fst.comp measurable_subtype_coe, measurable_snd.comp measurable_subtype_coe,
    fun p => (hS p p.2).1, fun p => (hS p p.2).2⟩
  obtain ⟨S', mS', h0', k1, k2⟩ := R.stage_one 2 ((ν.prod critLaw).comap ((↑) : S → Cs))
  let R' : Smp S' := R.comp (f := ((↑) : S' → S)) measurable_subtype_coe
  have k3 := h S' R' k1 k2
  -- the set of good samples
  let B : Set Cs := ((↑) : S → Cs) '' S'
  have mB : MeasurableSet B := (MeasurableEmbedding.subtype_coe mS).measurableSet_image.2 mS'
  have hB : (ν.prod critLaw) Bᶜ = 0 := by
    have e : Bᶜ ⊆ Sᶜ ∪ ((↑) : S → Cs) '' S'ᶜ := fun p hp => by
      by_cases hs : p ∈ S
      · exact .inr ⟨⟨p, hs⟩, fun h => hp ⟨_, h, rfl⟩, rfl⟩
      · exact .inl hs
    refine measure_mono_null e (measure_union_null h0 ?_)
    rwa [(MeasurableEmbedding.subtype_coe mS).comap_apply] at h0'
  have mBu : MeasurableSet {q : Cs × ℝ≥0 | q.1 ∈ B} := measurable_fst mB
  refine P463.ae_from (S := {q : Cs × ℝ≥0 | q.1 ∈ B}) mBu ?_ ?_
  · have e : {q : Cs × ℝ≥0 | q.1 ∈ B}ᶜ = Bᶜ ×ˢ univ := by ext q; simp
    rw [e, Measure.prod_prod, hB, zero_mul]
  · have hb : ∀ q : {q : Cs × ℝ≥0 | q.1 ∈ B}, ∃ x : S', ((x : S) : Cs) = q.1.1 := fun q => by
      obtain ⟨x, hx, e⟩ := q.2
      exact ⟨⟨x, hx⟩, e⟩
    choose j hj using hb
    have mj : Measurable j := by
      have em := (MeasurableEmbedding.subtype_coe mS).comp (MeasurableEmbedding.subtype_coe mS')
      refine em.measurable_comp_iff.1 ?_
      have : (((↑) : S → Cs) ∘ ((↑) : S' → S)) ∘ j = fun q : {q : Cs × ℝ≥0 | q.1 ∈ B} => q.1.1 := funext hj
      rw [this]; exact measurable_fst.comp measurable_subtype_coe
    have h5 := k3.comp (f := fun q : {q : Cs × ℝ≥0 | q.1 ∈ B} => (j q, q.1.2)) (mj.prodMk (measurable_snd.comp measurable_subtype_coe))
    have e : (fun q : {q : Cs × ℝ≥0 | q.1 ∈ B} => F q.1.1.1 q.1.1.2 q.1.2) =
        fun q => F ((j q : S) : Cs).1 ((j q : S) : Cs).2 q.1.2 := funext fun q => by rw [hj]
    rw [e]
    exact h5.aemeasurable

/-- A test of the remaining disk at the clock time `t` (0 after the end). -/
def postV (F : MarkedD → ℝ≥0∞) (D : MarkedD) (g : Geometry) (t : ℝ≥0) : ℝ≥0∞ := if (t : ℝ≥0∞) < duration 2 D g then F (rem D g t) else 0

theorem postV_eq (F : MarkedD → ℝ≥0∞) (D : MarkedD) (g : Geometry) (t : ℝ≥0) : postValue (pinchRun 2 D g) t F = postV F D g t := by
  unfold postValue postV
  show (match (if (t : ℝ≥0∞) < duration 2 D g then some (stateAt 2 D g (completeAt 2 D g t)) else none) with
    | none => 0 | some c => F (c.disk, c.target)) = _
  split_ifs <;> rfl

theorem rem_eq (D : MarkedD) (g : Geometry) (t : ℝ≥0) : rem D g t =
    (((stateAt 2 D g (completeAt 2 D g t)).disk.1, (stateAt 2 D g (completeAt 2 D g t)).source), (stateAt 2 D g (completeAt 2 D g t)).target) := rfl

theorem rem_joint {Y : Type} [MeasurableSpace Y] (R : Smp Y) (h1 : Measurable fun p : Y × ℝ≥0 => R.cp 2 p.1 p.2) :
    Measurable fun q : Y × ℝ≥0 => rem (R.D q.1) (R.G q.1) q.2 := by
  have h3 : Measurable fun q : Y × ℝ≥0 => (q.1, R.cp 2 q.1 q.2) := measurable_fst.prodMk h1
  have a1 := (R.St_disk 2).comp h3
  have a2 := (R.St_source 2).comp h3
  have a3 := (R.St_target 2).comp h3
  have e : (fun q : Y × ℝ≥0 => rem (R.D q.1) (R.G q.1) q.2) = fun q =>
      ((((fun p => (R.St 2 p).disk.1) ∘ fun q : Y × ℝ≥0 => (q.1, R.cp 2 q.1 q.2)) q, ((fun p => (R.St 2 p).source) ∘ fun q : Y × ℝ≥0 => (q.1, R.cp 2 q.1 q.2)) q),
        ((fun p => (R.St 2 p).target) ∘ fun q : Y × ℝ≥0 => (q.1, R.cp 2 q.1 q.2)) q) := funext fun q => rem_eq _ _ _
  rw [e]
  exact (a1.prodMk a2).prodMk a3

theorem post_joint {Y : Type} [MeasurableSpace Y] (R : Smp Y) (h1 : Measurable fun p : Y × ℝ≥0 => R.cp 2 p.1 p.2) (h2 : Measurable (R.du 2))
    {F : MarkedD → ℝ≥0∞} (hF : Measurable F) : Measurable fun q : Y × ℝ≥0 => postV F (R.D q.1) (R.G q.1) q.2 :=
  Measurable.ite (measurableSet_lt measurable_snd.coe_nnreal_ennreal (h2.comp measurable_fst)) (hF.comp (rem_joint R h1)) measurable_const

end CriticalFK.P475
