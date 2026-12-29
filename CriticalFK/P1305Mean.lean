import CriticalFK.P1305Exterior
import CriticalFK.P1171Facts

/-! P1305: the kept part of the lift in a stable window `D`, as a function of the marked wall and of
the field of its side off `D`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint Metric
open scoped Classical ENNReal
namespace CriticalFK.P1305
open S10 P801 P1080 P202 P1171 P1180 P206
open LQGMetric (pairJ pairJInv CoordJ comb)

/-- Iterated limits of measurable coordinates give a measurable field. -/
theorem measurable_assemble {Ω : Type*} [MeasurableSpace Ω] (D : Window)
    {h : CoordJ → ℕ → ℕ → Ω → ℝ} (hm : ∀ c j k, Measurable (h c j k)) {G : ℕ → Set Ω}
    (hG : ∀ j, MeasurableSet (G j)) :
    Measurable fun y => pairJInv D fun c =>
      limsup (fun j => if y ∈ G j then limsup (fun k => h c j k y) atTop else 0) atTop := by
  refine (LQGMetric.measurable_pairJInv D).comp (measurable_pi_iff.2 fun c => ?_)
  exact Measurable.limsup fun j => Measurable.ite (hG j) (Measurable.limsup fun k => hm c j k)
    measurable_const

/-- The open neighbourhood of radius `1/(j+1)`. -/
def nbh (D : Window) (j : ℕ) : Window := ⟨thickening (1 / ((j : ℝ) + 1)) (points D), isOpen_thickening⟩

theorem nbh_pos (j : ℕ) : (0 : ℝ) < 1 / ((j : ℝ) + 1) := Nat.one_div_pos_of_nat

theorem closure_nbh (D : Window) (j : ℕ) : closure (points D) ⊆ points (nbh D j) :=
  closure_subset_thickening (nbh_pos j) _

theorem bounded_nbh {D : Window} (hD : Bornology.IsBounded (points D)) (j : ℕ) :
    Bornology.IsBounded (points (nbh D j)) := hD.thickening

theorem eventually_nbh {D : Window} (hD : Bornology.IsBounded (points D)) {O : Set ℂ} (hO : IsOpen O)
    (h : closure (points D) ⊆ O) : ∀ᶠ j in atTop, closure (points (nbh D j)) ⊆ O := by
  obtain ⟨δ, hδ, h1⟩ := hD.isCompact_closure.exists_cthickening_subset_open hO h
  rw [cthickening_closure] at h1
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)] with j hj
  exact ((closure_thickening_subset_cthickening _ _).trans (cthickening_mono hj.le _)).trans h1

theorem harmonic_shift {D : Window} {T : PlaneField} (h : HarmonicDist T (points D)) (c : ℝ) :
    HarmonicMean D (restrictField D (shift T c)) := by
  obtain ⟨g, hg, hr⟩ := h
  refine ⟨fun z => g z + c, fun z hz => (hg z hz).add (InnerProductSpace.harmonicAt_const _),
    fun φ => ?_⟩
  rw [Lib.N2_3R.restrictField_apply le_top, Lib.N25_2Pin.shift_apply]
  have e : (asTest ⊤ φ : ℂ → ℝ) = φ := Lib.N2_3.coe_asTest _ (φ.tsupport_subset.trans le_top)
  rw [hr _ (by rw [e]; exact φ.tsupport_subset)]
  have i1 : Integrable fun z => g z * φ z := by
    refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_left
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport φ
    · exact (HarmonicAt.analyticAt (hg z (φ.tsupport_subset hz))).continuousAt.mul
        φ.continuous.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  simp only [add_mul]
  rw [integral_add i1 ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _),
    integral_const_mul]
  show (∫ z, g z * (asTest ⊤ φ : ℂ → ℝ) z) + c * ∫ z, (asTest ⊤ φ : ℂ → ℝ) z = _
  rw [e]

/-- **The mean.** -/
theorem exists_mean {Λ : Measure Marked} (hf : ∀ A : AuxiliaryField → Prop, (∀ᵐ J ∂auxiliaryLaw, A J) →
      ∀ᵐ y ∂Λ, A y.1.1) (hv : ∀ᵐ y ∂Λ, y.2.Valid) {N : Marked → PlaneField}
    (hN : ∀ᵐ y ∂Λ, IsRealLift y.1.1 (N y)) (t : Side) {D : Window} (hs : StableWindow D)
    (P : AuxiliaryProjection D) :
    ∃ g : Marked → Fld D, Measurable[sideExt t D N] g ∧
      ∀ᵐ y ∂Λ, closure (points D) ⊆ points (sideWindow y.2 t) →
        g y = restrictField D (N y - P.map (N y)) ∧ HarmonicMean D (g y) := by
  let φ : CoordJ → PlaneTest := fun c => asTest ⊤ (comb D c)
  have hφe : ∀ c, (φ c : ℂ → ℝ) = comb D c := fun c =>
    Lib.N2_3.coe_asTest _ ((comb D c).tsupport_subset.trans le_top)
  have hφ : ∀ c, tsupport (φ c) ⊆ points D := fun c => by rw [hφe]; exact (comb D c).tsupport_subset
  choose ψ h1 h2 using fun c j =>
    exterior_tests hs (bounded_nbh hs.bounded j) (closure_nbh D j) P (φ c) (hφ c)
  let h : CoordJ → ℕ → ℕ → Marked → ℝ := fun c j k y =>
    if tsupport (ψ c j k) ⊆ points (sideWindow y.2 t) ∧ Disjoint (tsupport (ψ c j k)) (points D)
      then N y (ψ c j k) else 0
  have hm : ∀ c j k, Measurable[sideExt t D N] (h c j k) := fun c j k =>
    Measurable.mono (measurable_iff_comap_le.2 le_rfl)
      (le_sup_of_le_right (le_iSup (fun φ : PlaneTest => MeasurableSpace.comap (fun y : Marked =>
        if tsupport φ ⊆ points (sideWindow y.2 t) ∧ Disjoint (tsupport φ) (points D)
          then N y φ else 0) inferInstance) (ψ c j k))) le_rfl
  let G : ℕ → Set Marked := fun j => {y | closure (points (nbh D j)) ⊆ points (sw t y.2)}
  have hG : ∀ j, MeasurableSet[sideExt t D N] (G j) := fun j =>
    le_sup_left (a := MeasurableSpace.comap (Prod.snd : Marked → S10.Wall) inferInstance) _
      ⟨_, measurableSet_sub_sw t (bounded_nbh hs.bounded j).isCompact_closure, rfl⟩
  refine ⟨_, @measurable_assemble Marked (sideExt t D N) D h hm G hG, ?_⟩
  have h2' : ∀ᵐ y ∂Λ, ∀ c j, ∀ T, IsRealLift y.1.1 T →
      Tendsto (fun k => T (ψ c j k)) atTop (𝓝 (T (φ c) - P.map T (φ c))) :=
    ae_all_iff.2 fun c => ae_all_iff.2 fun j => hf _ (h2 c j)
  filter_upwards [h2', hv, hN, hf _ P.harmonic] with y a1 a2 a3 a4 hD
  have key : (pairJInv D fun c => limsup (fun j => if y ∈ G j then
      limsup (fun k => h c j k y) atTop else 0) atTop) = restrictField D (N y - P.map (N y)) := by
    rw [← LQGMetric.pairJInv_pairJ (U := D) (restrictField D (N y - P.map (N y)))]
    congr 1
    funext c
    show _ = restrictField D (N y - P.map (N y)) (comb D c)
    rw [Lib.N2_3R.restrictField_apply le_top]
    show _ = N y (φ c) - P.map (N y) (φ c)
    refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_nbh hs.bounded (sideWindow y.2 t).isOpen hD] with j hj
    have hjG : y ∈ G j := by
      show closure _ ⊆ points (sw t y.2)
      rw [sw_eq a2]; exact hj
    rw [ite_eq_left hjG]
    refine (Tendsto.limsup_eq ((a1 c j _ a3).congr fun k => ?_)).symm
    show _ = if _ then _ else _
    rw [ite_eq_left ⟨((h1 c j k).2.trans subset_closure).trans hj, (h1 c j k).1⟩]
  refine ⟨key, ?_⟩
  rw [key]
  obtain ⟨k, hk, hG'⟩ := lift_sub P a3
  have e : N y - P.map (N y) = shift (y.1.1.rep - P.map y.1.1.rep) (k * commonPeriod) := by
    rw [hG', hk]
    refine Lib.N25_2Pin.fld_ext fun φ => ?_
    show shift y.1.1.rep _ φ - P.map y.1.1.rep φ = _
    rw [Lib.N25_2Pin.shift_apply, Lib.N25_2Pin.shift_apply]
    show _ = (y.1.1.rep φ - P.map y.1.1.rep φ) + _
    ring
  rw [e]
  exact harmonic_shift a4 _

end CriticalFK.P1305
