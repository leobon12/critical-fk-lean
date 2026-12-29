import CriticalFK.P1349Local
import CriticalFK.P1349Fresh
import CriticalFK.P1247Plan

/-! P1349: **the exterior readout of one system** (`P1247.Gap4`). One experiment `H` for the cell. Its
marked lift is shifted to the lift `Kst` which has the prescribed height at the cell. The event is
fresh for `Kst` in all directions in `D`; it is cut by the integer part of one value of `Kst` off the
closure of `D`. The conditional probabilities given the field do not see the directions in `D`, so by
`exists_local` they are read off the closure of `D`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1349
open S10 P801 P1018 P1065 P1207 P1208 P1180 IGBlueprint.Lib

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel

variable {σ : Measure WallSample} {r : Side} {b : ST3.Sphere} {D : Window}

/-- The number of periods from the marked lift to the lift of height `e`. -/
def num (H : Half σ r) (e : ℝ) (x : WallSample) : ℤ :=
  round ((e - (H.wall x).datum r) / commonPeriod)

/-- The lift of height `e`. -/
def Kst (H : Half σ r) (e : ℝ) (x : WallSample) : PlaneField :=
  shift (H.K x) ((num H e x : ℝ) * commonPeriod)

/-- The event. -/
def Ev (H : Half σ r) (b : ST3.Sphere) (D : Window) (child : Bool) (e : ℝ) : Set WallSample :=
  (away H b ∩ holdsEv H D child) ∩
    {x | (H.wall x).datum r + (num H e x : ℝ) * commonPeriod = e}

theorem num_meas (H : Half σ r) (e : ℝ) :
    Measurable[H.𝓑] fun x => (num H e x : ℝ) * commonPeriod := by
  have h1 : Measurable fun W : S10.Wall =>
      ((round ((e - W.datum r) / commonPeriod) : ℤ) : ℝ) * commonPeriod := by
    simp only [round_eq]
    exact ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      ((((measurable_const.sub (P206.measurable_datum r)).div_const _).add_const _).floor)).mul_const _
  exact h1.comp H.mwall

theorem Ev_meas (H : Half σ r) (hD : Bornology.IsBounded (points D)) (child : Bool) (e : ℝ) :
    MeasurableSet[recd H child] (Ev H b D child e) := by
  have h1 : MeasurableSet[recd H child] (away H b) := le_recd H child _ (away_meas H b)
  have h2 : MeasurableSet[H.𝓑] {x | (H.wall x).datum r + (num H e x : ℝ) * commonPeriod = e} := by
    have h3 : Measurable[H.𝓑] fun x => (H.wall x).datum r + (num H e x : ℝ) * commonPeriod :=
      ((P206.measurable_datum r).comp H.mwall).add (num_meas H e)
    exact h3 (measurableSet_singleton e)
  exact @MeasurableSet.inter _ (recd H child) _ _
    (@MeasurableSet.inter _ (recd H child) _ _ h1 (holds_meas H hD child)) (le_recd H child _ h2)

theorem measurable_shift' : Measurable fun p : PlaneField × ℝ => shift p.1 p.2 := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp only [N21_2.shift_apply]
  exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_fst).add
    (measurable_snd.mul_const _)

theorem Kst_meas (H : Half σ r) (e : ℝ) : Measurable (Kst H e) :=
  measurable_shift'.comp (H.mK.prodMk ((num_meas H e).mono (leB H) le_rfl))

theorem Kst_lift (H : Half σ r) (e : ℝ) (x : WallSample) : IsRealLift x.1 (Kst H e x) :=
  (N21_2.reduce_eq_iff.2 ⟨num H e x, rfl⟩ : reduceField commonPeriod (H.K x) = _).symm.trans (H.lift x)

theorem Kst_fresh [IsProbabilityMeasure σ] (h : RootLaw b σ) (H : Half σ r)
    (hD : Bornology.IsBounded (points D)) (child : Bool) (e : ℝ) {θ : Dir}
    (hθ : tsupport θ.1 ⊆ points D) :
    Fresh σ (Kst H e) θ ((Ev H b D child e).indicator fun _ => 1) :=
  fresh_shift (𝒮 := recd H child) (recd_le H child) H.mK ((num_meas H e).mono (le_recd H child) le_rfl)
    (Ev_meas H hD child e) fun _ h1 h2 =>
      half_fresh h H child hθ h2 fun _ hx => (h1 hx).1

/-- Two lifts of one field with the same integer part at a test of mass one agree. -/
theorem lift_eq {J : AuxiliaryField} {K K' : PlaneField} (hK : IsRealLift J K) (hK' : IsRealLift J K')
    {φ : PlaneTest} (hφ : mass φ = 1)
    (h : ⌊K φ / commonPeriod⌋ = ⌊K' φ / commonPeriod⌋) : K = K' := by
  obtain ⟨m, rfl⟩ := lifts_shift hK hK'
  have h1 : (shift K ((m : ℝ) * commonPeriod)) φ / commonPeriod = K φ / commonPeriod + m := by
    rw [N21_2.shift_apply, hφ, mul_one, add_div, mul_div_cancel_right₀ _ commonPeriod_pos.ne']
  rw [h1, Int.floor_add_intCast] at h
  have h2 : m = 0 := by omega
  subst h2
  refine DFunLike.ext _ _ fun ψ => ?_
  rw [N21_2.shift_apply]; simp

/-- The integer part of the value at `φ`. -/
def part (φ : PlaneTest) (K : PlaneField) : ℤ := ⌊K φ / commonPeriod⌋

theorem part_meas (φ : PlaneTest) : Measurable (part φ) :=
  ((LQGMetric.measurable_distOn_apply φ).div_const _).floor

/-- The event with one integer part. -/
def Cut (H : Half σ r) (b : ST3.Sphere) (D : Window) (child : Bool) (e : ℝ) (φ : PlaneTest)
    (m : ℤ) : Set WallSample := Ev H b D child e ∩ {x | part φ (Kst H e x) = m}

theorem Cut_meas (H : Half σ r) (hD : Bornology.IsBounded (points D)) (child : Bool) (e : ℝ)
    (φ : PlaneTest) (m : ℤ) : MeasurableSet (Cut H b D child e φ m) :=
  (recd_le H child _ (Ev_meas H hD child e)).inter
    (((part_meas φ).comp (Kst_meas H e)) (measurableSet_singleton m))

/-- The conditional probabilities given the field are read off the closure of `D`. -/
theorem cut_local [IsProbabilityMeasure σ] (h : RootLaw b σ) (H : Half σ r) (hs : StableWindow D)
    (child : Bool) (e : ℝ) {φ : PlaneTest} (hφ : tsupport φ ⊆ points (ext D)) (m : ℤ) :
    ∃ β : ModField (ext D) commonPeriod → ℂ, Measurable β ∧ ∀ᵐ J ∂auxiliaryLaw,
      (((σ.condKernel J).real (Prod.mk J ⁻¹' Cut H b D child e φ m) : ℝ) : ℂ) =
        β (J.part (ext D)) := by
  have hD := hs.bounded
  have hC := Cut_meas (b := b) H hD child e φ m
  have hbm : Measurable fun J : AuxiliaryField =>
      (((σ.condKernel J).real (Prod.mk J ⁻¹' Cut H b D child e φ m) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Kernel.measurable_kernel_prodMk_left hC).ennreal_toReal
  refine exists_local hs hbm (fun J => ?_) fun θ hθ => ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have h0 : ∫ z, φ z * θ.1 z = 0 := integral_eq_zero_of_ae (ae_of_all _ fun z => by
    show φ z * θ.1 z = 0
    by_cases hz : z ∈ tsupport φ
    · rw [image_eq_zero_of_notMem_tsupport fun h2 => hφ hz (subset_closure (hθ h2)), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
  have hE := recd_le H child _ (Ev_meas (b := b) H hD child e)
  have hB : MeasurableSet[MeasurableSpace.comap (fun x => Kst H e x φ) inferInstance]
      {x | part φ (Kst H e x) = m} := by
    have h1 : Measurable fun t : ℝ => ⌊t / commonPeriod⌋ := (measurable_id.div_const _).floor
    exact ⟨_, h1 (measurableSet_singleton m), rfl⟩
  have hf := (Kst_fresh h H hD child e hθ).restrict (Kst_meas H e)
    ((integrable_const (1 : ℂ)).indicator hE) h0 hB
  have e1 : {x | part φ (Kst H e x) = m}.indicator
      ((Ev H b D child e).indicator fun _ => (1 : ℂ)) =
      (Cut H b D child e φ m).indicator fun _ => 1 := by
    rw [indicator_indicator, inter_comm]; rfl
  rw [e1] at hf
  refine dirInv_bar commonPeriod_pos measurable_fst (ae_of_all _ fun x => (Kst_lift H e x).symm)
    h.field ((integrable_const (1 : ℂ)).indicator hC) hf hbm ?_
  have h2 := condExp_slice (μ := auxiliaryLaw) (κ := σ.condKernel) hC
  rw [disintegrated h.field] at h2
  filter_upwards [condExp_ind (𝒮 := MeasurableSpace.comap Prod.fst inferInstance) hC, h2]
    with x a1 a2
  rw [a1, a2]

/-- **One experiment.** -/
theorem half_exterior [IsProbabilityMeasure σ] (h : RootLaw b σ) (H : Half σ r)
    (hs : StableWindow D) (e : ℝ) (child : Bool) :
    ∃ (M : Set (PlaneField × WallSystem)) (w : PlaneField → ℝ≥0∞),
      MeasurableSet M ∧ Measurable w ∧
      (∀ᵐ x ∂σ, ∀ K, IsRealLift x.1 K → ((K, x.2) ∈ M ↔ x ∈ away H b ∧
        AngularTrace K (sideChart (H.wall x) r) e ∧ P1247.Holds x.2 (H.wall x) r D child)) ∧
      (∀ᵐ J ∂auxiliaryLaw, ∀ K, IsRealLift J K → σ.condKernel J {T | (K, T) ∈ M} = w K) ∧
      ∀ K K', P1247.SameOff D K K' → w K = w K' := by
  have hD := hs.bounded
  have hne : (points (ext D)).Nonempty := by
    by_contra h0
    have h1 : closure (points D) = univ := by
      rw [← compl_empty_iff]; exact not_nonempty_iff_eq_empty.1 h0
    exact noncompact_univ ℂ (h1 ▸ hD.isCompact_closure)
  obtain ⟨φ, hm, hφ⟩ := P209.exists_unit_test hne
  choose β hβ hβe using cut_local (b := b) h H hs child e hφ
  have hred : Measurable fun p : PlaneField × WallSystem =>
      ((reduceField commonPeriod p.1, p.2) : WallSample) :=
    ((N21_2Fin.measurable_reduce commonPeriod).comp measurable_fst).prodMk measurable_snd
  let M : Set (PlaneField × WallSystem) := {p | (reduceField commonPeriod p.1, p.2) ∈ Ev H b D child e ∧
    part φ (Kst H e (reduceField commonPeriod p.1, p.2)) = part φ p.1}
  have hE := recd_le H child _ (Ev_meas (b := b) H hD child e)
  have hM : MeasurableSet M := (hred hE).inter (measurableSet_eq_fun
    (((part_meas φ).comp (Kst_meas H e)).comp hred) ((part_meas φ).comp measurable_fst))
  let w : PlaneField → ℝ≥0∞ := fun K =>
    ENNReal.ofReal (β (part φ K) ((reduceField commonPeriod K : AuxiliaryField).part (ext D))).re
  have hw : Measurable w := by
    have h1 : Measurable fun p : ℤ × ModField (ext D) commonPeriod => β p.1 p.2 :=
      measurable_from_prod_countable_right fun m => hβ m
    exact (Complex.measurable_re.comp (h1.comp ((part_meas φ).prodMk
      ((measurable_partExt D).comp (N21_2Fin.measurable_reduce commonPeriod))))).ennreal_ofReal
  refine ⟨M, w, hM, hw, ?_, ?_, ?_⟩
  · filter_upwards [half_trace h H, holds_iff h H hD child, h.valid] with x a1 a2 a3 K hK
    have hK' : reduceField commonPeriod K = x.1 := hK
    have e0 : ((K, x.2) ∈ M) ↔ (x ∈ Ev H b D child e ∧ part φ (Kst H e x) = part φ K) := by
      show ((reduceField commonPeriod K, x.2) ∈ _ ∧ part φ (Kst H e (reduceField commonPeriod K, x.2)) = _) ↔ _
      rw [hK']
    rw [e0]
    constructor
    · rintro ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩
      have hv := P202.valid_of a3 (H.occurs x b1.1)
      have h1 : Kst H e x = K := lift_eq (Kst_lift H e x) hK hm b4
      refine ⟨b1, ?_, (a2 b1).1 b2⟩
      have h2 := P1247.trace_side hv (a1 b1) ((num H e x : ℝ) * commonPeriod)
      rw [show (H.wall x).datum r + (num H e x : ℝ) * commonPeriod = e from b3] at h2
      rw [← h1]; exact h2
    · rintro ⟨b1, b2, b3⟩
      have hv := P202.valid_of a3 (H.occurs x b1.1)
      obtain ⟨j, hj⟩ := lifts_shift (H.lift x) hK
      have h2 := P1247.trace_side hv (a1 b1) ((j : ℝ) * commonPeriod)
      rw [← hj] at h2
      have h3 : e = (H.wall x).datum r + (j : ℝ) * commonPeriod := P205.trace_unique b2 h2
      have h4 : num H e x = j := by
        unfold num
        rw [h3, add_sub_cancel_left, mul_div_cancel_right₀ _ commonPeriod_pos.ne', round_intCast]
      refine ⟨⟨⟨b1, (a2 b1).2 b3⟩, ?_⟩, ?_⟩
      · show (H.wall x).datum r + (num H e x : ℝ) * commonPeriod = e
        rw [h4, ← h3]
      · unfold Kst; rw [h4, ← hj]
  · filter_upwards [ae_all_iff.2 hβe] with J hJ K hK
    have hK' : reduceField commonPeriod K = J := hK
    have e1 : {T | (K, T) ∈ M} = Prod.mk J ⁻¹' Cut H b D child e φ (part φ K) := by
      ext T
      show ((reduceField commonPeriod K, T) ∈ _ ∧ part φ (Kst H e (reduceField commonPeriod K, T)) = _) ↔ _
      rw [hK']; rfl
    show _ = ENNReal.ofReal (β (part φ K) ((reduceField commonPeriod K : AuxiliaryField).part (ext D))).re
    rw [e1, hK', ← hJ (part φ K), Complex.ofReal_re, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · intro K K' hKK
    have h1 : part φ K = part φ K' := by
      unfold part
      rw [hKK φ (disjoint_left.2 fun z hz => hφ hz)]
    have h2 : (reduceField commonPeriod K : AuxiliaryField).part (ext D) =
        (reduceField commonPeriod K' : AuxiliaryField).part (ext D) := by
      have h3 := P206.localField_reduce (ext D) K
      have h4 := P206.localField_reduce (ext D) K'
      have h5 : restrictField (ext D) K = restrictField (ext D) K' := by
        refine N25_2Pin.fld_ext fun ψ => ?_
        rw [N2_3R.restrictField_apply le_top, N2_3R.restrictField_apply le_top]
        refine hKK _ (disjoint_left.2 fun z hz => ?_)
        have e2 : (asTest (⊤ : Window) ψ : ℂ → ℝ) = ψ :=
          N2_3.coe_asTest ψ (ψ.tsupport_subset.trans le_top)
        rw [e2] at hz
        exact ψ.tsupport_subset hz
      exact h3.trans ((congrArg _ h5).trans h4.symm)
    show ENNReal.ofReal _ = ENNReal.ofReal _
    rw [h1, h2]

/-- **The exterior readout of one system.** -/
theorem Gap4_of : CriticalFK.P1247.Gap4 := by
  intro b σ _ h r
  have hP := h.probability
  obtain ⟨H, hH⟩ := exists_half h r
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  refine ⟨fun n => away (H (f n)) b, fun n => (H (f n)).wall, ?_, ?_, fun n D hs _ e child =>
    half_exterior h (H (f n)) hs e child⟩
  · exact ae_of_all _ fun x n hx => ⟨(H (f n)).occurs x hx.1, hx.2⟩
  · filter_upwards [hH] with x hx V hV hb
    obtain ⟨i, h1, h2⟩ := hx V hV hb
    obtain ⟨n, rfl⟩ := hf i
    exact ⟨n, ⟨h1, by show b ∉ ((H (f n)).wall x).side r; rw [h2]; exact hb⟩, h2⟩

#print axioms Gap4_of

end CriticalFK.P1349
