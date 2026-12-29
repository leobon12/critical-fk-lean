import CriticalFK.P50FieldBasics

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S03S2
open scoped ENNReal NNReal Classical

namespace CriticalFK.P50
open S01

theorem shift_apply {U : Window} (h : Fld U) (c : ℝ) (φ : Test U) :
    shift h c φ = h φ + c * ∫ z : ℂ, φ z := by
  change h φ + regular U (fun _ => c) φ = _
  rw [reg_apply (loc_cont continuousOn_const), integral_const_mul]

theorem pin_shift {U : Window} (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (h : Fld U) (c : ℝ) : pin ρ (shift h c) = pin ρ h := by
  apply fext
  intro φ
  simp only [pin, shift_apply, hρ]
  ring

theorem restrict_shift {U V : Window} (hVU : V ≤ U) (h : Fld U) (c : ℝ) :
    restrictField V (shift h c) = shift (restrictField V h) c := by
  unfold shift
  rw [rest_add hVU, rest_reg hVU (loc_cont continuousOn_const)]

theorem measurable_pin {U : Window} (ρ : Test U) : Measurable (pin ρ) :=
  Lib.N25_2.measurable_shiftMap.comp
    (measurable_id.prodMk (LQGMetric.measurable_distOn_apply ρ).neg)

theorem measurable_pin_restrict {U V : Window} (hVU : V ≤ U) (ρ : Test V) :
    Measurable (fun h : Fld U => pin ρ (restrictField V h)) :=
  (measurable_pin ρ).comp (Lib.N2_3R.measurable_restrictField hVU)

theorem measurable_jointPin {U : Window} {m : ℕ} (V : Fin m → Window)
    (ρ : ∀ j, Test (V j)) (hV : ∀ j, V j ≤ U) :
    Measurable (jointPin (U := U) V ρ) :=
  measurable_pi_iff.2 fun j => measurable_pin_restrict (hV j) (ρ j)

theorem jointPin_shift {U : Window} {m : ℕ} (V : Fin m → Window)
    (ρ : ∀ j, Test (V j)) (hV : ∀ j, V j ≤ U)
    (hρ : ∀ j, (∫ z : ℂ, ρ j z) = 1) (h : Fld U) (c : ℝ) :
    jointPin V ρ (shift h c) = jointPin V ρ h := by
  funext j
  exact (congrArg (pin (ρ j)) (restrict_shift (hV j) h c)).trans
    (pin_shift (ρ j) (hρ j) _ c)

theorem jointPin_rest {U : Window} {m : ℕ} (V : Fin m → Window)
    (ρ : ∀ j, Test (V j)) (hV : ∀ j, V j ≤ U) (h : PlaneField) :
    jointPin V ρ (restrictField U h) = jointPin V ρ h := by
  funext j
  exact congrArg (pin (ρ j)) (rest_rest (hV j) le_top h)

theorem slab_le_deleted (u v : ℝ) : slabWindow u v ≤ deletedPlane := by
  intro z hz
  exact (mem_deleted z).2 (interior_subset hz).1

theorem slab_log_bound (u v : ℝ) (z : ℂ) (hz : z ∈ points (slabWindow u v)) :
    Real.log ‖z‖ ∈ Icc (-(|u| + |v|)) (|u| + |v|) := by
  have ht := (interior_subset hz).2
  constructor
  · linarith [ht.1, neg_le_abs u, abs_nonneg v]
  · linarith [ht.2, le_abs_self v, abs_nonneg u]

theorem compact_log_bound {m : ℕ} (V : Fin m → Window)
    (hK : ∀ j, IsCompact (closure (points (V j))))
    (hU : ∀ j, closure (points (V j)) ⊆ points deletedPlane) :
    ∃ T ≥ 0, ∀ j z, z ∈ points (V j) → Real.log ‖z‖ ∈ Icc (-T) T := by
  have hc (j : Fin m) : ContinuousOn (fun z : ℂ => Real.log ‖z‖)
      (closure (points (V j))) :=
    continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.mpr
      ((mem_deleted z).1 (hU j hz))
  choose C hC using fun j => (hK j).exists_bound_of_continuousOn (hc j)
  refine ⟨∑ j, max (C j) 0, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro j z hz
  apply abs_le.mp
  have hb : |Real.log ‖z‖| ≤ C j := by
    simpa only [Real.norm_eq_abs] using hC j z (subset_closure hz)
  exact hb.trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun i _ => le_max_right (C i) 0) (Finset.mem_univ j)))

theorem jointPin_fieldOf_local {m : ℕ} (V : Fin m → Window)
    (ρ : ∀ j, Test (V j)) (hV : ∀ j, V j ≤ deletedPlane) {T : ℝ}
    (hT : ∀ j z, z ∈ points (V j) → Real.log ‖z‖ ∈ Icc (-T) T)
    {X X' : C(ℝ, ℝ)} (hX : ∀ t ∈ Icc (-T) T, X t = X' t) (Y : PlaneField) :
    jointPin V ρ (fieldOf X Y) = jointPin V ρ (fieldOf X' Y) := by
  funext j
  exact congrArg (pin (ρ j)) (fieldOf_local (hV j) (hT j) hX Y)

end CriticalFK.P50
