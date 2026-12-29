import Mathlib

/-! P1388: projections to the lines of ℂ², the disk over the sphere, fields of vectors along a homotopy. -/

noncomputable section
open Set Filter Topology Complex
open scoped ComplexConjugate
namespace CriticalFK.P1388

abbrev E := ℂ × ℂ

/-- The entries of the projection. -/
def ga : OnePoint ℂ → ℂ
  | none => 0
  | some z => 1 / (1 + z * conj z)
def be : OnePoint ℂ → ℂ
  | none => 0
  | some z => z / (1 + z * conj z)

theorem den_eq (z : ℂ) : 1 + z * conj z = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

theorem den_ne (z : ℂ) : 1 + z * conj z ≠ 0 := by
  rw [den_eq]; exact_mod_cast (by positivity : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0)

theorem norm_den (z : ℂ) : ‖1 + z * conj z‖ = 1 + ‖z‖ ^ 2 := by
  rw [den_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem tendsto_small {f : ℂ → ℂ} (h : ∀ z, 0 < ‖z‖ → ‖f z‖ ≤ ‖z‖⁻¹) :
    Tendsto f (coclosedCompact ℂ) (𝓝 0) := by
  rw [coclosedCompact_eq_cocompact]
  refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℂ)))
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz using h z hz

theorem cont_ga : Continuous ga := by
  rw [OnePoint.continuous_iff]
  constructor
  · refine tendsto_small fun z h => ?_
    change ‖1 / (1 + z * conj z)‖ ≤ _
    rw [norm_div, norm_den, norm_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le h (by nlinarith [sq_nonneg (‖z‖ - 1)])
  · change Continuous fun z : ℂ => 1 / (1 + z * conj z)
    exact continuous_const.div (by fun_prop) den_ne

theorem cont_be : Continuous be := by
  rw [OnePoint.continuous_iff]
  constructor
  · refine tendsto_small fun z h => ?_
    change ‖z / (1 + z * conj z)‖ ≤ _
    rw [norm_div, norm_den, inv_eq_one_div, div_le_div_iff₀ (by positivity) h]
    nlinarith
  · change Continuous fun z : ℂ => z / (1 + z * conj z)
    exact continuous_id.div (by fun_prop) den_ne

/-- The projection of ℂ² to the line which belongs to a point of the sphere. -/
def proj (p : OnePoint ℂ) : E →L[ℂ] E :=
  (1 - ga p) • (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ) +
  be p • (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ) +
  conj (be p) • (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ) +
  ga p • (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem cont_proj : Continuous proj := by
  have h1 := cont_ga
  have h2 := cont_be
  have h3 : Continuous fun p => conj (be p) := Complex.continuous_conj.comp h2
  unfold proj
  exact ((((continuous_const.sub h1).smul continuous_const).add (h2.smul continuous_const)).add
    (h3.smul continuous_const)).add (h1.smul continuous_const)

theorem proj_apply (p : OnePoint ℂ) (v : E) :
    proj p v = ((1 - ga p) * v.1 + be p * v.2, conj (be p) * v.1 + ga p * v.2) := by
  simp [proj]

theorem proj_infty (v : E) : proj (OnePoint.infty) v = (v.1, 0) := by
  rw [proj_apply]
  change ((1 - 0) * v.1 + 0 * v.2, conj (0 : ℂ) * v.1 + 0 * v.2) = _
  simp

theorem proj_coe (z : ℂ) (v : E) : proj (z : OnePoint ℂ) v =
    (z * ((conj z * v.1 + v.2) / (1 + z * conj z)), (conj z * v.1 + v.2) / (1 + z * conj z)) := by
  rw [proj_apply]
  change ((1 - 1 / (1 + z * conj z)) * v.1 + z / (1 + z * conj z) * v.2,
    conj (z / (1 + z * conj z)) * v.1 + 1 / (1 + z * conj z) * v.2) = _
  have h := den_ne z
  have h' : conj (1 + z * conj z) = 1 + z * conj z := by simp [mul_comm]
  rw [map_div₀, h']
  ext <;> field_simp
  ring

theorem proj_idem (p : OnePoint ℂ) (v : E) : proj p (proj p v) = proj p v := by
  induction p using OnePoint.rec with
  | infty => simp [proj_infty]
  | coe z =>
    have h := den_ne z
    rw [proj_coe z (proj z v), proj_coe z v]
    generalize (conj z * v.1 + v.2) / (1 + z * conj z) = s
    have k : (conj z * (z * s) + s) / (1 + z * conj z) = s := by
      rw [div_eq_iff h]; ring
    dsimp only
    rw [k]

/-- The second coordinate over the disk. -/
def wt (z : ℂ) : ℝ := max (1 - ‖z‖) 0

theorem cont_wt : Continuous wt := by unfold wt; fun_prop

/-- The disk covers the sphere, the circle goes to ∞. -/
def cover (z : ℂ) : OnePoint ℂ := if ‖z‖ < 1 then ((z / (1 - ‖z‖ : ℝ) : ℂ) : OnePoint ℂ) else OnePoint.infty

theorem cover_in {z : ℂ} (h : ‖z‖ < 1) : cover z = ((z / (1 - ‖z‖ : ℝ) : ℂ) : OnePoint ℂ) := by simp only [cover, h, ite_true]
theorem cover_out {z : ℂ} (h : ¬ ‖z‖ < 1) : cover z = OnePoint.infty := by simp only [cover, h, ite_false]

theorem cont_cover : Continuous cover := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : ‖z‖ < 1
  · have h1 : ContinuousAt (fun z : ℂ => ((z / (1 - ‖z‖ : ℝ) : ℂ) : OnePoint ℂ)) z := by
      refine OnePoint.continuous_coe.continuousAt.comp ?_
      refine continuousAt_id.div (by fun_prop) ?_
      exact_mod_cast (sub_pos.2 hz).ne'
    refine h1.congr ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
    exact (cover_in hy).symm
  · rw [ContinuousAt, cover_out hz]
    intro V hV
    rw [OnePoint.nhds_infty_eq, mem_sup, coclosedCompact_eq_cocompact, mem_map, mem_pure] at hV
    obtain ⟨hV, hi⟩ := hV
    obtain ⟨R, hR⟩ := (Metric.closedBall_compl_subset_of_mem_cocompact hV (0 : ℂ))
    have hz' : max R 0 * (1 - ‖z‖) < ‖z‖ := by
      have : max R 0 * (1 - ‖z‖) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (by linarith)
      linarith
    have hc : Continuous fun y : ℂ => max R 0 * (1 - ‖y‖) := by fun_prop
    rw [mem_map]
    filter_upwards [(isOpen_lt hc continuous_norm).mem_nhds hz'] with y hy
    change cover y ∈ V
    by_cases h : ‖y‖ < 1
    · rw [cover_in h]
      refine hR ?_
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (sub_pos.2 h).le, lt_div_iff₀ (sub_pos.2 h)]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_pos.2 h).le).trans_lt hy
    · rw [cover_out h]; exact hi

/-- A field of nonzero vectors on the lines of the map f, which turns once on the circle. -/
def Good (f : OnePoint ℂ → OnePoint ℂ) : Prop :=
  ∃ Φ : ℂ → E, Continuous Φ ∧ (∀ z, Φ z ≠ 0) ∧ (∀ z, proj (f (cover z)) (Φ z) = Φ z) ∧
    ∀ z, ‖z‖ = 1 → Φ z = z • Φ 1

theorem good_id : Good id := by
  refine ⟨fun z => (z, (wt z : ℂ)), by have := cont_wt; fun_prop, fun z h => ?_, fun z => ?_, fun z h => ?_⟩
  · have h1 : z = 0 := congrArg Prod.fst h
    have h2 : (wt z : ℂ) = 0 := congrArg Prod.snd h
    simp [h1, wt] at h2
  · change proj (cover z) _ = _
    by_cases h : ‖z‖ < 1
    · have hr : ((1 - ‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 h).ne'
      have hw : wt z = 1 - ‖z‖ := max_eq_left (sub_pos.2 h).le
      have hd := den_ne (z / (1 - ‖z‖ : ℝ))
      rw [cover_in h, proj_coe]
      dsimp only
      rw [hw]
      generalize ((1 - ‖z‖ : ℝ) : ℂ) = r at *
      have key : (conj (z / r) * z + r) / (1 + z / r * conj (z / r)) = r := by
        rw [div_eq_iff hd]; field_simp; ring
      rw [key]
      ext
      · exact div_mul_cancel₀ z hr
      · rfl
    · have hw : wt z = 0 := max_eq_right (by linarith)
      rw [cover_out h, proj_infty]; dsimp only; rw [hw]; simp
  · simp [wt, h]

/-- From one map to a near one. -/
theorem good_step {f g : OnePoint ℂ → OnePoint ℂ} (hg : Continuous g)
    (hd : ∀ p, ‖proj (g p) - proj (f p)‖ < 1) (h : Good f) : Good g := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  refine ⟨fun z => proj (g (cover z)) (Φ z), (cont_proj.comp (hg.comp cont_cover)).clm_apply h1,
    fun z hz => ?_, fun z => proj_idem _ _, fun z hz => ?_⟩
  · have e : (proj (g (cover z)) - proj (f (cover z))) (Φ z) = -Φ z := by
      have hz' : proj (g (cover z)) (Φ z) = 0 := hz
      rw [sub_apply, hz', h3, zero_sub]
    have := (proj (g (cover z)) - proj (f (cover z))).le_opNorm (Φ z)
    rw [e, norm_neg] at this
    nlinarith [hd (cover z), norm_pos_iff.2 (h2 z)]
  · have a : cover z = cover 1 := by rw [cover_out (by simp [hz]), cover_out (by simp)]
    dsimp only
    rw [h4 z hz, a, map_smul]

end CriticalFK.P1388
