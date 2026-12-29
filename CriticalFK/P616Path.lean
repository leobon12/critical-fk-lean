import CriticalFK.P616Last
import MoT.S09B1A
import MoT.S04B1K

/-! P616: the paths go to infinity; Brownian scaling of the deficit; the rise of the radial part near the circle is small against the height. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise
namespace CriticalFK.P616
open CriticalFK.S49 MoT

/-- The law of the pairs of paths. -/
def pathLaw : Measure Paths := S01.vectorWiener.prod S01.vectorWiener
instance : IsProbabilityMeasure pathLaw := by unfold pathLaw; infer_instance

theorem deficit_zero (w : Paths) (h : ∀ i, w.1 i 0 = 0) : deficit w 0 = 0 := by
  simp [deficit, S01.radialDeficit, condPos, h]

theorem deficit_cont {w : Paths} (h1 : ∀ i, w.1 i 0 = 0) (h2 : ∀ i, w.2 i 0 = 0) : Continuous (deficit w) := by
  have c : ∀ b : S01.VectorPath, Continuous (condPos 1 0 b) := fun b => MoT.continuous_condPos 1 0 b
  refine Continuous.if_le ((c _).comp continuous_real_toNNReal) ((c _).comp (continuous_real_toNNReal.comp continuous_neg))
    continuous_const continuous_id fun t ht => ?_
  obtain rfl : t = 0 := ht.symm
  simp [condPos, h1, h2]

theorem ae_start : ∀ᵐ w ∂S01.vectorWiener, ∀ i, w i 0 = 0 := by
  refine ae_all_iff.2 fun i => ?_
  have h : ∀ᵐ b ∂wiener, b 0 = 0 := by
    rw [S04L1.wiener_eq]; exact S04L1.ae_wiener_zero
  exact (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae h

theorem ae_up : ∀ᵐ w ∂pathLaw, Up w := by
  have h := S04B1.ae_tendsto_condPos (v := 1) (d := 0) (fun m hm => S09B1.lastPassage one_pos le_rfl m hm) one_pos
  have h' : ∀ᵐ b ∂S01.vectorWiener, Tendsto (condPos 1 0 b) atTop atTop := by
    unfold S01.vectorWiener; exact h
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ae_start, measurePreserving_snd.quasiMeasurePreserving.ae ae_start,
    measurePreserving_fst.quasiMeasurePreserving.ae h'] with w h1 h2 h3
  refine ⟨deficit_cont h1 h2, deficit_zero w h1, ?_⟩
  refine (h3.comp tendsto_real_toNNReal_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [deficit, S01.radialDeficit, ht]

/-! ### Scaling -/

def sclP (c : ℝ≥0) (b : HalfPath) : HalfPath := ⟨fun u => (c : ℝ) * b (u / c ^ 2), by fun_prop⟩

theorem sclP_law {c : ℝ≥0} (hc : 0 < c) : MeasurePreserving (sclP c) wiener wiener := by
  have hc2 : (c ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hc.ne')
  rw [S04L1.wiener_eq]
  obtain ⟨h1, h2⟩ := S04B1.map_toPath_eq_wiener (S04L1.isPreBrownianReal_wiener.smul hc2)
    (fun t => (S04L1.measurable_eval _).const_mul _) (F := sclP c) fun w t => by
      have e : (Real.sqrt ((c ^ 2)⁻¹ : ℝ≥0))⁻¹ = c := by
        rw [NNReal.coe_inv, NNReal.coe_pow, Real.sqrt_inv, inv_inv, Real.sqrt_sq (NNReal.coe_nonneg c)]
      simp only [sclP, ContinuousMap.coe_mk, e, div_eq_inv_mul]
  exact ⟨h1, h2.trans S04L1.wiener_eq'⟩

def sclW (c : ℝ≥0) (w : Paths) : Paths := (fun i => sclP c (w.1 i), fun i => sclP c (w.2 i))

theorem sclW_law {c : ℝ≥0} (hc : 0 < c) : MeasurePreserving (sclW c) pathLaw pathLaw :=
  (measurePreserving_pi _ _ fun _ => sclP_law hc).prod (measurePreserving_pi _ _ fun _ => sclP_law hc)

theorem condPos_scl (c : ℝ≥0) (b : S01.VectorPath) (t : ℝ≥0) :
    condPos 1 0 (fun i => sclP c (b i)) t = c * condPos 1 0 b (t / c ^ 2) := by
  have h : ∀ x y z : ℝ, √((c * x) ^ 2 + (c * y) ^ 2 + (c * z) ^ 2) = c * √(x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
    rw [show (c * x) ^ 2 + (c * y) ^ 2 + (c * z) ^ 2 = (c : ℝ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg c)]
  simp only [condPos, sclP, ContinuousMap.coe_mk, Real.sqrt_one, one_mul, zero_mul, add_zero]
  exact h _ _ _

theorem deficit_scl {c : ℝ≥0} (hc : 0 < c) (w : Paths) (t : ℝ) : deficit (sclW c w) t = c * deficit w (t / (c : ℝ) ^ 2) := by
  have hp : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  have e : ∀ s : ℝ, (s / (c : ℝ) ^ 2).toNNReal = s.toNNReal / c ^ 2 := fun s => by
    rw [Real.toNNReal_div' hp.le, Real.toNNReal_pow (NNReal.coe_nonneg c), Real.toNNReal_coe]
  unfold deficit S01.radialDeficit
  by_cases h : 0 ≤ t
  · rw [if_pos h, if_pos (div_nonneg h hp.le), e]; exact condPos_scl c _ _
  · rw [if_neg h, if_neg (by rw [not_le] at h ⊢; exact div_neg_of_neg_of_pos h hp), ← neg_div, e]; exact condPos_scl c _ _

theorem lastTime_scl {c : ℝ≥0} (hc : 0 < c) (w : Paths) : lastTime (sclW c w) c = (c : ℝ) ^ 2 * lastTime w 1 := by
  have hp : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  have hc' : (0 : ℝ) < c := hc
  have e : {t | 0 ≤ t ∧ deficit (sclW c w) t ≤ c} = (c : ℝ) ^ 2 • {t | 0 ≤ t ∧ deficit w t ≤ 1} := by
    ext t
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hp.ne', smul_eq_mul, ← div_eq_inv_mul]
    simp only [mem_setOf_eq, deficit_scl hc]
    rw [le_div_iff₀ hp, zero_mul, mul_le_iff_le_one_right hc']
  unfold lastTime
  rw [e, Real.sSup_smul_of_nonneg hp.le, smul_eq_mul]

/-! ### The rise near the circle -/

/-- On the first unit of `log|u|` the radial part stays below half of its maximum. -/
def Low (w : Paths) (M : ℝ) : Prop := ∀ s ∈ Icc (0 : ℝ) 1, M - deficit w (lastTime w M - s) ≤ M / 2

theorem low_scl {c : ℝ≥0} (hc : 0 < c) (w : Paths) :
    Low (sclW c w) c ↔ ∀ s ∈ Icc (0 : ℝ) 1, 1 - deficit w (lastTime w 1 - s / (c : ℝ) ^ 2) ≤ 1 / 2 := by
  have hp : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  have hc' : (0 : ℝ) < c := hc
  refine forall₂_congr fun s _ => ?_
  rw [deficit_scl hc, lastTime_scl hc, sub_div, mul_div_cancel_left₀ _ hp.ne']
  constructor <;> intro h <;> nlinarith

theorem Up.eq_one {w : Paths} (h : Up w) {M : ℝ} (hM : 0 ≤ M) : deficit w (lastTime w M) = M := by
  refine le_antisymm (h.mem hM).2 ?_
  have ht : Tendsto (deficit w) (𝓝[>] lastTime w M) (𝓝 (deficit w (lastTime w M))) := h.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht => (h.after hM ht).le)

end CriticalFK.P616
