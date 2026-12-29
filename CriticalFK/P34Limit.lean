import CriticalFK.P34Grid
import CriticalFK.P34Horizon
import CriticalFK.P34Riemann
import CriticalFK.P34Cauchy

/-! The identity along dyadic grids passes to the limit: the Laplace transform of
the supremum of the symmetric Cauchy process, integrated over an exponential time. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P34

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : ℝ≥0 → Ω → ℝ}

def mesh (m : ℕ) : ℝ≥0 := 1 / 2 ^ m

lemma mesh_pos (m : ℕ) : 0 < mesh m := by unfold mesh; positivity

lemma mesh_mem (k m : ℕ) : (k : ℝ≥0) * mesh m ∈ dy :=
  mem_iUnion.2 ⟨m, k, by simp [mesh, div_eq_mul_inv]⟩

lemma tendsto_mesh : Tendsto (fun m => (mesh m : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine h.congr fun m => ?_
  simp [mesh]

omit [MeasurableSpace Ω] in
/-- The grid maxima converge to the dyadic supremum. -/
lemma grid_tendsto (hc : ∀ ω, IsCadlag fun t => Y t ω) (h0 : ∀ ω, Y 0 ω = 0) (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun m => gridMax Y (mesh m) ⌊(t : ℝ) / mesh m⌋₊ ω) atTop
      (𝓝 (dsup (fun s => Y s ω) t)) := by
  have key (m k : ℕ) : k ≤ ⌊(t : ℝ) / mesh m⌋₊ ↔ (k : ℝ≥0) * mesh m ≤ t := by
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (NNReal.coe_pos.2 (mesh_pos m))]
    exact_mod_cast Iff.rfl
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun m => ?_⟩
  · obtain ⟨⟨q, hq, hqt⟩, hbq⟩ := exists_lt_of_lt_ciSup hb
    obtain ⟨n, j, hj⟩ := mem_iUnion.1 hq
    filter_upwards [eventually_ge_atTop n] with m hm
    have e : ((j * 2 ^ (m - n) : ℕ) : ℝ≥0) * mesh m = q := by
      have h2 : (2 : ℝ≥0) ^ m = 2 ^ n * 2 ^ (m - n) := by rw [← pow_add, Nat.add_sub_cancel' hm]
      rw [← hj, mesh, h2]; push_cast; field_simp
    refine lt_of_lt_of_le hbq ?_
    have := le_gridMax (Y := Y) h0 (mesh m) (k := j * 2 ^ (m - n)) ((key m _).2 (by rw [e]; exact hqt)) ω
    rw [e] at this
    exact this
  · refine lt_of_le_of_lt ((gridMax_le_iff h0 _ _ _ _).2 fun k hk => ?_) hb
    exact le_dsup (hc ω) (mesh_mem k m) ((key m k).1 hk)

/-- `E exp(-a sup_{[0,t]} Y)`. -/
def Flap (Y : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) (a : ℝ) (t : ℝ≥0) : ℝ :=
  ∫ ω, Real.exp (-a * S22.pathSupremum (fun s => Y s ω) t) ∂μ

omit [MeasurableSpace Ω] in
lemma exp_le_one {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) : ‖Real.exp (-a * y)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith

lemma integrable_expsup (hm : ∀ t, Measurable (Y t)) (hc : ∀ ω, IsCadlag fun t => Y t ω)
    (h0 : ∀ ω, Y 0 ω = 0) {a : ℝ} (ha : 0 ≤ a) (t : ℝ≥0) :
    Integrable (fun ω => Real.exp (-a * S22.pathSupremum (fun s => Y s ω) t)) μ :=
  Integrable.of_bound (C := 1)
    (Real.measurable_exp.comp ((measurable_sup hm hc t).const_mul _)).aestronglyMeasurable
    (ae_of_all _ fun ω => exp_le_one ha (sup_nonneg (hc ω) (h0 ω) t))

lemma dsup_nonneg {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (h0 : x 0 = 0) (t : ℝ≥0) : 0 ≤ dsup x t :=
  h0 ▸ le_dsup hx zero_mem_dy zero_le

lemma integral_mem {f : Ω → ℝ} (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, ‖f ω‖ ≤ 1) :
    0 ≤ ∫ ω, f ω ∂μ ∧ |∫ ω, f ω ∂μ| ≤ 1 := by
  refine ⟨integral_nonneg h0, ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (f := f) (ae_of_all _ h1)
  simpa using this

lemma Flap_anti (hm : ∀ t, Measurable (Y t)) (hc : ∀ ω, IsCadlag fun t => Y t ω)
    (h0 : ∀ ω, Y 0 ω = 0) {a : ℝ} (ha : 0 ≤ a) : Antitone (Flap Y μ a) := fun s t h =>
  integral_mono (integrable_expsup hm hc h0 ha t) (integrable_expsup hm hc h0 ha s) fun ω =>
    Real.exp_le_exp.2 (by have := sup_mono (hc ω) h; nlinarith)

/-- **The transform of the supremum over an exponential horizon**, `b = a c`. -/
theorem sup_laplace (hm : ∀ t, Measurable (Y t)) (hc : ∀ ω, IsCadlag fun t => Y t ω)
    (h0 : ∀ ω, Y 0 ω = 0) (hY : MoT.Lev.IsLevy Y μ) {c : ℝ≥0} (hcp : 0 < c)
    (hlaw : ∀ t, μ.map (Y t) = cauchyMeasure 0 (c * t)) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Flap Y μ a t.toNNReal =
      Real.exp (-∫ t in Ioi (0 : ℝ), psi (a * c) t) := by
  have hb : 0 < a * c := by positivity
  let L : ℕ → ℕ → ℝ := fun m n => ∫ ω, Real.exp (-a * gridMax Y (mesh m) n ω) ∂μ
  have hL (m n : ℕ) : |L m n| ≤ 1 :=
    (integral_mem (fun ω => (Real.exp_pos _).le)
      fun ω => exp_le_one ha.le (gridMax_nonneg _ _ _)).2
  let G : ℝ → ℝ := fun t => ∫ ω, Real.exp (-a * dsup (fun s => Y s ω) t.toNNReal) ∂μ
  have hmd (t : ℝ≥0) : Measurable fun ω => dsup (fun s => Y s ω) t :=
    (measurable_dsup t).comp (Measurable.of_eval fun s => hm s)
  have hid (t : ℝ≥0) : Integrable (fun ω => Real.exp (-a * dsup (fun s => Y s ω) t)) μ :=
    Integrable.of_bound (C := 1)
      (Real.measurable_exp.comp ((hmd t).const_mul _)).aestronglyMeasurable
      (ae_of_all _ fun ω => exp_le_one ha.le (dsup_nonneg (hc ω) (h0 ω) t))
  -- the left side at mesh `m`
  have hleft (m : ℕ) : (1 - Real.exp (-(mesh m : ℝ))) * ∑' n, L m n * Real.exp (-(mesh m : ℝ)) ^ n =
      ∫ t in Ioi 0, Real.exp (-t) * L m ⌊t / mesh m⌋₊ :=
    geometric_integral (L m) (hL m) (NNReal.coe_pos.2 (mesh_pos m))
  have hlim (t : ℝ) (ht : 0 < t) : Tendsto (fun m => L m ⌊t / mesh m⌋₊) atTop (𝓝 (G t)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => (Real.measurable_exp.comp
        ((measurable_gridMax hm _ _).const_mul _)).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun ω => exp_le_one ha.le (gridMax_nonneg _ _ _))
      (ae_of_all _ fun ω => ?_)
    have := grid_tendsto hc h0 t.toNNReal ω
    rw [Real.coe_toNNReal t ht.le] at this
    exact (Real.continuous_exp.tendsto _).comp (this.const_mul _)
  have hl : Tendsto (fun m => ∫ t in Ioi 0, Real.exp (-t) * L m ⌊t / mesh m⌋₊) atTop
      (𝓝 (∫ t in Ioi 0, Real.exp (-t) * G t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => Real.exp (-t)) (fun m => ?_)
      (by simpa [IntegrableOn] using integrableOn_exp_neg_Ioi 0)
      (fun m => ae_of_all _ fun t => ?_) ?_
    · have : Measurable fun t : ℝ => L m ⌊t / mesh m⌋₊ :=
        (measurable_from_nat (f := L m)).comp (Nat.measurable_floor.comp (measurable_id.div_const _))
      exact ((by fun_prop : Measurable fun t : ℝ => Real.exp (-t)).mul this).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hL _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hlim t ht).const_mul _
  -- the right side at mesh `m`
  have hright (m : ℕ) : (1 - Real.exp (-(mesh m : ℝ))) *
      ∑' n, L m n * Real.exp (-(mesh m : ℝ)) ^ n =
      Real.exp (-∑' k : ℕ, (mesh m : ℝ) * psi (a * c) (((k + 1 : ℕ) : ℝ) * mesh m)) := by
    have hpos : (0 : ℝ) < mesh m := NNReal.coe_pos.2 (mesh_pos m)
    rw [grid_laplace hm h0 hY (mesh m) ha.le (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))]
    congr 2
    refine tsum_congr fun k => ?_
    rw [hlaw, cauchy_kernel_integral, psi, ← Real.exp_nat_mul]
    have e1 : a * ((c * (((k + 1 : ℕ) : ℝ≥0) * mesh m) : ℝ≥0) : ℝ) =
        a * c * (((k + 1 : ℕ) : ℝ) * mesh m) := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : ℝ) * -(mesh m : ℝ) = -(((k + 1 : ℕ) : ℝ) * mesh m) := by ring
    rw [e1, e2]
    push_cast
    field_simp
  have hr := ((Real.continuous_exp.tendsto _).comp (riemann_tendsto (psi_anti hb)
    (psi_integrable hb) (fun t ht => psi_nonneg hb.le ht)
    (fun m => NNReal.coe_pos.2 (mesh_pos m)) tendsto_mesh).2.neg)
  have huniq : ∫ t in Ioi 0, Real.exp (-t) * G t =
      Real.exp (-∫ t in Ioi (0 : ℝ), psi (a * c) t) :=
    tendsto_nhds_unique hl (hr.congr fun m => by
      rw [Function.comp, ← hleft, hright])
  rw [← huniq]
  refine integral_congr_ae ?_
  have hae := ae_eq_of_squeeze (F := fun t : ℝ => Flap Y μ a t.toNNReal) (G := G)
    (fun s t h => Flap_anti hm hc h0 ha.le (Real.toNNReal_le_toNNReal h))
    (fun t _ => integral_mono (integrable_expsup hm hc h0 ha.le _) (hid _) fun ω =>
      Real.exp_le_exp.2 (by have := dsup_le_sup (hc ω) t.toNNReal; nlinarith))
    (fun s t hs h => integral_mono (hid _) (integrable_expsup hm hc h0 ha.le _) fun ω =>
      Real.exp_le_exp.2 (by
        have := sup_le_dsup (hc ω) ((Real.toNNReal_lt_toNNReal_iff (hs.trans_lt h)).2 h)
        nlinarith))
  filter_upwards [hae] with t ht
  rw [ht]

end CriticalFK.P34
