import CriticalFK.P283Weight
import CriticalFK.P98Limit
import CriticalFK.P99Raw
import CriticalFK.P97Whitney

/-! P283: the measures of the shapes on the compact disk: local convergence along subsequences, for all drifts which converge. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P283
open CriticalFK.S04 (stripNoiseLaw StripNoise StripField compactify stripBoundary uncayley drift)
open CriticalFK.P98

/-- The disk without the two marks. -/
def D : Set ℂ := {-1, 1}ᶜ
theorem isOpen_D : IsOpen D := (Set.toFinite _).isClosed.isOpen_compl

/-- The first coordinate of the strip, read on the disk. -/
def tau (z : ℂ) : ℝ := Real.log ‖uncayley z‖

theorem tau_compactify (z : ℂ) : tau (compactify z) = z.re := by
  by_cases h : Complex.exp z = -Complex.I
  · have h1 : compactify z = 0 := by
      unfold compactify S04.cayley
      rw [h, neg_add_cancel, div_zero]
    have h2 : Real.exp z.re = 1 := by rw [← Complex.norm_exp, h, norm_neg, Complex.norm_I]
    rw [tau, h1, uncayley, add_zero, sub_zero, mul_one, div_one, Complex.norm_I, Real.log_one, ← Real.log_exp z.re, h2, Real.log_one]
  · have hd : Complex.exp z + Complex.I ≠ 0 := fun h' => h (eq_neg_of_add_eq_zero_left h')
    have h1 : uncayley (compactify z) = Complex.exp z := QuantumZipper.CA.cayleyInv_cayley hd
    rw [tau, h1, Complex.norm_exp, Real.log_exp]

theorem tau_cont : ContinuousOn tau D := by
  have h1 : ∀ z ∈ D, (1 : ℂ) - z ≠ 0 := fun z hz h => hz (Or.inr (sub_eq_zero.1 h).symm)
  have h2 : ∀ z ∈ D, (1 : ℂ) + z ≠ 0 := fun z hz h => hz (Or.inl (eq_neg_of_add_eq_zero_right h))
  refine ContinuousOn.log (ContinuousOn.norm ?_) fun z hz => ?_
  · unfold uncayley
    exact (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).div (continuousOn_const.sub continuousOn_id) h1
  · rw [norm_ne_zero_iff]
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (h2 z hz)) (h1 z hz)

theorem measurable_tau : Measurable tau := by
  unfold tau uncayley
  exact Real.measurable_log.comp (Measurable.norm (by fun_prop))

/-- The area on the disk. -/
def dA (γ c : ℝ) (ω : StripNoise) : Measure ℂ := (arM γ c ω).map compactify
/-- The boundary length on the disk, initial units. -/
def dB (γ c : ℝ) (ω : StripNoise) : Measure ℂ := (leM γ c ω).map fun x => compactify (stripBoundary x)

theorem measurable_bdmap : Measurable fun x : ℝ => compactify (stripBoundary x) :=
  measurable_compactify.comp P90.measurable_stripBoundary

theorem map_weight {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞}
    (hg : Measurable g) (μ : Measure X) : (μ.withDensity fun x => g (f x)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs, setLIntegral_map hs hg hf]

theorem hat_lip2 (a c : ℝ) (b : TwoSided) (t : ℝ) : |hat 2 a b t - hat 2 c b t| ≤ |a - c| * |t| := by
  have key : ∀ x y s : ℝ, 0 ≤ s → √(x ^ 2 + s) ≤ √(y ^ 2 + s) + |x - y| := fun x y s hs => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : √(y ^ 2 + s) ^ 2 = y ^ 2 + s := Real.sq_sqrt (by positivity)
    have h2 : |y| ≤ √(y ^ 2 + s) := Real.abs_le_sqrt (by linarith)
    have h3 : |x - y| ^ 2 = (x - y) ^ 2 := sq_abs _
    have h4 : y * (x - y) ≤ |y| * |x - y| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg (x - y), mul_le_mul_of_nonneg_right h2 (abs_nonneg (x - y))]
  have key2 : ∀ (p : Fin 3 → MoT.HalfPath) (r : ℝ≥0), |condPos 2 a p r - condPos 2 c p r| ≤ |a - c| * r := fun p r => by
    have hs : 0 ≤ 2 * p 1 r ^ 2 + 2 * p 2 r ^ 2 := by positivity
    have e : (√2 * p 0 r + a * r) - (√2 * p 0 r + c * r) = (a - c) * r := by ring
    have h1 := key (√2 * p 0 r + a * r) (√2 * p 0 r + c * r) _ hs
    have h2 := key (√2 * p 0 r + c * r) (√2 * p 0 r + a * r) _ hs
    rw [abs_sub_comm, e] at h2
    rw [e] at h1
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg r)] at h1 h2
    unfold condPos
    simp only [add_assoc] at h1 h2 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e : ∀ x y : ℝ, |(-x) - (-y)| = |x - y| := fun x y => by rw [neg_sub_neg, abs_sub_comm]
  unfold hat
  split_ifs with ht
  · rw [e]
    simpa only [Real.coe_toNNReal _ ht, abs_of_nonneg ht] using key2 b.2.2 t.toNNReal
  · have ht' : 0 ≤ -t := by linarith
    rw [e]
    simpa only [Real.coe_toNNReal _ ht', abs_of_neg (lt_of_not_ge ht)] using key2 b.2.1 (-t).toNNReal

theorem measurable_wt (γ c d : ℝ) (b : TwoSided) : Measurable fun z : ℂ =>
    ENNReal.ofReal (Real.exp (γ * (hat 2 c b (tau z) - hat 2 d b (tau z)))) := by
  have h : ∀ a, Measurable fun z : ℂ => hat 2 a b (tau z) := fun a =>
    (measurable_hat 2 a).comp (measurable_const.prodMk measurable_tau)
  exact ((((h c).sub (h d)).const_mul γ).exp).ennreal_ofReal

theorem dA_ratio {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2 ∨ γ = 2) : ∀ᵐ ω ∂stripNoiseLaw, ∀ c d, dA γ c ω =
    (dA γ d ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ * (hat 2 c ω.1 (tau z) - hat 2 d ω.1 (tau z)))) := by
  filter_upwards [ar_ratio hγ] with ω h c d
  rw [dA, dA, h c d, ← map_weight measurable_compactify (measurable_wt γ c d ω.1)]
  simp only [tau_compactify]

theorem dB_ratio (hC : S04.U4_2_local_chaos) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2 ∨ γ = 2) : ∀ᵐ ω ∂stripNoiseLaw, ∀ c d, dB γ c ω =
    (dB γ d ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ / 2 * (hat 2 c ω.1 (tau z) - hat 2 d ω.1 (tau z)))) := by
  filter_upwards [le_ratio hC hγ] with ω h c d
  rw [dB, dB, h c d, ← map_weight measurable_bdmap (measurable_wt (γ / 2) c d ω.1)]
  simp only [tau_compactify, boundary_re]

theorem dB_drift : ∀ᵐ ω ∂stripNoiseLaw, ∀ γ, dB γ (drift γ) ω = (S04.stripLengthInitial γ (S04.stripShape γ ω)).map compactify := by
  filter_upwards [st_chart] with ω h γ
  have e : hl (drift γ) γ ω = hlf γ ω := by rw [← h]; rfl
  rw [len_map, Measure.map_map measurable_compactify P90.measurable_stripBoundary, dB, leM, e]
  rfl

theorem dA_drift (γ : ℝ) (ω : StripNoise) : dA γ (drift γ) ω = (S04.stripArea γ (S04.stripShape γ ω)).map compactify := rfl

theorem dA_off {γ c : ℝ} (hγ : γ ≤ 2) (ω : StripNoise) : dA γ c ω Dᶜ = 0 := by
  rw [dA, Measure.map_apply measurable_compactify isOpen_D.measurableSet.compl]
  refine measure_mono_null (fun z hz => ?_) (area_off γ (st c ω) hγ)
  by_contra hzs
  have h1 : compactify z ∈ ({-1, 1} : Set ℂ) := by simpa [D] using hz
  refine compactify_circle (not_not.1 hzs) ?_
  show ‖compactify z‖ = 1
  rcases h1 with h | h
  · rw [h]; simp
  · rw [mem_singleton_iff.1 h]; simp

theorem dB_off {γ c : ℝ} {ω : StripNoise} (H : EGood γ (hl c γ ω)) : dB γ c ω Dᶜ = 0 := by
  rw [dB, Measure.map_apply measurable_bdmap isOpen_D.measurableSet.compl]
  refine measure_mono_null (fun x hx => ?_) (initial_off H)
  by_contra h
  exact boundary_ends h (by simpa [D] using hx)

/-- The weight of a drift against the drift of the disk. -/
theorem weight_unif {b : TwoSided} {lam c d : ℕ → ℝ} {lam₀ c₀ d₀ : ℝ} (hl : Tendsto lam atTop (𝓝 lam₀))
    (hc : Tendsto c atTop (𝓝 c₀)) (hd : Tendsto d atTop (𝓝 d₀)) (hb : ∀ a, Continuous (hat 2 a b)) :
    ∀ K, IsCompact K → K ⊆ D → ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ K,
      |lam n * (hat 2 (c n) b (tau z) - hat 2 (d n) b (tau z)) - lam₀ * (hat 2 c₀ b (tau z) - hat 2 d₀ b (tau z))| < ε := by
  intro K hK hKD ε hε
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (tau_cont.mono hKD)
  have hG : ContinuousOn (fun z => hat 2 c₀ b (tau z) - hat 2 d₀ b (tau z)) K :=
    ((hb c₀).comp_continuousOn (tau_cont.mono hKD)).sub ((hb d₀).comp_continuousOn (tau_cont.mono hKD))
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn hG
  have h1 : Tendsto (fun n => |lam n| * (|c n - c₀| * |B| + |d n - d₀| * |B|) + |lam n - lam₀| * |B'|) atTop (𝓝 0) := by
    have a1 := ((hc.sub_const c₀).abs).mul_const |B|
    have a2 := ((hd.sub_const d₀).abs).mul_const |B|
    have a3 := ((hl.sub_const lam₀).abs).mul_const |B'|
    simpa using (hl.abs.mul (a1.add a2)).add a3
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn z hz
  refine lt_of_le_of_lt ?_ hn
  have ht : |tau z| ≤ |B| := (hB z hz).trans (le_abs_self B)
  have e1 := (hat_lip2 (c n) c₀ b (tau z)).trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  have e2 := (hat_lip2 (d n) d₀ b (tau z)).trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  have e3 : |hat 2 c₀ b (tau z) - hat 2 d₀ b (tau z)| ≤ |B'| := (hB' z hz).trans (le_abs_self B')
  have e : lam n * (hat 2 (c n) b (tau z) - hat 2 (d n) b (tau z)) - lam₀ * (hat 2 c₀ b (tau z) - hat 2 d₀ b (tau z)) =
      lam n * ((hat 2 (c n) b (tau z) - hat 2 c₀ b (tau z)) - (hat 2 (d n) b (tau z) - hat 2 d₀ b (tau z))) +
        (lam n - lam₀) * (hat 2 c₀ b (tau z) - hat 2 d₀ b (tau z)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  exact (abs_sub _ _).trans (add_le_add e1 e2)

/-- **Local convergence along a subsequence**, for any drifts which converge. -/
theorem disc_local (hC : S04.U4_2_local_chaos) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[<] 2)) (hs : ∀ n, S04.Subcritical (u n))
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) : ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂stripNoiseLaw,
      S03A2.Vg D (fun n => dA (u (ms n)) (c (ms n)) ω) (dA 2 c₀ ω) ∧
      S03A2.Vg D (fun n => dB (u (ms n)) (c (ms n)) ω) (dB 2 c₀ ω) := by
  have hU := U4_2_untilted_limit_of hC P97.U4_2_whitney_of
  obtain ⟨ms, hms, H⟩ := P99.subsequence hU hu hs
  refine ⟨ms, hms, ?_⟩
  have hsub : ∀ n, u n ∈ Ioo (0 : ℝ) 2 := fun n => P90.sub_mem (hs n)
  have hu2 : Tendsto (fun n => u (ms n)) atTop (𝓝 2) :=
    (hu.mono_right nhdsWithin_le_nhds).comp hms.tendsto_atTop
  have hc2 : Tendsto (fun n => c (ms n)) atTop (𝓝 c₀) := hc.comp hms.tendsto_atTop
  have hd2 : Tendsto (fun n => drift (u (ms n))) atTop (𝓝 (drift 2)) := by
    rw [drift_two]; exact (drift_tendsto.comp hu).comp hms.tendsto_atTop
  have hvals : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, S04.shapeArea (u n) ω < ⊤ ∧ S04.shapePerimeter (u n) ω < ⊤ :=
    ae_all_iff.2 fun n => (hU.2.1 _ (Or.inl (hs n))).2.2.mono fun ω h => ⟨h.2.1, h.2.2.2⟩
  have hrA : ∀ᵐ ω ∂stripNoiseLaw, ∀ n c d, dA (u n) c ω = (dA (u n) d ω).withDensity fun z =>
      ENNReal.ofReal (Real.exp (u n * (hat 2 c ω.1 (tau z) - hat 2 d ω.1 (tau z)))) :=
    ae_all_iff.2 fun n => dA_ratio (Or.inl (hsub n))
  have hrB : ∀ᵐ ω ∂stripNoiseLaw, ∀ n c d, dB (u n) c ω = (dB (u n) d ω).withDensity fun z =>
      ENNReal.ofReal (Real.exp (u n / 2 * (hat 2 c ω.1 (tau z) - hat 2 d ω.1 (tau z)))) :=
    ae_all_iff.2 fun n => dB_ratio hC (Or.inl (hsub n))
  have hgB : ∀ᵐ ω ∂stripNoiseLaw, ∀ n c, EGood (u n) (hl c (u n) ω) := ae_all_iff.2 fun n => hl_good hC (Or.inl (hsub n))
  filter_upwards [H, hvals, (hU.2.1 2 (Or.inr rfl)).2.2, hrA, hrB, dA_ratio (Or.inr rfl), dB_ratio hC (Or.inr rfl), dB_drift,
    hat_continuous, hgB, hl_good hC (Or.inr rfl)] with ω H hf h0 rA rB rA2 rB2 hdr hω gB gB2
  have hcont : ∀ lam a b, ContinuousOn (fun z => lam * (hat 2 a ω.1 (tau z) - hat 2 b ω.1 (tau z))) D := fun lam a b =>
    continuousOn_const.mul (((hω a).comp_continuousOn tau_cont).sub ((hω b).comp_continuousOn tau_cont))
  obtain ⟨-, Ha, Hb⟩ := (Prod.tendsto_iff _ _).1 H.1 |>.imp_right fun h => (Prod.tendsto_iff _ _).1 h
  have fA : ∀ n, IsFiniteMeasure (dA (u n) (drift (u n)) ω) := fun n =>
    ⟨by rw [dA_drift, Measure.map_apply measurable_compactify MeasurableSet.univ]; exact (hf n).1⟩
  have fB : ∀ n, IsFiniteMeasure (dB (u n) (drift (u n)) ω) := fun n =>
    ⟨by rw [hdr, Measure.map_apply measurable_compactify MeasurableSet.univ]; exact (hf n).2⟩
  have fA2 : IsFiniteMeasure (dA 2 (drift 2) ω) :=
    ⟨by rw [dA_drift, Measure.map_apply measurable_compactify MeasurableSet.univ]; exact h0.2.1⟩
  have fB2 : IsFiniteMeasure (dB 2 (drift 2) ω) :=
    ⟨by rw [hdr, Measure.map_apply measurable_compactify MeasurableSet.univ]; exact h0.2.2.2⟩
  constructor
  · have hV : S03A2.Vg D (fun n => dA (u (ms n)) (drift (u (ms n))) ω) (dA 2 (drift 2) ω) := by
      refine ⟨dA_off le_rfl ω, fun K _ _ => measure_lt_top _ _, fun f hf' hc' _ => ?_⟩
      obtain ⟨B, hB⟩ := hf'.bounded_above_of_compact_support hc'
      have h2 := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 Ha (BoundedContinuousFunction.ofNormedAddCommGroup f hf' B hB)
      simp only [P99.raw, P99.coe_areaOf h0.2.1, fun n => P99.coe_areaOf (hf (ms n)).1] at h2
      exact h2
    have h3 := vg_exp isOpen_D (fun n => dA_off (hsub (ms n)).2.le ω) (fun n K _ _ => measure_lt_top _ _) hV
      (fun n => hcont (u (ms n)) (c (ms n)) (drift (u (ms n)))) (hcont 2 c₀ (drift 2)) (weight_unif hu2 hc2 hd2 hω)
    rw [← rA2] at h3
    simpa only [← rA] using h3
  · have hV : S03A2.Vg D (fun n => dB (u (ms n)) (drift (u (ms n))) ω) (dB 2 (drift 2) ω) := by
      refine ⟨dB_off (gB2 _), fun K _ _ => measure_lt_top _ _, fun f hf' hc' _ => ?_⟩
      obtain ⟨B, hB⟩ := hf'.bounded_above_of_compact_support hc'
      have h2 := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 Hb (BoundedContinuousFunction.ofNormedAddCommGroup f hf' B hB)
      simp only [P99.raw, P99.coe_lenOf h0.2.2.2, fun n => P99.coe_lenOf (hf (ms n)).2] at h2
      simp only [hdr]
      exact h2
    have h3 := vg_exp isOpen_D (fun n => dB_off (gB (ms n) _)) (fun n K _ _ => measure_lt_top _ _) hV
      (fun n => hcont (u (ms n) / 2) (c (ms n)) (drift (u (ms n)))) (hcont (2 / 2) c₀ (drift 2))
      (weight_unif (hu2.div_const 2) hc2 hd2 hω)
    rw [← rB2] at h3
    simpa only [← rB] using h3

end CriticalFK.P283
