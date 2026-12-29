import CriticalFK.P288Cut
import IGBlueprint.Lib.N78_MthIto
import QuantumZipper.Proofs.ItoLite.OptionalStopping

/-! P288, 7: the supermartingale of a gap. `p` is a gap with the equation `p = σ B + ∫ d / p + ∫ e / q`; the force `e / q` of the other gap is cut at `δ`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace CriticalFK.P288.Ito

open InteractingSLE.Ito IGBlueprint.Lib.N78_Mth

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B p q : ℝ≥0 → Ω → ℝ} {σ d e : ℝ}

/-- One gap `p`, with the other gap `q`. -/
structure Bes (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (B p q : ℝ≥0 → Ω → ℝ) (σ d e : ℝ) : Prop where
  hB : IsFilteredBrownianReal 𝓕 B P
  hBc : ∀ ω, Continuous (B · ω)
  pc : ∀ ω, Continuous (p · ω)
  qc : ∀ ω, Continuous (q · ω)
  pm : ∀ t, Measurable[𝓕 t] (p t)
  qm : ∀ t, Measurable[𝓕 t] (q t)
  p0 : ∀ t ω, 0 ≤ p t ω
  q0 : ∀ t ω, 0 ≤ q t ω
  q1 : ∀ ω, ∀ᵐ u : ℝ, 0 < u → 0 < q u.toNNReal ω
  d0 : 0 ≤ d
  e0 : 0 ≤ e
  ip : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable (fun u : ℝ => d / p u.toNNReal ω) volume 0 t
  iq : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable (fun u : ℝ => e / q u.toNNReal ω) volume 0 t
  mq : ∀ t : ℝ≥0, Measurable[𝓕 t] fun ω => ∫ u in (0 : ℝ)..t, e / q u.toNNReal ω
  eq : ∀ ω (t : ℝ≥0), p t ω = σ * B t ω + (∫ u in (0 : ℝ)..t, d / p u.toNNReal ω) + ∫ u in (0 : ℝ)..t, e / q u.toNNReal ω
  key : ∀ θ : ℝ, 20 / 21 ≤ θ → θ ≤ 1 → 9 / 16 * σ ^ 2 ≤ d * θ + 3 / 2 * θ ^ 2

/-- The cut drift. -/
def bb (p q : ℝ≥0 → Ω → ℝ) (d e η δ : ℝ) (r : ℝ≥0) (ω : Ω) : ℝ := d / max (p r ω) η + e / max (q r ω) δ

/-- The cut clock rate. -/
def cc (p : ℝ≥0 → Ω → ℝ) (η : ℝ) (r : ℝ≥0) (ω : Ω) : ℝ := 1 / max (p r ω) η ^ 2

/-- The excess force. -/
def ee (q : ℝ≥0 → Ω → ℝ) (e δ : ℝ) (r : ℝ≥0) (ω : Ω) : ℝ := e / q r ω - e / max (q r ω) δ

/-- The primitive from `s`. -/
def Pr (f : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (r : ℝ) (ω : Ω) : ℝ := ∫ u in (s : ℝ)..r, f u.toNNReal ω

theorem Pr_hasDeriv {f : ℝ≥0 → Ω → ℝ} {ω : Ω} (hf : Continuous (f · ω)) (s : ℝ≥0) (r : ℝ) : HasDerivAt (fun r => Pr f s r ω) (f r.toNNReal ω) r :=
  intervalIntegral.integral_hasDerivAt_right ((hf.comp continuous_real_toNNReal).intervalIntegrable _ _)
    (hf.comp continuous_real_toNNReal).stronglyMeasurable.stronglyMeasurableAtFilter (hf.comp continuous_real_toNNReal).continuousAt

theorem Pr_meas {f : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (f · ω)) (hm : ∀ t, Measurable[𝓕 t] (f t)) {s r : ℝ≥0} (hsr : s ≤ r) :
    Measurable[𝓕 r] (Pr f s r) := by
  have h0 : ∀ t : ℝ≥0, Measurable[𝓕 t] fun ω => ∫ u in (0 : ℝ)..t, f u.toNNReal ω := fun t => by
    have := measurable_Zf (0 : ℝ) hc (t := t) fun s hs => (hm s).mono (𝓕.mono hs) le_rfl
    have e1 : Zf (0 : ℝ) f t = fun ω => ∫ u in (0 : ℝ)..t, f u.toNNReal ω := by funext ω; simp [Zf]
    rwa [e1] at this
  have h1 : Pr f s r = fun ω => (∫ u in (0 : ℝ)..r, f u.toNNReal ω) - ∫ u in (0 : ℝ)..s, f u.toNNReal ω := by
    funext ω
    exact (intervalIntegral.integral_interval_sub_left (((hc ω).comp continuous_real_toNNReal).intervalIntegrable _ _)
      (((hc ω).comp continuous_real_toNNReal).intervalIntegrable _ _)).symm
  rw [h1]
  exact (h0 r).sub ((h0 s).mono (𝓕.mono hsr) le_rfl)

variable {η δ : ℝ}

theorem max_pos (hη : 0 < η) (x : ℝ) : 0 < max x η := hη.trans_le (le_max_right _ _)

theorem Bes.bc (H : Bes P 𝓕 B p q σ d e) (hη : 0 < η) (hδ : 0 < δ) (ω : Ω) : Continuous (bb p q d e η δ · ω) :=
  (continuous_const.div ((H.pc ω).max continuous_const) fun _ => (max_pos hη _).ne').add
    (continuous_const.div ((H.qc ω).max continuous_const) fun _ => (max_pos hδ _).ne')

theorem Bes.cc' (H : Bes P 𝓕 B p q σ d e) (hη : 0 < η) (ω : Ω) : Continuous (cc p η · ω) :=
  continuous_const.div (((H.pc ω).max continuous_const).pow 2) fun _ => (pow_pos (max_pos hη _) 2).ne'

theorem Bes.bm (H : Bes P 𝓕 B p q σ d e) (t : ℝ≥0) : Measurable[𝓕 t] (bb p q d e η δ t) :=
  (measurable_const.div ((H.pm t).max measurable_const)).add (measurable_const.div ((H.qm t).max measurable_const))

theorem Bes.cm (H : Bes P 𝓕 B p q σ d e) (t : ℝ≥0) : Measurable[𝓕 t] (cc p η t) := measurable_const.div (((H.pm t).max measurable_const).pow_const 2)

theorem div_max_le {a x η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) : 0 ≤ a / max x η ∧ a / max x η ≤ a / η :=
  ⟨div_nonneg ha (max_pos hη _).le, div_le_div_of_nonneg_left ha hη (le_max_right _ _)⟩

theorem Bes.bb_le (H : Bes P 𝓕 B p q σ d e) (hη : 0 < η) (hδ : 0 < δ) (t : ℝ≥0) (ω : Ω) : |bb p q d e η δ t ω| ≤ d / η + e / δ := by
  have h1 := div_max_le (x := p t ω) H.d0 hη
  have h2 := div_max_le (x := q t ω) H.e0 hδ
  rw [bb, abs_of_nonneg (add_nonneg h1.1 h2.1)]
  exact add_le_add h1.2 h2.2

theorem cc_le (hη : 0 < η) (t : ℝ≥0) (ω : Ω) : 0 ≤ cc p η t ω ∧ cc p η t ω ≤ 1 / η ^ 2 :=
  ⟨by unfold cc; positivity, div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ hη.le (le_max_right _ _) 2)⟩

/-- The generator is not positive. -/
theorem gen_neg {y x k E : ℝ} (hx : 0 < x) (hE : 0 ≤ E) (hy : 20 / 21 * x ≤ y) (hyx : y ≤ x) (hk : 0 ≤ k)
    (key : ∀ θ : ℝ, 20 / 21 ≤ θ → θ ≤ 1 → 9 / 16 * σ ^ 2 ≤ d * θ + 3 / 2 * θ ^ 2) :
    (-(1 / 8) * y ^ (-(9 / 8) : ℝ) * (d / x + k) * E - 3 / 16 * (1 / x ^ 2) * (y ^ (-(1 / 8) : ℝ) * E)) + 1 / 2 * (σ ^ 2 * (9 / 64 * y ^ (-(17 / 8) : ℝ)) * E) ≤ 0 := by
  have hy0 : 0 < y := by linarith
  have e1 : y ^ (-(9 / 8) : ℝ) = y ^ (-(17 / 8) : ℝ) * y := by
    rw [← Real.rpow_add_one hy0.ne']; norm_num
  have e2 : y ^ (-(1 / 8) : ℝ) = y ^ (-(17 / 8) : ℝ) * y ^ 2 := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy0]; norm_num
  have h1 := key (y / x) (by rwa [le_div_iff₀ hx]) (by rwa [div_le_one hx])
  have h2 : 0 ≤ y ^ (-(17 / 8) : ℝ) := Real.rpow_nonneg hy0.le _
  rw [e1, e2]
  have e3 : (-(1 / 8) * (y ^ (-(17 / 8) : ℝ) * y) * (d / x + k) * E - 3 / 16 * (1 / x ^ 2) * (y ^ (-(17 / 8) : ℝ) * y ^ 2 * E)) + 1 / 2 * (σ ^ 2 * (9 / 64 * y ^ (-(17 / 8) : ℝ)) * E) =
      -(1 / 8 * (y ^ (-(17 / 8) : ℝ) * E) * ((d * (y / x) + 3 / 2 * (y / x) ^ 2 - 9 / 16 * σ ^ 2) + y * k)) := by
    field_simp; ring
  rw [e3, neg_nonpos]
  exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 hE)) (add_nonneg (by linarith) (mul_nonneg hy0.le hk))

/-- The process without the excess. -/
def yy (B p q : ℝ≥0 → Ω → ℝ) (σ d e η δ : ℝ) (s : ℝ≥0) (r : ℝ) (ω : Ω) : ℝ := p s ω - σ * B s ω + Pr (bb p q d e η δ) s r ω

/-- **The inequality at a stopping time.** -/
theorem Bes.super (H : Bes P 𝓕 B p q σ d e) (hη : 0 < η) (hδ : 0 < δ) {h h1 h2 h3 : ℝ → ℝ} {C : ℝ} (d1 : ∀ y, HasDerivAt h (h1 y) y)
    (d2 : ∀ y, HasDerivAt h1 (h2 y) y) (d3 : ∀ y, HasDerivAt h2 (h3 y) y) (b0 : ∀ y, |h y| ≤ C) (b1 : ∀ y, |h1 y| ≤ C) (b2 : ∀ y, |h2 y| ≤ C)
    (b3 : ∀ y, |h3 y| ≤ C) (hh : ∀ y, η / 2 ≤ y → h y = y ^ (-(1 / 8) : ℝ) ∧ h1 y = -(1 / 8) * y ^ (-(9 / 8) : ℝ) ∧ h2 y = 9 / 64 * y ^ (-(17 / 8) : ℝ))
    {s T : ℝ≥0} (hsT : s ≤ T) {S : Ω → ℝ≥0} (hS : ∀ r : ℝ≥0, MeasurableSet[𝓕 r] {ω | S ω ≤ r}) (hsS : ∀ ω, s ≤ S ω) (hST : ∀ ω, S ω ≤ T)
    (hin : ∀ ω, ∀ r : ℝ≥0, s ≤ r → r < S ω → η ≤ p r ω ∧ yy B p q σ d e η δ s r ω + σ * B r ω ∈ Icc (20 / 21 * p r ω) (p r ω))
    {ξ : Ω → ℝ} (hξ : Measurable[𝓕 s] ξ) (hξ0 : ∀ ω, 0 ≤ ξ ω) (hξ1 : ∀ ω, ξ ω ≤ 1) :
    Integrable (fun ω => ξ ω * (h (yy B p q σ d e η δ s (S ω) ω + σ * B (S ω) ω) * Real.exp (-(3 / 16) * Pr (cc p η) s (S ω) ω))) P ∧
    ∫ ω, ξ ω * (h (yy B p q σ d e η δ s (S ω) ω + σ * B (S ω) ω) * Real.exp (-(3 / 16) * Pr (cc p η) s (S ω) ω)) ∂P ≤ ∫ ω, ξ ω * h (p s ω) ∂P := by
  have hP := H.hB.isProbabilityMeasure'
  have hbc := H.bc hη hδ
  have hcc := H.cc' hη
  have hC : 0 ≤ C := (abs_nonneg _).trans (b0 0)
  have h1c : Continuous h1 := continuous_iff_continuousAt.2 fun y => (d2 y).continuousAt
  have h2c : Continuous h2 := continuous_iff_continuousAt.2 fun y => (d3 y).continuousAt
  have h0c : Continuous h := continuous_iff_continuousAt.2 fun y => (d1 y).continuousAt
  let E : ℝ → Ω → ℝ := fun r ω => Real.exp (-(3 / 16) * Pr (cc p η) s r ω)
  let Φ : ℝ → Ω → ℝ → ℝ := fun r ω x => h (yy B p q σ d e η δ s r ω + σ * x) * E r ω
  let Φ1 : ℝ → Ω → ℝ → ℝ := fun r ω x => σ * h1 (yy B p q σ d e η δ s r ω + σ * x) * E r ω
  let Φ2 : ℝ → Ω → ℝ → ℝ := fun r ω x => σ ^ 2 * h2 (yy B p q σ d e η δ s r ω + σ * x) * E r ω
  let Ψ : ℝ → Ω → ℝ → ℝ := fun r ω x => h1 (yy B p q σ d e η δ s r ω + σ * x) * bb p q d e η δ r.toNNReal ω * E r ω -
    3 / 16 * cc p η r.toNNReal ω * (h (yy B p q σ d e η δ s r ω + σ * x) * E r ω)
  have hyd : ∀ ω (r : ℝ), HasDerivAt (fun r => yy B p q σ d e η δ s r ω) (bb p q d e η δ r.toNNReal ω) r := fun ω r => (Pr_hasDeriv (hbc ω) s r).const_add _
  have hyc : ∀ ω, Continuous fun r => yy B p q σ d e η δ s r ω := fun ω => continuous_iff_continuousAt.2 fun r => (hyd ω r).continuousAt
  have hEd : ∀ ω (r : ℝ), HasDerivAt (fun r => E r ω) (E r ω * (-(3 / 16) * cc p η r.toNNReal ω)) r := fun ω r => ((Pr_hasDeriv (hcc ω) s r).const_mul _).exp
  have hEc : ∀ ω, Continuous fun r => E r ω := fun ω => continuous_iff_continuousAt.2 fun r => (hEd ω r).continuousAt
  have hE0 : ∀ r ω, 0 ≤ E r ω := fun r ω => (Real.exp_pos _).le
  have hE1 : ∀ ω (r : ℝ), (s : ℝ) ≤ r → |E r ω| ≤ 1 := fun ω r hr => by
    rw [abs_of_nonneg (hE0 r ω)]
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ Pr (cc p η) s r ω := intervalIntegral.integral_nonneg hr fun u _ => (cc_le hη _ ω).1
    linarith
  have hbC : ∀ ω r, |bb p q d e η δ r ω| ≤ d / η + e / δ := fun ω r => H.bb_le hη hδ r ω
  have hD0 : 0 ≤ d / η + e / δ := add_nonneg (div_nonneg H.d0 hη.le) (div_nonneg H.e0 hδ.le)
  let C' := C * (1 + |σ| + |σ| ^ 2 + |σ| ^ 3 + (d / η + e / δ) + 1 / η ^ 2)
  have mk : ∀ {a t E : ℝ}, |a| ≤ C * t → 0 ≤ t → |E| ≤ 1 → t ≤ 1 + |σ| + |σ| ^ 2 + |σ| ^ 3 + (d / η + e / δ) + 1 / η ^ 2 → |a * E| ≤ C' := by
    intro a t E h4 h5 h6 h7
    rw [abs_mul]
    calc |a| * |E| ≤ (C * t) * 1 := mul_le_mul h4 h6 (abs_nonneg _) (mul_nonneg hC h5)
      _ ≤ C' := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h7 hC
  have s0 := abs_nonneg σ
  have s2 : 0 ≤ |σ| ^ 2 := by positivity
  have s3 : 0 ≤ |σ| ^ 3 := by positivity
  have s4 : 0 ≤ 1 / η ^ 2 := by positivity
  have hcont : ∀ ω, Continuous fun x : ℝ × ℝ => yy B p q σ d e η δ s x.1 ω + σ * x.2 := fun ω => ((hyc ω).comp continuous_fst).add (continuous_const.mul continuous_snd)
  have hΨc : ∀ ω, Continuous fun x : ℝ × ℝ => Ψ x.1 ω x.2 := fun ω =>
    (((h1c.comp (hcont ω)).mul ((hbc ω).comp (continuous_real_toNNReal.comp continuous_fst))).mul ((hEc ω).comp continuous_fst)).sub
      ((continuous_const.mul ((hcc ω).comp (continuous_real_toNNReal.comp continuous_fst))).mul ((h0c.comp (hcont ω)).mul ((hEc ω).comp continuous_fst)))
  have hΦ2c : ∀ ω, Continuous fun x : ℝ × ℝ => Φ2 x.1 ω x.2 := fun ω =>
    (continuous_const.mul (h2c.comp (hcont ω))).mul ((hEc ω).comp continuous_fst)
  have hΦc : ∀ ω, Continuous fun x : ℝ × ℝ => Φ x.1 ω x.2 := fun ω => (h0c.comp (hcont ω)).mul ((hEc ω).comp continuous_fst)
  -- adaptedness
  have hym : ∀ r : ℝ≥0, s ≤ r → Measurable[𝓕 r] fun ω => yy B p q σ d e η δ s r ω + σ * B r ω := fun r hr =>
    ((((H.pm s).mono (𝓕.mono hr) le_rfl).sub (((H.hB.2.1 s).mono (𝓕.mono hr) le_rfl).const_mul σ)).add (Pr_meas hbc H.bm hr)).add ((H.hB.2.1 r).const_mul σ)
  have hEm : ∀ r : ℝ≥0, s ≤ r → Measurable[𝓕 r] (E r) := fun r hr => Real.measurable_exp.comp ((Pr_meas hcc H.cm hr).const_mul _)
  have hΦm : ∀ r : ℝ≥0, s ≤ r → Measurable[𝓕 r] fun ω => Φ r ω (B r ω) := fun r hr => (h0c.measurable.comp (hym r hr)).mul (hEm r hr)
  have hΦ1m : ∀ r : ℝ≥0, s ≤ r → Measurable[𝓕 r] fun ω => Φ1 r ω (B r ω) := fun r hr => ((h1c.measurable.comp (hym r hr)).const_mul σ).mul (hEm r hr)
  have hΦ2m : ∀ r : ℝ≥0, s ≤ r → Measurable[𝓕 r] fun ω => Φ2 r ω (B r ω) := fun r hr => ((h2c.measurable.comp (hym r hr)).const_mul _).mul (hEm r hr)
  have hΨm : ∀ r : ℝ≥0, s ≤ r → Measurable[𝓕 r] fun ω => Ψ r ω (B r ω) := fun r hr => by
    simp only [Ψ, Real.toNNReal_coe]
    exact (((h1c.measurable.comp (hym r hr)).mul (H.bm r)).mul (hEm r hr)).sub (((H.cm r).const_mul _).mul ((h0c.measurable.comp (hym r hr)).mul (hEm r hr)))
  have hSm : Measurable S := measurable_of_Iic fun r => 𝓕.le r _ (hS r)
  -- the integrated generator
  let G : ℝ≥0 → Ω → ℝ := fun u ω => fieldGen Φ2 Ψ B (max s u : ℝ≥0) ω
  have hBr : ∀ ω, Continuous fun u : ℝ≥0 => (((max s u : ℝ≥0) : ℝ), B (max s u) ω) := fun ω =>
    (NNReal.continuous_coe.comp (continuous_const.max continuous_id)).prodMk ((H.hBc ω).comp (continuous_const.max continuous_id))
  have hGc : ∀ ω, Continuous (G · ω) := fun ω => by
    simp only [G, fieldGen, Real.toNNReal_coe]
    exact ((hΨc ω).comp (hBr ω)).add (continuous_const.mul ((hΦ2c ω).comp (hBr ω)))
  have hGm : ∀ u, Measurable (G u) := fun u => by
    simp only [G, fieldGen, Real.toNNReal_coe]
    exact ((hΨm _ (le_max_left _ _)).mono (𝓕.le _) le_rfl).add (((hΦ2m _ (le_max_left _ _)).mono (𝓕.le _) le_rfl).const_mul _)
  have hIeq : ∀ ω (r : ℝ≥0), s ≤ r → ∫ u in (s : ℝ)..r, fieldGen Φ2 Ψ B u ω = Pr G s r ω := fun ω r hr => by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hr)] at hu
    have : s ≤ u.toNNReal := NNReal.le_toNNReal_of_coe_le hu.1
    simp only [G, max_eq_right this, Real.coe_toNNReal _ (s.coe_nonneg.trans hu.1)]
  have hGj : Measurable (Function.uncurry fun (r : ℝ≥0) ω => Pr G s r ω) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) fun r => ?_
    · exact (continuous_iff_continuousAt.2 fun r => (Pr_hasDeriv (hGc ω) s r).continuousAt : Continuous fun r : ℝ => Pr G s r ω).comp NNReal.continuous_coe
    · let 𝓖 : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 mΩ le_rfl
      rcases le_total s r with hr | hr
      · exact Pr_meas (𝓕 := 𝓖) hGc hGm hr
      · have : Pr G s r = fun ω => -Pr G r s ω := by funext ω; exact intervalIntegral.integral_symm _ _
        rw [this]; exact (Pr_meas (𝓕 := 𝓖) hGc hGm hr).neg
  have hΦj : Measurable (Function.uncurry fun (r : ℝ≥0) ω => Φ (max s r : ℝ≥0) ω (B (max s r) ω)) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (hΦc ω).comp (hBr ω)) fun r => (hΦm _ (le_max_left _ _)).mono (𝓕.le _) le_rfl
  have hfs : ∀ r : ℝ≥0, s ≤ r → ∀ ω, fieldStopped Φ Φ2 Ψ B S s r ω = Φ (max s (min r (S ω)) : ℝ≥0) ω (B (max s (min r (S ω))) ω) - Pr G s (min r (S ω) : ℝ≥0) ω := by
    intro r hr ω
    have : s ≤ min r (S ω) := le_min hr (hsS ω)
    rw [fieldStopped, hIeq ω _ this, max_eq_right this]
  have hXm : ∀ r : ℝ≥0, s ≤ r → r ≤ T → Measurable (fieldStopped Φ Φ2 Ψ B S s r) := by
    intro r hr _
    rw [funext (hfs r hr)]
    have h5 : Measurable fun ω => min r (S ω) := measurable_const.min hSm
    exact (hΦj.comp (h5.prodMk measurable_id)).sub (hGj.comp (h5.prodMk measurable_id))
  have hrs : ∀ {ω} {r : ℝ}, r ∈ Icc (s : ℝ) (min (T : ℝ) (S ω)) → (s : ℝ) ≤ r := fun hr => hr.1
  have key := integral_mul_fieldStopped_sub_eq_zero (Φ := Φ) (Φ1 := Φ1) (Φ2 := Φ2) (Ψ := Ψ) (C := C') (s := s) (t := T) H.hB H.hBc hsT hS hsS
    (fun ω r hr x => by
      have := (((d1 _).comp x (((hasDerivAt_id x).const_mul σ).const_add (yy B p q σ d e η δ s r ω)))).mul_const (E r ω)
      refine this.congr_deriv ?_
      simp only [Φ1, id]; ring)
    (fun ω r hr x => by
      have := ((((d2 _).comp x (((hasDerivAt_id x).const_mul σ).const_add (yy B p q σ d e η δ s r ω)))).const_mul σ).mul_const (E r ω)
      refine this.congr_deriv ?_
      simp only [Φ2, id]; ring)
    (fun ω r hr x y => by
      refine abs_sub_le_of_hasDerivAt (f := Φ2 r ω) (f' := fun x => σ ^ 3 * h3 (yy B p q σ d e η δ s r ω + σ * x) * E r ω) (fun x => ?_) (fun x => ?_) y x
      · have := ((((d3 _).comp x (((hasDerivAt_id x).const_mul σ).const_add (yy B p q σ d e η δ s r ω)))).const_mul (σ ^ 2)).mul_const (E r ω)
        refine this.congr_deriv ?_
        simp only [id]; ring
      · refine mk (t := |σ| ^ 3) ?_ s3 (hE1 ω r hr.1) (by linarith)
        rw [abs_mul, abs_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (b3 _) s3)
    (fun ω x a c ha hac hc => by
      have h5 : ∀ u ∈ uIcc a c, HasDerivAt (fun u => Φ u ω x) (Ψ u ω x) u := by
        intro u hu
        have := ((d1 _).comp u ((hyd ω u).add_const (σ * x))).mul (hEd ω u)
        refine this.congr_deriv ?_
        simp only [Ψ, Function.comp]; ring
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt h5 ?_).symm
      exact ((hΨc ω).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    (fun ω => (hΨc ω).continuousOn) (fun ω => (hΦ2c ω).continuousOn)
    (fun ω r hr x => mk (t := 1) (by rw [mul_one]; exact b0 _) zero_le_one (hE1 ω r hr.1) (by linarith))
    (fun ω r hr x => mk (t := |σ|) (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (b1 _) s0) s0 (hE1 ω r hr.1) (by linarith))
    (fun ω r hr x => mk (t := |σ| ^ 2) (by rw [abs_mul, abs_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (b2 _) s2) s2 (hE1 ω r hr.1) (by linarith))
    (fun ω r hr x => by
      have eΨ : Ψ r ω x = (h1 (yy B p q σ d e η δ s r ω + σ * x) * bb p q d e η δ r.toNNReal ω - 3 / 16 * cc p η r.toNNReal ω * h (yy B p q σ d e η δ s r ω + σ * x)) * E r ω := by
        simp only [Ψ]; ring
      rw [eΨ]
      refine mk (t := (d / η + e / δ) + 1 / η ^ 2) ?_ (by positivity) (hE1 ω r hr.1) (by linarith)
      refine (abs_sub _ _).trans ?_
      have c1 := cc_le (p := p) hη r.toNNReal ω
      rw [abs_mul, abs_mul, mul_add]
      refine add_le_add (mul_le_mul (b1 _) (hbC _ _) (abs_nonneg _) hC) ?_
      rw [mul_comm C]
      refine mul_le_mul ?_ (b0 _) (abs_nonneg _) s4
      rw [abs_of_nonneg (by linarith)]; linarith)
    (fun r hr _ => hΦ1m r hr) (fun r hr _ => hΦ2m r hr) hXm hξ (fun ω => by rw [abs_of_nonneg (hξ0 ω)]; exact hξ1 ω)
  have e1 : ∀ ω, fieldStopped Φ Φ2 Ψ B S s T ω = Φ (S ω) ω (B (S ω) ω) - Pr G s (S ω) ω := fun ω => by
    rw [hfs T hsT, min_eq_right (hST ω), max_eq_right (hsS ω)]
  have e2 : ∀ ω, fieldStopped Φ Φ2 Ψ B S s s ω = h (p s ω) := fun ω => by
    rw [hfs s le_rfl, min_eq_left (hsS ω), max_self]
    simp [Φ, E, Pr, yy]
  have hG0 : ∀ ω, Pr G s (S ω) ω ≤ 0 := by
    intro ω
    have : Pr G s (S ω) ω ≤ ∫ u in (s : ℝ)..(S ω), (0 : ℝ) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo (NNReal.coe_le_coe.2 (hsS ω)) (((hGc ω).comp continuous_real_toNNReal).intervalIntegrable _ _)
        (by simp) fun u hu => ?_
      have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1.le
      have hsu : s ≤ u.toNNReal := NNReal.le_toNNReal_of_coe_le hu.1.le
      obtain ⟨g1, g2, g3⟩ := hin ω u.toNNReal hsu ((Real.toNNReal_lt_iff_lt_coe hu0).2 hu.2)
      obtain ⟨k1, k2, k3⟩ := hh _ (by linarith : η / 2 ≤ yy B p q σ d e η δ s u.toNNReal ω + σ * B u.toNNReal ω)
      have := gen_neg (σ := σ) (d := d) (hη.trans_le g1) (hE0 u.toNNReal ω) g2 g3 (div_max_le (x := q u.toNNReal ω) H.e0 hδ).1 H.key
      simp only [G, max_eq_right hsu, fieldGen, Real.toNNReal_coe, Ψ, Φ2, k1, k2, k3, bb, cc, max_eq_left g1]
      exact this
    simpa using this
  have hΦb : ∀ ω, |Φ (S ω) ω (B (S ω) ω)| ≤ C := fun ω => by
    simp only [Φ, abs_mul]
    calc _ ≤ C * 1 := mul_le_mul (b0 _) (hE1 ω _ (NNReal.coe_le_coe.2 (hsS ω))) (abs_nonneg _) hC
      _ = C := mul_one _
  have hξm : Measurable ξ := hξ.mono (𝓕.le s) le_rfl
  have hΦS : Measurable fun ω => Φ (S ω) ω (B (S ω) ω) := by
    have := hΦj.comp (hSm.prodMk measurable_id)
    have e4 : ((Function.uncurry fun (r : ℝ≥0) ω => Φ (max s r : ℝ≥0) ω (B (max s r) ω)) ∘ fun ω => (S ω, id ω)) = fun ω => Φ (S ω) ω (B (S ω) ω) := by
      funext ω
      simp only [Function.comp, Function.uncurry, id, max_eq_right (hsS ω)]
    rwa [e4] at this
  have i1 : Integrable (fun ω => ξ ω * Φ (S ω) ω (B (S ω) ω)) P := by
    refine Integrable.of_bound (hξm.mul hΦS).aestronglyMeasurable C (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hξ0 ω)]
    calc _ ≤ 1 * C := mul_le_mul (hξ1 ω) (hΦb ω) (abs_nonneg _) zero_le_one
      _ = C := one_mul _
  have i2 : Integrable (fun ω => ξ ω * h (p s ω)) P := by
    refine Integrable.of_bound (hξm.mul (h0c.measurable.comp ((H.pm s).mono (𝓕.le s) le_rfl))).aestronglyMeasurable C (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hξ0 ω)]
    calc _ ≤ 1 * C := mul_le_mul (hξ1 ω) (b0 _) (abs_nonneg _) zero_le_one
      _ = C := one_mul _
  refine ⟨i1, ?_⟩
  have i3 : Integrable (fun ω => ξ ω * Pr G s (S ω) ω) P := by
    obtain ⟨D, hD⟩ : ∃ D, ∀ ω, ‖ξ ω * Pr G s (S ω) ω‖ ≤ D := by
      refine ⟨(C' + 1 / 2 * C') * T, fun ω => ?_⟩
      have h6 : ‖Pr G s (S ω) ω‖ ≤ (C' + 1 / 2 * C') * |(S ω : ℝ) - s| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        rw [uIoc_of_le (NNReal.coe_le_coe.2 (hsS ω))] at hu
        have hsu : (s : ℝ) ≤ ((max s u.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 (le_max_left _ _)
        generalize hr : ((max s u.toNNReal : ℝ≥0) : ℝ) = r at hsu
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Real.norm_eq_abs, hr]
          generalize B (r.toNNReal) ω = x
          have eΨ : Ψ r ω x = (h1 (yy B p q σ d e η δ s r ω + σ * x) * bb p q d e η δ r.toNNReal ω - 3 / 16 * cc p η r.toNNReal ω * h (yy B p q σ d e η δ s r ω + σ * x)) * E r ω := by
            simp only [Ψ]; ring
          rw [eΨ]
          refine mk (t := (d / η + e / δ) + 1 / η ^ 2) ?_ (by positivity) (hE1 ω r hsu) (by linarith)
          refine (abs_sub _ _).trans ?_
          have c1 := cc_le (p := p) hη r.toNNReal ω
          rw [abs_mul, abs_mul, mul_add]
          refine add_le_add (mul_le_mul (b1 _) (hbC _ _) (abs_nonneg _) hC) ?_
          rw [mul_comm C]
          refine mul_le_mul ?_ (b0 _) (abs_nonneg _) s4
          rw [abs_of_nonneg (by linarith)]; linarith
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hr]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mk (t := |σ| ^ 2) (by rw [abs_mul, abs_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (b2 _) s2) s2 (hE1 ω r hsu) (by linarith)
      have hC'0 : 0 ≤ C' := mul_nonneg hC (by linarith)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hξ0 ω)]
      have h7 : |(S ω : ℝ) - s| ≤ T := by
        rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (hsS ω)))]
        have := NNReal.coe_le_coe.2 (hST ω)
        have := s.coe_nonneg
        linarith
      calc _ ≤ 1 * ((C' + 1 / 2 * C') * T) := mul_le_mul (hξ1 ω) (h6.trans (mul_le_mul_of_nonneg_left h7 (by linarith))) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    exact Integrable.of_bound (hξm.mul (hGj.comp (hSm.prodMk measurable_id))).aestronglyMeasurable D (.of_forall hD)
  have e3 : ∀ ω, ξ ω * (fieldStopped Φ Φ2 Ψ B S s T ω - fieldStopped Φ Φ2 Ψ B S s s ω) = ξ ω * Φ (S ω) ω (B (S ω) ω) - ξ ω * Pr G s (S ω) ω - ξ ω * h (p s ω) := fun ω => by
    rw [e1, e2]; ring
  simp only [e3] at key
  have a1 := integral_sub (i1.sub i3) i2
  have a2 := integral_sub i1 i3
  simp only [Pi.sub_apply] at a1
  have h8 : ∫ ω, ξ ω * Pr G s (S ω) ω ∂P ≤ 0 := integral_nonpos fun ω => mul_nonpos_of_nonneg_of_nonpos (hξ0 ω) (hG0 ω)
  show ∫ ω, ξ ω * Φ (S ω) ω (B (S ω) ω) ∂P ≤ _
  linarith

end CriticalFK.P288.Ito
