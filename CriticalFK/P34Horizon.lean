import CriticalFK.P34Reduce
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Geometric horizons as discretized exponential horizons; suprema over dyadic
times; a.e. equality of the two versions of a decreasing function. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P34

lemma integral_exp_neg_Ico {u v : ℝ} (h : u ≤ v) :
    ∫ t in Ico u v, Real.exp (-t) = Real.exp (-u) - Real.exp (-v) := by
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le h, intervalIntegral.integral_comp_neg, integral_exp]

lemma integrable_exp_mul {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ t, |f t| ≤ 1) :
    IntegrableOn (fun t => Real.exp (-t) * f t) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
    simpa using integrableOn_exp_neg_Ioi 0
  refine h1.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (h t)

theorem geometric_integral (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) {h : ℝ} (hh : 0 < h) :
    (1 - Real.exp (-h)) * ∑' n, c n * Real.exp (-h) ^ n =
      ∫ t in Ioi 0, Real.exp (-t) * c ⌊t / h⌋₊ := by
  have hm : Measurable fun t : ℝ => c ⌊t / h⌋₊ :=
    measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_id.div_const h))
  have hi : IntegrableOn (fun t => Real.exp (-t) * c ⌊t / h⌋₊) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrable_exp_mul hm fun t => hc _)
  have hU : ⋃ n : ℕ, Ico ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) = Ici 0 := by
    ext t
    simp only [mem_iUnion, mem_Ico, mem_Ici]
    constructor
    · rintro ⟨n, h1, -⟩; exact le_trans (by positivity) h1
    · intro ht
      refine ⟨⌊t / h⌋₊, ?_, ?_⟩
      · rw [← le_div_iff₀ hh]; exact Nat.floor_le (by positivity)
      · rw [← div_lt_iff₀ hh]; push_cast; exact Nat.lt_floor_add_one _
  have hs := hasSum_integral_iUnion (μ := volume) (f := fun t => Real.exp (-t) * c ⌊t / h⌋₊)
    (s := fun n : ℕ => Ico ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) (fun _ => measurableSet_Ico)
    (by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro t ⟨h1, h2⟩ ⟨h3, h4⟩
      rcases lt_or_gt_of_ne hij with h' | h'
      · have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h'
        nlinarith
      · have : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast h'
        nlinarith) (by rw [hU]; exact hi)
  rw [hU, integral_Ici_eq_integral_Ioi] at hs
  rw [← hs.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h1 : ∫ t in Ico ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h), Real.exp (-t) * c ⌊t / h⌋₊ =
      ∫ t in Ico ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h), Real.exp (-t) * c n := by
    refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    have : ⌊t / h⌋₊ = n := by
      rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hh.le)]
      exact ⟨(le_div_iff₀ hh).2 ht.1, by have := (div_lt_iff₀ hh).2 ht.2; push_cast at this; exact this⟩
    simp only [this]
  rw [h1, integral_mul_const, integral_exp_neg_Ico (by push_cast; nlinarith)]
  have e1 : Real.exp (-((n : ℝ) * h)) = Real.exp (-h) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have e2 : Real.exp (-(((n + 1 : ℕ) : ℝ) * h)) = Real.exp (-h) ^ (n + 1) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e1, e2]; ring

/-! ### Dyadic suprema -/

/-- Supremum over the dyadic times up to `t`. -/
def dsup (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := ⨆ s : {s : ℝ≥0 // s ∈ dy ∧ s ≤ t}, x s

lemma zero_mem_dy : (0 : ℝ≥0) ∈ dy := mem_iUnion.2 ⟨0, 0, by simp⟩

instance (t : ℝ≥0) : Countable {s : ℝ≥0 // s ∈ dy ∧ s ≤ t} :=
  (countable_dy.mono fun _ h => h.1).to_subtype
instance (t : ℝ≥0) : Nonempty {s : ℝ≥0 // s ∈ dy ∧ s ≤ t} := ⟨⟨0, zero_mem_dy, zero_le⟩⟩

lemma measurable_dsup (t : ℝ≥0) : Measurable fun x : ℝ≥0 → ℝ => dsup x t :=
  .iSup fun s => measurable_pi_apply s.1

variable {x : ℝ≥0 → ℝ}

lemma le_dsup (hx : IsCadlag x) {s t : ℝ≥0} (hs : s ∈ dy) (h : s ≤ t) : x s ≤ dsup x t := by
  refine le_ciSup (f := fun s : {s : ℝ≥0 // s ∈ dy ∧ s ≤ t} => x s) ?_ ⟨s, hs, h⟩
  obtain ⟨b, hb⟩ := bdd_above hx t
  exact ⟨b, by rintro _ ⟨s, rfl⟩; exact hb ⟨s, ⟨zero_le, s.2.2⟩, rfl⟩⟩

lemma dsup_le {t : ℝ≥0} {b : ℝ} (h : ∀ s ∈ dy, s ≤ t → x s ≤ b) : dsup x t ≤ b :=
  ciSup_le fun s => h s s.2.1 s.2.2

lemma dsup_le_sup (hx : IsCadlag x) (t : ℝ≥0) : dsup x t ≤ S22.pathSupremum x t :=
  dsup_le fun _ _ h => le_sup hx h

lemma dsup_eq_sup (hx : IsCadlag x) {t : ℝ≥0} (ht : t ∈ dy) : dsup x t = S22.pathSupremum x t :=
  le_antisymm (dsup_le_sup hx t) (sup_le_dyadic hx ht fun _ hs h => le_dsup hx hs h)

lemma sup_le_dsup (hx : IsCadlag x) {s t : ℝ≥0} (h : s < t) : S22.pathSupremum x s ≤ dsup x t := by
  refine sup_le fun r hr => le_of_tendsto (tendsto_up_right hx r) ?_
  filter_upwards [(tendsto_up r).eventually_lt_const (hr.trans_lt h)] with n hn
  exact le_dsup hx (up_mem n r) hn.le

/-! ### Decreasing functions -/

/-- `F` decreasing and `F(t) ≤ G(t) ≤ F(s)` for `s < t`: then `F = G` a.e. -/
lemma ae_eq_of_squeeze {F G : ℝ → ℝ} (hF : Antitone F) (h1 : ∀ t, 0 < t → F t ≤ G t)
    (h2 : ∀ s t, 0 ≤ s → s < t → G t ≤ F s) : ∀ᵐ t ∂volume.restrict (Ioi 0), G t = F t := by
  have hc := hF.countable_not_continuousAt
  have h3 : ∀ᵐ t : ℝ, t ∉ {t | ¬ ContinuousAt F t} := measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero _)
  filter_upwards [ae_restrict_of_ae h3, ae_restrict_mem measurableSet_Ioi] with t ht ht0
  have hcont : ContinuousAt F t := by by_contra h; exact ht h
  have ht0' : 0 < t := ht0
  refine le_antisymm ?_ (h1 t ht0')
  refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
  filter_upwards [Ioo_mem_nhdsLT ht0'] with s hs using h2 s t hs.1.le hs.2

end CriticalFK.P34
