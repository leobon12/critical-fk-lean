import CriticalFK.P348Count
import Mathlib.MeasureTheory.Measure.Prod

/-! P348: a recursion in which one sample splits into a noise and an independent sample of the same law; the means of the
products of factors along the path are bounded by the potential at the start. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P348

section Run
variable {Q Z X : Type*} [MeasurableSpace Q] [MeasurableSpace Z] [MeasurableSpace X]

/-- The states along a sequence of noises, from time j on. -/
def orbit (nx : ℕ → Q → Z → Q) (q : Q) (z : ℕ → Z) : ℕ → Q
  | 0 => q
  | j + 1 => nx j (orbit nx q z j) (z j)

/-- The j-th noise of a sample. -/
def noise (π : X → Z) (σ : X → X) (x : X) (j : ℕ) : Z := π (σ^[j] x)

/-- The product of the factors, times the potential at the end. -/
def gain (fac : ℕ → Q → Z → ℝ≥0∞) (nx : ℕ → Q → Z → Q) (V : ℕ → Q → ℝ≥0∞) (π : X → Z) (σ : X → X) : ℕ → ℕ → Q → X → ℝ≥0∞
  | 0, j, q, _ => V j q
  | m + 1, j, q, x => fac j q (π x) * gain fac nx V π σ m (j + 1) (nx j q (π x)) (σ x)

variable {fac : ℕ → Q → Z → ℝ≥0∞} {nx : ℕ → Q → Z → Q} {V : ℕ → Q → ℝ≥0∞} {π : X → Z} {σ : X → X}

theorem measurable_gain (hf : ∀ j, Measurable fun p : Q × Z => fac j p.1 p.2) (hn : ∀ j, Measurable fun p : Q × Z => nx j p.1 p.2)
    (hV : ∀ j, Measurable (V j)) (hπ : Measurable π) (hσ : Measurable σ) (m : ℕ) :
    ∀ j, Measurable fun p : Q × X => gain fac nx V π σ m j p.1 p.2 := by
  induction m with
  | zero => exact fun j => (hV j).comp measurable_fst
  | succ m ih =>
    intro j
    have h1 : Measurable fun p : Q × X => (p.1, π p.2) := measurable_fst.prodMk (hπ.comp measurable_snd)
    exact ((hf j).comp h1).mul ((ih (j + 1)).comp (((hn j).comp h1).prodMk (hσ.comp measurable_snd)))

/-- **Means along the path.** -/
theorem gain_le {ν : Measure Z} {μ : Measure X} [SFinite ν] [SFinite μ] {Inv : ℕ → Q → Prop}
    (hf : ∀ j, Measurable fun p : Q × Z => fac j p.1 p.2) (hn : ∀ j, Measurable fun p : Q × Z => nx j p.1 p.2)
    (hV : ∀ j, Measurable (V j)) (hπ : Measurable π) (hσ : Measurable σ) (hs : μ.map (fun x => (π x, σ x)) = ν.prod μ)
    (hμ : μ univ = 1) (hi : ∀ j q, Inv j q → ∀ᵐ z ∂ν, Inv (j + 1) (nx j q z))
    (hstep : ∀ j q, Inv j q → ∫⁻ z, fac j q z * V (j + 1) (nx j q z) ∂ν ≤ V j q) (m : ℕ) :
    ∀ j q, Inv j q → ∫⁻ x, gain fac nx V π σ m j q x ∂μ ≤ V j q := by
  induction m with
  | zero => intro j q _; simp [gain, hμ]
  | succ m ih =>
    intro j q hq
    have hm := measurable_gain hf hn hV hπ hσ m (j + 1)
    let F : Z × X → ℝ≥0∞ := fun p => fac j q p.1 * gain fac nx V π σ m (j + 1) (nx j q p.1) p.2
    have hF : Measurable F := by
      have h1 : Measurable fun p : Z × X => (q, p.1) := measurable_const.prodMk measurable_fst
      exact ((hf j).comp h1).mul (hm.comp (((hn j).comp h1).prodMk measurable_snd))
    calc ∫⁻ x, gain fac nx V π σ (m + 1) j q x ∂μ = ∫⁻ x, F (π x, σ x) ∂μ := rfl
      _ = ∫⁻ p, F p ∂(ν.prod μ) := by rw [← hs, lintegral_map hF (hπ.prodMk hσ)]
      _ = ∫⁻ z, ∫⁻ x, F (z, x) ∂μ ∂ν := lintegral_prod _ hF.aemeasurable
      _ ≤ ∫⁻ z, fac j q z * V (j + 1) (nx j q z) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hi j q hq] with z hz
          change ∫⁻ x, fac j q z * gain fac nx V π σ m (j + 1) (nx j q z) x ∂μ ≤ _
          have hm' : Measurable fun x => gain fac nx V π σ m (j + 1) (nx j q z) x :=
            hm.comp (measurable_const.prodMk measurable_id)
          rw [lintegral_const_mul _ hm']
          exact mul_le_mul_right (ih _ _ hz) _
      _ ≤ V j q := hstep j q hq

theorem gain_eq (m : ℕ) : ∀ (j : ℕ) (q : Q) (x : X), gain fac nx V π σ m j q x =
    (∏ i ∈ Finset.range m, fac (j + i) (orbit (fun i => nx (j + i)) q (noise π σ x) i) (noise π σ x i)) *
      V (j + m) (orbit (fun i => nx (j + i)) q (noise π σ x) m) := by
  have key : ∀ (m j : ℕ) (q : Q) (x : X), orbit (fun i => nx (j + i)) q (noise π σ x) (m + 1) =
      orbit (fun i => nx (j + 1 + i)) (nx j q (π x)) (noise π σ (σ x)) m := by
    intro m j q x
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [orbit, ih, orbit]
      have : j + (m + 1) = j + 1 + m := by omega
      simp only [this]
      rfl
  induction m with
  | zero => intro j q x; simp [gain, orbit]
  | succ m ih =>
    intro j q x
    rw [gain, ih, Finset.prod_range_succ', key]
    have h1 : ∀ i, fac (j + (i + 1)) (orbit (fun i => nx (j + i)) q (noise π σ x) (i + 1)) (noise π σ x (i + 1)) =
        fac (j + 1 + i) (orbit (fun i => nx (j + 1 + i)) (nx j q (π x)) (noise π σ (σ x)) i) (noise π σ (σ x) i) := by
      intro i
      have : j + (i + 1) = j + 1 + i := by omega
      rw [key, this]; rfl
    simp only [h1]
    have h2 : j + 1 + m = j + (m + 1) := by omega
    change _ = _ * fac (j + 0) q (π x) * _
    rw [add_zero, h2]; ring

/-- The bound for an event on which the product is large. -/
theorem event_le {ν : Measure Z} {μ : Measure X} [SFinite ν] [SFinite μ] {Inv : ℕ → Q → Prop}
    (hf : ∀ j, Measurable fun p : Q × Z => fac j p.1 p.2) (hn : ∀ j, Measurable fun p : Q × Z => nx j p.1 p.2)
    (hV : ∀ j, Measurable (V j)) (hπ : Measurable π) (hσ : Measurable σ) (hs : μ.map (fun x => (π x, σ x)) = ν.prod μ)
    (hμ : μ univ = 1) (hi : ∀ j q, Inv j q → ∀ᵐ z ∂ν, Inv (j + 1) (nx j q z))
    (hstep : ∀ j q, Inv j q → ∫⁻ z, fac j q z * V (j + 1) (nx j q z) ∂ν ≤ V j q) (m : ℕ) {q : Q} (hq : Inv 0 q) {A : Set X}
    (hA : ∀ᵐ x ∂μ, x ∈ A → 1 ≤ (∏ i ∈ Finset.range m, fac i (orbit nx q (noise π σ x) i) (noise π σ x i)) *
      V m (orbit nx q (noise π σ x) m)) : μ A ≤ V 0 q := by
  refine le_trans ?_ (gain_le hf hn hV hπ hσ hs hμ hi hstep m 0 q hq)
  have hm : Measurable fun x => gain fac nx V π σ m 0 q x :=
    (measurable_gain hf hn hV hπ hσ m 0).comp (measurable_const.prodMk measurable_id)
  have h1 : μ A ≤ μ {x | 1 ≤ gain fac nx V π σ m 0 q x} := by
    refine measure_mono_ae ?_
    filter_upwards [hA] with x hx hxA
    have := hx hxA
    change 1 ≤ gain fac nx V π σ m 0 q x
    rw [gain_eq]; simpa only [zero_add] using this
  refine h1.trans ?_
  have := mul_meas_ge_le_lintegral hm (1 : ℝ≥0∞) (μ := μ)
  rwa [one_mul] at this

end Run

namespace Par
variable {P : Par} {s : St} {ξ Y : ℕ → ℝ}

theorem prod_pf (hl : s.l = 0) (m : ℕ) :
    Real.exp (-(min (P.path s ξ Y m).l P.n : ℕ)) ≤ ∏ j ∈ Finset.range m, P.pf (P.path s ξ Y j) (ξ j) := by
  induction m with
  | zero => simp [path, hl]
  | succ m ih =>
    rw [Finset.prod_range_succ]
    set τ := P.path s ξ Y m with hτ
    have e : P.path s ξ Y (m + 1) = P.next τ (ξ m) (Y m) := rfl
    have h0 : 0 ≤ P.pf τ (ξ m) := by unfold pf; split_ifs <;> positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih h0)
    have hmono : τ.l ≤ (P.path s ξ Y (m + 1)).l := l_step m
    by_cases hc : P.n ≤ τ.l ∨ ξ m < P.d τ
    · have : P.pf τ (ξ m) = 1 := if_pos hc
      rw [this, mul_one]
      refine Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 (min_le_min_right _ hmono)))
    · have h1 : P.pf τ (ξ m) = Real.exp (-1) := if_neg hc
      rw [not_or, not_le, not_lt] at hc
      rw [h1, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 : τ.l + 1 ≤ (P.path s ξ Y (m + 1)).l := by rw [e, next_eq_pass _ hc.2]; simp only; omega
      have h3 : min τ.l P.n + 1 ≤ min (P.path s ξ Y (m + 1)).l P.n := by omega
      have h4 : ((min τ.l P.n : ℕ) : ℝ) + 1 ≤ (min (P.path s ξ Y (m + 1)).l P.n : ℕ) := by exact_mod_cast h3
      linarith

/-- The factors are large when many levels are not met well. -/
theorem factors_large (h : P.Ok) (hs : P.Inv s) (hl : s.l = 0) (ha : s.a = 0) (hY : ∀ j, 0 ≤ Y j) (φ : ℕ → Prop) {m : ℕ}
    (hm : P.n ≤ (P.path s ξ Y m).l) {ζ : ℝ}
    (hz : ζ ≤ (((Finset.range P.n).filter fun l => ¬ P.Hit s ξ Y φ m l).card : ℝ)) :
    Real.exp (P.κ * P.w * (ζ - 1) - P.n) ≤
      ∏ j ∈ Finset.range m, (Real.exp (P.κ * P.w * P.ch (P.path s ξ Y j) (ξ j) (Y j) (φ j)) * P.pf (P.path s ξ Y j) (ξ j)) := by
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, sub_eq_add_neg, Real.exp_add]
  have h1 := count h hs hl ha hY φ hm
  have h2 := prod_pf (P := P) (ξ := ξ) (Y := Y) hl m
  rw [min_eq_right hm] at h2
  have hk : 0 ≤ P.κ * P.w := mul_nonneg h.κ.le (by linarith [h.w])
  refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hk)) h2 (Real.exp_pos _).le (Real.exp_pos _).le

end Par
end CriticalFK.P348
