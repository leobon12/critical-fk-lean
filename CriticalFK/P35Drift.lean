import CriticalFK.P35Paths

/-! P35: the excursion measure of drift `a > 0` below a barrier, in terms of Brownian motion on a window. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.S04B2 MoT.S24N8A MoT.Pf.S24_N7

/-- The test functions: continuous, bounded, read on `[-S,S]`, zero on paths with a low value at zero. -/
structure IsTest (G : C(ℝ, ℝ) → ℝ≥0) (S : ℝ≥0) (L : ℝ) (C : ℝ≥0) : Prop where
  cont : Continuous G
  bound : ∀ X, G X ≤ C
  low : ∀ X, X 0 ≤ -L → G X = 0
  loc : ∀ X Y : C(ℝ, ℝ), (∀ t : ℝ, |t| ≤ S → X t = Y t) → G X = G Y

theorem IsTest.meas {G : C(ℝ, ℝ) → ℝ≥0} {S : ℝ≥0} {L : ℝ} {C : ℝ≥0} (h : IsTest G S L C) :
    Measurable fun X => (G X : ℝ≥0∞) := h.cont.measurable.coe_nnreal_ennreal

/-- One side: survival up to `S` and the chance to survive afterwards, divided by the drift. -/
def side (a y : ℝ) (S : ℝ≥0) (w : HalfPath) : ℝ≥0∞ :=
  (alive S).indicator (fun x => ENNReal.ofReal (srv 2 a (x S) / a)) (lin 2 a y w)

/-- The integrand of the window formula. -/
def windowInt (G : C(ℝ, ℝ) → ℝ≥0) (S : ℝ≥0) (B a : ℝ) (q : ℝ × (HalfPath × HalfPath)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(a * (B - q.1)))) *
    (side a q.1 S q.2.1 * side a q.1 S q.2.2 * G (depth B (lin 2 a q.1 q.2.1, lin 2 a q.1 q.2.2)))

theorem measurable_lin2 (a : ℝ) {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → HalfPath}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => lin 2 a (f x) (g x) :=
  (measurable_lin 2 a).comp (hf.prodMk hg)

theorem measurable_side (a : ℝ) (S : ℝ≥0) : Measurable fun p : ℝ × HalfPath => side a p.1 S p.2 := by
  have h : Measurable ((alive S).indicator fun x : HalfPath => ENNReal.ofReal (srv 2 a (x S) / a)) := by
    refine Measurable.indicator ?_ (measurableSet_alive S)
    have : Measurable fun x : HalfPath => x S := measurable_eval S
    exact (((((this.const_mul (-2 * a)).div_const 2).exp).const_sub 1).div_const a).ennreal_ofReal
  exact h.comp (measurable_lin 2 a)

theorem measurable_windowInt {G : C(ℝ, ℝ) → ℝ≥0} (hG : Measurable fun X => (G X : ℝ≥0∞)) (S : ℝ≥0) (B a : ℝ) :
    Measurable (windowInt G S B a) := by
  have h1 : Measurable fun q : ℝ × (HalfPath × HalfPath) => side a q.1 S q.2.1 :=
    (measurable_side a S).comp (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable fun q : ℝ × (HalfPath × HalfPath) => side a q.1 S q.2.2 :=
    (measurable_side a S).comp (measurable_fst.prodMk measurable_snd.snd)
  have h3 : Measurable fun q : ℝ × (HalfPath × HalfPath) => depth B (lin 2 a q.1 q.2.1, lin 2 a q.1 q.2.2) :=
    (measurable_depth B).comp ((measurable_lin2 a measurable_fst measurable_snd.fst).prodMk
      (measurable_lin2 a measurable_fst measurable_snd.snd))
  have h4 : Measurable fun q : ℝ × (HalfPath × HalfPath) => ENNReal.ofReal (Real.exp (-(a * (B - q.1)))) := by fun_prop
  exact h4.mul ((h1.mul h2).mul (hG.comp h3))

/-- Survival for ever, for a function of the path up to `S`. -/
theorem survive {a : ℝ} (ha : 0 < a) (y : ℝ) (S : ℝ≥0) {Φ : HalfPath → ℝ≥0∞} (hΦ : Measurable Φ) :
    E1 2 a y (aliveInf.indicator fun w => Φ (stopPath S w)) =
      ENNReal.ofReal a * ∫⁻ w, side a y S w * Φ (stopPath S (lin 2 a y w)) ∂Lev.wiener := by
  let F : HalfPath × HalfPath → ℝ≥0∞ := (alive S ×ˢ aliveInf).indicator fun p => Φ p.1
  have hF : Measurable F := (hΦ.comp measurable_fst).indicator ((measurableSet_alive S).prod measurableSet_aliveInf)
  have e1 : (aliveInf.indicator fun w => Φ (stopPath S w)) = fun w => F (stopPath S w, shiftPath S w) := by
    funext w
    by_cases hw : w ∈ aliveInf
    · rw [indicator_of_mem hw]
      exact (indicator_of_mem (s := alive S ×ˢ aliveInf) (f := fun p : HalfPath × HalfPath => Φ p.1)
        (show (stopPath S w, shiftPath S w) ∈ _ from (mem_aliveInf_iff S w).1 hw)).symm
    · rw [indicator_of_notMem hw]
      exact (indicator_of_notMem (s := alive S ×ˢ aliveInf) (f := fun p : HalfPath × HalfPath => Φ p.1)
        (fun h : (stopPath S w, shiftPath S w) ∈ _ => hw ((mem_aliveInf_iff S w).2 h))).symm
  have hm : Measurable fun w => side a y S w * Φ (stopPath S (lin 2 a y w)) :=
    ((measurable_side a S).comp (measurable_const.prodMk measurable_id)).mul
      (hΦ.comp ((measurable_stopPath S).comp (measurable_lin_right 2 a y)))
  rw [e1, E1_markov 2 a y S hF, ← lintegral_const_mul _ hm]
  refine lintegral_congr fun w => ?_
  set x := lin 2 a y w with hx
  change E1 2 a (x S) (fun w' => F (stopPath S x, w')) = _
  by_cases hs : x ∈ alive S
  · have hpos : 0 < x S := hs S le_rfl
    have e2 : (fun w' => F (stopPath S x, w')) = fun w' => Φ (stopPath S x) * aliveInf.indicator 1 w' := by
      funext w'
      have hs' : stopPath S x ∈ alive S := (stop_mem_alive S x).2 hs
      by_cases hw' : w' ∈ aliveInf
      · rw [indicator_of_mem hw', Pi.one_apply, mul_one]
        exact indicator_of_mem (s := alive S ×ˢ aliveInf) (show (stopPath S x, w') ∈ _ from ⟨hs', hw'⟩) _
      · rw [indicator_of_notMem hw', mul_zero]
        exact indicator_of_notMem (s := alive S ×ˢ aliveInf) (fun h : (stopPath S x, w') ∈ _ => hw' h.2) _
    have h3 : E1 2 a (x S) (aliveInf.indicator 1) = ENNReal.ofReal (srv 2 a (x S)) := E1_aliveInf two_pos ha hpos
    have h4 : E1 2 a (x S) (fun w' => F (stopPath S x, w')) = Φ (stopPath S x) * ENNReal.ofReal (srv 2 a (x S)) := by
      rw [e2, ← h3]
      exact lintegral_const_mul _ ((measurable_one.indicator measurableSet_aliveInf).comp (measurable_lin_right 2 a _))
    have h5 : side a y S w = ENNReal.ofReal (srv 2 a (x S) / a) := indicator_of_mem hs _
    rw [h4, h5, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ _ ha.ne', mul_comm]
  · have e2 : (fun w' => F (stopPath S x, w')) = fun _ => 0 := by
      funext w'
      exact indicator_of_notMem (s := alive S ×ˢ aliveInf)
        (fun h : (stopPath S x, w') ∈ _ => hs ((stop_mem_alive S x).1 h.1)) _
    have h5 : side a y S w = 0 := indicator_of_notMem hs _
    rw [e2, h5, zero_mul, mul_zero]
    simp [E1]

/-- Both sides. -/
theorem survive2 {a : ℝ} (ha : 0 < a) (B y : ℝ) {G : C(ℝ, ℝ) → ℝ≥0} {S : ℝ≥0} {L : ℝ} {C : ℝ≥0} (hG : IsTest G S L C) :
    ∫⁻ z, (under B).indicator (fun X => (G X : ℝ≥0∞)) (depth B (lin 2 a y z.1, lin 2 a y z.2)) ∂W2 =
      ENNReal.ofReal a * (ENNReal.ofReal a * ∫⁻ z, side a y S z.1 * side a y S z.2 *
        G (depth B (lin 2 a y z.1, lin 2 a y z.2)) ∂W2) := by
  have hl := measurable_lin_right 2 a y
  have hD : Measurable fun z : HalfPath × HalfPath => (G (depth B z) : ℝ≥0∞) := hG.meas.comp (measurable_depth B)
  have hst (z : HalfPath × HalfPath) : G (depth B (stopPath S z.1, stopPath S z.2)) = G (depth B z) :=
    hG.loc _ _ fun t ht => depth_stop B z ht
  have hside : Measurable (side a y S) := (measurable_side a S).comp (measurable_const.prodMk measurable_id)
  have hI : Measurable (aliveInf.indicator (1 : HalfPath → ℝ≥0∞)) := measurable_one.indicator measurableSet_aliveInf
  have e1 : ∫⁻ z, (under B).indicator (fun X => (G X : ℝ≥0∞)) (depth B (lin 2 a y z.1, lin 2 a y z.2)) ∂W2 =
      ∫⁻ z, aliveInf.indicator 1 (lin 2 a y z.1) * (aliveInf.indicator 1 (lin 2 a y z.2) *
        G (depth B (lin 2 a y z.1, lin 2 a y z.2))) ∂W2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [W2_zero] with z hz
    have h0 : (lin 2 a y z.1) 0 = (lin 2 a y z.2) 0 := by simp [lin, hz.1, hz.2]
    have hiff := depth_mem_under B (z := (lin 2 a y z.1, lin 2 a y z.2)) h0
    by_cases h1 : lin 2 a y z.1 ∈ aliveInf <;> by_cases h2 : lin 2 a y z.2 ∈ aliveInf
    · rw [indicator_of_mem (hiff.2 ⟨h1, h2⟩), indicator_of_mem h1, indicator_of_mem h2]; simp
    · rw [indicator_of_notMem fun h => h2 (hiff.1 h).2, indicator_of_notMem h2]; simp
    · rw [indicator_of_notMem fun h => h1 (hiff.1 h).1, indicator_of_notMem h1]; simp
    · rw [indicator_of_notMem fun h => h1 (hiff.1 h).1, indicator_of_notMem h1]; simp
  have hGl : Measurable fun z : HalfPath × HalfPath => (G (depth B (lin 2 a y z.1, lin 2 a y z.2)) : ℝ≥0∞) :=
    hD.comp ((hl.comp measurable_fst).prodMk (hl.comp measurable_snd))
  have m1 : Measurable fun z : HalfPath × HalfPath => aliveInf.indicator (1 : HalfPath → ℝ≥0∞) (lin 2 a y z.1) *
      (aliveInf.indicator (1 : HalfPath → ℝ≥0∞) (lin 2 a y z.2) * G (depth B (lin 2 a y z.1, lin 2 a y z.2))) :=
    (hI.comp (hl.comp measurable_fst)).mul ((hI.comp (hl.comp measurable_snd)).mul hGl)
  have m2 : Measurable fun z : HalfPath × HalfPath => side a y S z.1 * side a y S z.2 *
      G (depth B (lin 2 a y z.1, lin 2 a y z.2)) :=
    ((hside.comp measurable_fst).mul (hside.comp measurable_snd)).mul hGl
  rw [e1, W2, wiener_eq, lintegral_prod _ m1.aemeasurable, lintegral_prod _ m2.aemeasurable]
  -- the inner integral over the second half
  let Ψ : HalfPath → ℝ≥0∞ := fun p => ∫⁻ z₂, side a y S z₂ * G (depth B (p, lin 2 a y z₂)) ∂Lev.wiener
  have hΨ : Measurable Ψ := by
    have : Measurable fun q : HalfPath × HalfPath => side a y S q.2 * G (depth B (q.1, lin 2 a y q.2)) :=
      (hside.comp measurable_snd).mul (hD.comp (measurable_fst.prodMk (hl.comp measurable_snd)))
    exact this.lintegral_prod_right'
  have hΨs (p : HalfPath) : Ψ (stopPath S p) = Ψ p := by
    refine lintegral_congr fun z₂ => ?_
    have h1 := hst (stopPath S p, lin 2 a y z₂)
    have h2 := hst (p, lin 2 a y z₂)
    have h3 : stopPath S (stopPath S p) = stopPath S p := by ext t; simp [stopPath]
    rw [h3] at h1
    rw [← h1, h2]
  have in1 (p : HalfPath) : ∫⁻ z₂, aliveInf.indicator 1 (lin 2 a y z₂) * (G (depth B (p, lin 2 a y z₂)) : ℝ≥0∞) ∂Lev.wiener =
      ENNReal.ofReal a * Ψ p := by
    have h := survive ha y S (Φ := fun q => (G (depth B (p, q)) : ℝ≥0∞)) (hD.comp (measurable_const.prodMk measurable_id))
    have hs2 (q : HalfPath) : G (depth B (p, stopPath S q)) = G (depth B (p, q)) := by
      have h1 := hst (p, stopPath S q)
      have h2 := hst (p, q)
      have h3 : stopPath S (stopPath S q) = stopPath S q := by ext t; simp [stopPath]
      rw [h3] at h1
      rw [← h1, h2]
    simp only [hs2] at h
    rw [← h]
    refine lintegral_congr fun z₂ => ?_
    by_cases hz : lin 2 a y z₂ ∈ aliveInf
    · rw [indicator_of_mem hz, indicator_of_mem hz]; simp
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  have mm (p : HalfPath) : Measurable fun z₂ => aliveInf.indicator (1 : HalfPath → ℝ≥0∞) (lin 2 a y z₂) *
      (G (depth B (p, lin 2 a y z₂)) : ℝ≥0∞) :=
    (hI.comp hl).mul (hD.comp (measurable_const.prodMk hl))
  have mm2 (p : HalfPath) : Measurable fun z₂ => side a y S z₂ * (G (depth B (p, lin 2 a y z₂)) : ℝ≥0∞) :=
    hside.mul (hD.comp (measurable_const.prodMk hl))
  have L1 : ∀ z₁, ∫⁻ z₂, aliveInf.indicator 1 (lin 2 a y z₁) * (aliveInf.indicator 1 (lin 2 a y z₂) *
      (G (depth B (lin 2 a y z₁, lin 2 a y z₂)) : ℝ≥0∞)) ∂Lev.wiener =
        ENNReal.ofReal a * aliveInf.indicator Ψ (lin 2 a y z₁) := fun z₁ => by
    rw [lintegral_const_mul _ (mm _), in1]
    by_cases hz : lin 2 a y z₁ ∈ aliveInf
    · rw [indicator_of_mem hz, indicator_of_mem hz]; simp
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  have L2 : ∀ z₁, ∫⁻ z₂, side a y S z₁ * side a y S z₂ * (G (depth B (lin 2 a y z₁, lin 2 a y z₂)) : ℝ≥0∞) ∂Lev.wiener =
      side a y S z₁ * Ψ (lin 2 a y z₁) := fun z₁ => by
    simp only [mul_assoc]
    rw [lintegral_const_mul _ (mm2 _)]
  simp only [L1, L2]
  have hco := lintegral_const_mul (μ := Lev.wiener) (ENNReal.ofReal a) (f := fun z₁ => aliveInf.indicator Ψ (lin 2 a y z₁))
    ((hΨ.indicator measurableSet_aliveInf).comp hl)
  rw [hco]
  congr 1
  have h := survive ha y S hΨ
  simp only [hΨs] at h
  exact h

end CriticalFK.P35
