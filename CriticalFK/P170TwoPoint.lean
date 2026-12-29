import CriticalFK.P170Density
import CriticalFK.P170LoopPath
import Mathlib.MeasureTheory.Group.LIntegral

/-! P170: the two-point formula of the loop measure. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal
namespace CriticalFK.P170

instance : SFinite wienerC := inferInstance

/-- Functionals of closed paths which do not see the root. -/
def Rootless (Θ : ℝ≥0 × PathC → ℝ≥0∞) : Prop := ∀ (b c : ℝ≥0), 0 < b → 0 < c → ∀ ω₁ ω₂ : PathC,
  ω₁ b = ω₂ 0 → ω₂ c = ω₁ 0 → (∀ s, b ≤ s → ω₁ s = ω₁ b) → (∀ s, c ≤ s → ω₂ s = ω₂ c) →
    Θ (b + c, ps b ω₁ ω₂) = Θ (c + b, ps c ω₂ ω₁)

/-- The mean over the two bridges between the points `z` and `u`. -/
def pairE (Θ : ℝ≥0 × PathC → ℝ≥0∞) (b c : ℝ≥0) (z u : ℂ) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ w', Θ (b + c, ps b (br z u b w) (br u z c w')) ∂wienerC ∂wienerC

/-- The sum over the two pieces between the points `z` and `u`. -/
def pairIntT (Θ : ℝ≥0 × PathC → ℝ≥0∞) (b c : ℝ≥0) (z u : ℂ) : ℝ≥0∞ :=
  gd b (u - z) * gd c (z - u) * pairE Θ b c z u

variable {α : Type*} [MeasurableSpace α]

theorem measurable_brs {b c : α → ℝ≥0} {z u : α → ℂ} {w w' : α → PathC}
    (hb : Measurable b) (hc : Measurable c) (hz : Measurable z) (hu : Measurable u) (hw : Measurable w)
    (hw' : Measurable w') : Measurable fun a => ps (b a) (br (z a) (u a) (b a) (w a)) (br (u a) (z a) (c a) (w' a)) :=
  measurable_ps hb (measurable_br hz hu hb hw) (measurable_br hu hz hc hw')

theorem measurable_pairE {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) {b c : α → ℝ≥0} {z u : α → ℂ}
    (hb : Measurable b) (hc : Measurable c) (hz : Measurable z) (hu : Measurable u) :
    Measurable fun a => pairE Θ (b a) (c a) (z a) (u a) := by
  have p1 : Measurable fun q : (α × PathC) × PathC => q.1.1 := measurable_fst.comp measurable_fst
  have m0 := measurable_brs (hb.comp p1) (hc.comp p1) (hz.comp p1) (hu.comp p1)
    (measurable_snd.comp measurable_fst) measurable_snd
  have m1 := hΘ.comp (((hb.comp p1).add (hc.comp p1)).prodMk m0)
  exact Measurable.lintegral_prod_right' (ν := wienerC) (m1.lintegral_prod_right' (ν := wienerC))

theorem measurable_gdf {t : α → ℝ≥0} {z : α → ℂ} (ht : Measurable t) (hz : Measurable z) :
    Measurable fun a => gd (t a) (z a) :=
  measurable_gd.comp (ht.coe_nnreal_real.prodMk hz)

theorem measurable_pairIntT {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) {b c : α → ℝ≥0} {z u : α → ℂ}
    (hb : Measurable b) (hc : Measurable c) (hz : Measurable z) (hu : Measurable u) :
    Measurable fun a => pairIntT Θ (b a) (c a) (z a) (u a) :=
  ((measurable_gdf hb (hu.sub hz)).mul (measurable_gdf hc (hz.sub hu))).mul (measurable_pairE hΘ hb hc hz hu)

theorem measurable_pieces {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) (b c : ℝ≥0) (z u : ℂ) :
    Measurable fun q : PathC × PathC => Θ (b + c, ps b (br z u b q.1) (br u z c q.2)) :=
  hΘ.comp (measurable_const.prodMk (measurable_brs measurable_const measurable_const measurable_const
    measurable_const measurable_fst measurable_snd))

theorem pairIntT_comm {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) (hr : Rootless Θ) {b c : ℝ≥0} (hb : 0 < b)
    (hc : 0 < c) (z u : ℂ) : pairIntT Θ b c z u = pairIntT Θ c b u z := by
  have e (w w' : PathC) : Θ (b + c, ps b (br z u b w) (br u z c w')) =
      Θ (c + b, ps c (br u z c w') (br z u b w)) :=
    hr b c hb hc _ _ (by rw [br_end _ _ hb le_rfl, br_zero]) (by rw [br_end _ _ hc le_rfl, br_zero])
      (fun s hs => by rw [br_end _ _ hb hs, br_end _ _ hb le_rfl])
      (fun s hs => by rw [br_end _ _ hc hs, br_end _ _ hc le_rfl])
  have h : pairE Θ b c z u = pairE Θ c b u z := by
    rw [pairE, pairE, lintegral_lintegral_swap
      (f := fun w w' => Θ (b + c, ps b (br z u b w) (br u z c w'))) (measurable_pieces hΘ b c z u).aemeasurable]
    simp only [e]
  rw [pairIntT, pairIntT, mul_comm (gd b (u - z)), h]

theorem lint2_const {H : PathC × PathC → ℝ≥0∞} (hH : Measurable H) (k : ℝ≥0∞) :
    ∫⁻ w, ∫⁻ w', k * H (w, w') ∂wienerC ∂wienerC = k * ∫⁻ w, ∫⁻ w', H (w, w') ∂wienerC ∂wienerC := by
  have e (w : PathC) : ∫⁻ w', k * H (w, w') ∂wienerC = k * ∫⁻ w', H (w, w') ∂wienerC :=
    lintegral_const_mul k (hH.comp measurable_prodMk_left)
  simp only [e]
  exact lintegral_const_mul k hH.lintegral_prod_right'

/-- The cut of a rooted loop at time `b`. -/
theorem root_cut {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) {Λ : ℂ → ℝ≥0∞} (hΛ : Measurable Λ) {b c : ℝ≥0}
    (hb : 0 < b) (hc : 0 < c) (z : ℂ) :
    gd (b + c) 0 * ∫⁻ w, Λ (br z z (b + c) w b) * Θ (b + c, br z z (b + c) w) ∂wienerC =
      ∫⁻ u, Λ u * pairIntT Θ b c z u := by
  let G : PathC × PathC → ℝ≥0∞ := fun q => Λ (q.1 b) * Θ (b + c, ps b q.1 q.2)
  have hG : Measurable G := (hΛ.comp ((measurable_evalC b).comp measurable_fst)).mul
    (hΘ.comp (measurable_const.prodMk (measurable_ps measurable_const measurable_fst measurable_snd)))
  have h := cut_density hb hc z hG
  have e1 (w : PathC) : G (stopC b (br z z (b + c) w), shiftC b (br z z (b + c) w)) =
      Λ (br z z (b + c) w b) * Θ (b + c, br z z (b + c) w) := by
    simp only [G, ps_cut, stopC_apply, min_self]
  simp only [e1] at h
  rw [h]
  refine lintegral_congr fun u => ?_
  have e2 (w w' : PathC) : G (br z u b w, br u z c w') = Λ u * Θ (b + c, ps b (br z u b w) (br u z c w')) := by
    simp only [G, br_end _ _ hb le_rfl]
  have e4 : ∫⁻ w, ∫⁻ w', G (br z u b w, br u z c w') ∂wienerC ∂wienerC = Λ u * pairE Θ b c z u := by
    simp only [e2]
    exact lint2_const (measurable_pieces hΘ b c z u) (Λ u)
  rw [e4, pairIntT]
  ring

/-- **The root may be moved to any time.** -/
theorem root_move {Θ : ℝ≥0 × PathC → ℝ≥0∞} (hΘ : Measurable Θ) (hr : Rootless Θ) {Λ : ℂ → ℝ≥0∞}
    (hΛ : Measurable Λ) {b c : ℝ≥0} (hb : 0 < b) (hc : 0 < c) :
    ∫⁻ z, gd (b + c) 0 * ∫⁻ w, Λ (br z z (b + c) w b) * Θ (b + c, br z z (b + c) w) ∂wienerC =
      ∫⁻ z, Λ z * (gd (b + c) 0 * ∫⁻ w, Θ (b + c, br z z (b + c) w) ∂wienerC) := by
  have h1 (u : ℂ) : gd (b + c) 0 * ∫⁻ w, Θ (b + c, br u u (b + c) w) ∂wienerC = ∫⁻ z, pairIntT Θ c b u z := by
    have h := root_cut hΘ (Λ := fun _ => 1) measurable_const hc hb u
    simp only [one_mul] at h
    rwa [add_comm (c : ℝ), add_comm c] at h
  simp only [root_cut hΘ hΛ hb hc, h1]
  have m2 : Measurable fun q : ℂ × ℂ => Λ q.2 * pairIntT Θ b c q.1 q.2 :=
    (hΛ.comp measurable_snd).mul (measurable_pairIntT hΘ measurable_const measurable_const measurable_fst measurable_snd)
  rw [lintegral_lintegral_swap (f := fun z u => Λ u * pairIntT Θ b c z u) m2.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_const_mul (Λ u) (f := fun z => pairIntT Θ c b u z)
    (measurable_pairIntT hΘ measurable_const measurable_const measurable_const measurable_id)]
  exact lintegral_congr fun z => by rw [pairIntT_comm hΘ hr hb hc]

/-- Time integrals over pairs of positive numbers through their sum. -/
theorem lint_times {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ b in Ioo 0 t, h (b, t - b) = ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), h (b, c) := by
  have e1 (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : ∫⁻ b in Ioo 0 t, h (b, t - b) =
      ∫⁻ b in Ioi (0 : ℝ), (Ioi (0 : ℝ)).indicator (fun c => h (b, c)) (t - b) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun b => ?_
    by_cases h1 : 0 < b <;> by_cases h2 : b < t <;> simp [indicator, h1, h2]
  have m1 : Measurable fun q : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (fun c => h (q.2, c)) (q.1 - q.2) := by
    have : (fun q : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (fun c => h (q.2, c)) (q.1 - q.2)) =
        {q : ℝ × ℝ | 0 < q.1 - q.2}.indicator fun q => h (q.2, q.1 - q.2) := by
      funext q; simp [indicator]
    rw [this]
    exact (hh.comp (by fun_prop)).indicator (measurableSet_lt measurable_const (by fun_prop))
  have e2 (b : ℝ) (hb : b ∈ Ioi (0 : ℝ)) :
      ∫⁻ t in Ioi (0 : ℝ), (Ioi (0 : ℝ)).indicator (fun c => h (b, c)) (t - b) = ∫⁻ c in Ioi (0 : ℝ), h (b, c) := by
    have e3 : ∫⁻ t in Ioi (0 : ℝ), (Ioi (0 : ℝ)).indicator (fun c => h (b, c)) (t - b) =
        ∫⁻ t : ℝ, (Ioi (0 : ℝ)).indicator (fun c => h (b, c)) (t - b) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t => ?_
      have hb' : 0 < b := hb
      by_cases h2 : b < t
      · simp [indicator, h2, hb'.trans h2]
      · simp [indicator, h2]
    rw [e3, lintegral_sub_right_eq_self (fun c => (Ioi (0 : ℝ)).indicator (fun c => h (b, c)) c) b,
      lintegral_indicator measurableSet_Ioi]
  rw [setLIntegral_congr_fun measurableSet_Ioi e1, lintegral_lintegral_swap m1.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioi e2

end CriticalFK.P170
