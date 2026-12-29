import CriticalFK.P935Step
import CriticalFK.P935Assembly
import CriticalFK.P616Plan

/-! P935 (10): the coupling for one accuracy (`step_of`), and `Gap2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P935
open S49 P616 P723
open ST3 (LoopCollection)

local instance : PolishSpace LoopCollection := ST3.collection_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

/-- Bounded heights suffice for the events in the set `V`. -/
theorem final_set {m : ℝ} {V : Set CField} {R : Measure (Ball × Core)} {e₁ e₂ : ℝ≥0∞}
    (h : ∀ E, MeasurableSet E → muS (ballOf ⁻¹' E ∩ tight m) ≤ R (Prod.fst ⁻¹' E) + e₁)
    {G : Set (ℝ × S01.ShapeSample)} (hG : ∀ q, m < |q.1| → twoEndedAt q ∈ V → q ∈ G) (hm : heightLaw G ≤ e₂) {E : Set Ball}
    (hE : ∀ y ∈ E, y.1 ∈ V) (hEm : MeasurableSet E) : ballLaw E ≤ R (Prod.fst ⁻¹' E) + (e₁ + e₂) := by
  rw [← ball_law, Measure.map_apply ballOf_meas hEm]
  have c0 : ballOf ⁻¹' E ⊆ (ballOf ⁻¹' E ∩ tight m) ∪ {x : XS | x.1 ∈ G} := fun x hx => by
    rcases le_or_gt |x.1.1| m with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (hG x.1 h (hE (ballOf x) hx))
  have c1 := (measure_mono (μ := muS) c0).trans (measure_union_le _ _)
  rw [muS_fst] at c1
  exact c1.trans ((add_le_add (h E hEm) hm).trans (add_assoc _ _ _).le)

theorem final_area {a m : ℝ} {R : Measure (Ball × Core)} {e₁ e₂ : ℝ≥0∞}
    (h : ∀ E, MeasurableSet E → muS (ballOf ⁻¹' E ∩ tight m) ≤ R (Prod.fst ⁻¹' E) + e₁)
    (hm : heightLaw {q | m < |q.1| ∧ S49.mass 2 (twoEndedAt q) ∈ areaWin a} ≤ e₂) {E : Set Ball} (hE : E ⊆ {y : Ball | S49.mass 2 y.1 ∈ areaWin a})
    (hEm : MeasurableSet E) : ballLaw E ≤ R (Prod.fst ⁻¹' E) + (e₁ + e₂) :=
  final_set (V := {k | S49.mass 2 k ∈ areaWin a}) h (fun _ h1 h2 => And.intro h1 h2) hm (fun _ hy => hE hy) hEm

theorem far_time {K K'' l m R₀ e : ℝ} (hR₀ : 0 < R₀) (hK : Real.log R₀ ≤ K'') {δ : ℝ} (h : polarLaw (badD K'' l m δ) ≤ ENNReal.ofReal e) :
    polarLaw {p | |(centredDisk K l p).1| ≤ m ∧ Real.exp (lastT p) < R₀} ≤ ENNReal.ofReal e := by
  have hsub : {p | |(centredDisk K l p).1| ≤ m ∧ Real.exp (lastT p) < R₀} ⊆ badD K'' l m δ := fun p hp =>
    ⟨hp.1, Or.inl (((Real.lt_log_iff_exp_lt hR₀).2 hp.2).le.trans hK)⟩
  exact (measure_mono hsub).trans h

theorem sum_first {m e : ℝ} (hm : 0 < m) (he : 0 < e) :
    ENNReal.ofReal e + ENNReal.ofReal (e / (4 * m + e)) * (ENNReal.ofReal (4 * m) + ENNReal.ofReal e) + 2 * ENNReal.ofReal e = ENNReal.ofReal (4 * e) := by
  rw [← ENNReal.ofReal_add (by positivity) he.le, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

theorem sum_all {e : ℝ} (he : 0 < e) : 3 * ENNReal.ofReal e + ENNReal.ofReal (4 * e) + ENNReal.ofReal e = ENNReal.ofReal (8 * e) := by
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) he.le]
  congr 1; ring

/-- One pair, when all errors are at most `e`. -/
theorem one_pair {K l δ m R₀ a e : ℝ} (hm : 0 < m) (he : 0 < e) (hl : 0 < l) (hp : E1_polar) (ht : E1_twoEnded) (hN : S43.NestedDisk)
    (hc : AEMeasurable (centredDisk K l) polarLaw)
    (hs : ∀ F : ℝ × Fld (coreWin K) → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) → (∀ x, m < |x.1| → F x = 0) →
      S41.Within (2 * ∫⁻ p, F (centredDisk K l p) ∂polarLaw) (∫⁻ p, F (centredSphere K p) ∂heightLaw) e)
    (hR : ∀ R ≥ R₀, ∀ ν : ProbabilityMeasure LoopCollection, S43.IsNestedCLE4In (S43.disk R) ν → ∀ F : LoopCollection → ℝ≥0∞, Measurable F →
      (∀ Γ, F Γ ≤ 1) → S41.Within (∫⁻ Γ, F (within (S43.disk (Real.exp K)) Γ) ∂(ν : Measure LoopCollection))
        (∫⁻ Γ, F (within (S43.disk (Real.exp K)) Γ) ∂whole) (e / (4 * m + e)))
    (b3 : polarLaw {p | |(centredDisk K l p).1| ≤ m ∧ Real.exp (lastT p) < R₀} ≤ ENNReal.ofReal e)
    (b1 : heightLaw (badS K m δ) ≤ ENNReal.ofReal e) (b2 : polarLaw (badD K l m δ) ≤ ENNReal.ofReal e)
    (hm1 : heightLaw {q | m < |q.1| ∧ S49.mass 2 (twoEndedAt q) ∈ areaWin a} ≤ ENNReal.ofReal e) :
    ∃ P : Measure (Ball × Core), IsFiniteMeasure P ∧ P.map Prod.fst ≤ ballLaw ∧ P.map Prod.snd ≤ diskLaw l ∧ (∀ᵐ p ∂P, Close K δ p) ∧
      ∀ E ⊆ {y : Ball | S49.mass 2 y.1 ∈ areaWin a}, MeasurableSet E → ballLaw E ≤ P (Prod.fst ⁻¹' E) + ENNReal.ofReal (8 * e) := by
  obtain ⟨P, f, p1, p2, p3, p4⟩ := couple (K := K) (l := l) (m := m) (η := ENNReal.ofReal (4 * e)) ENNReal.ofReal_ne_top (rD_meas hc) (box_finite hc hs)
    fun A hA hAm => by rw [← sum_first hm he]; exact tv hc hN hs hR b3 hA hAm
  obtain ⟨R, r1, r2, r3, r4, r5⟩ := finish (δ := δ) hl hp ht hN P p1 p2 p3 p4 b1 b2
  exact ⟨R, r1, r2, r3, r4, fun E hE hEm => by rw [← sum_all he]; exact final_area r5 hm1 hE hEm⟩

theorem step_of (hT : Tail) (hp : E1_polar) (hsph : E1_sphere) (ht : E1_twoEnded) (hL : E1_loops) (hN : S43.NestedDisk) : Step := by
  intro K a δ ε hK ha hδ hε
  have he : 0 < ε / 8 := by positivity
  obtain ⟨m, hm, hm1⟩ := height_tail ht ha.1 he
  obtain ⟨K₁, hK₁⟩ := sphere_tail ht (m := m) hδ he
  obtain ⟨K₂, -, hK₂⟩ := hT m δ (ε / 8) hm hδ he
  let K' := max K (max K₁ K₂)
  have k1 : K ≤ K' := le_max_left _ _
  have k2 : K₁ ≤ K' := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : K₂ ≤ K' := (le_max_right _ _).trans (le_max_right _ _)
  have he2 : 0 < ε / 8 / (4 * m + ε / 8) := by positivity
  obtain ⟨R₀, hR₀, hR⟩ := hL K' _ (hK.trans_le k1) he2
  let K'' := max K' (Real.log R₀)
  obtain ⟨l₁, hl₁, a1⟩ := hK₂ K' k3
  obtain ⟨l₂, hl₂, a2⟩ := hK₂ K'' (k3.trans (le_max_left _ _))
  obtain ⟨l₃, hl₃, a3⟩ := hsph K' m (ε / 8) (hK.trans_le k1) hm he
  refine ⟨K', k1, min l₁ (min l₂ l₃), lt_min hl₁ (lt_min hl₂ hl₃), fun l hl => ?_⟩
  have b1 := a1 l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩
  have b2 := a2 l ⟨hl.1, hl.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨hc, -, hs⟩ := a3 l ⟨hl.1, hl.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have key := one_pair hm he hl.1 hp ht hN hc hs hR (far_time hR₀ (le_max_right _ _) b2) (hK₁ K' k2) b1 hm1
  rwa [mul_div_cancel₀ ε (by norm_num : (8 : ℝ) ≠ 0)] at key

/-- **The coupling of the disks with the sphere.** -/
theorem Gap2_of : CriticalFK.P616.Gap2 := fun hT hp hs ht hL _ hN => coupling_of_step (step_of hT hp hs ht hL hN) ht

end CriticalFK.P935

#print axioms CriticalFK.P935.Gap2_of
