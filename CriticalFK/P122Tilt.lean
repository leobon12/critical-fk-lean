import CriticalFK.P122Walk
import CriticalFK.P95Ballot

/-! Under the endpoint tilt the semicircle averages, read downwards from the line `2i`,
are a centred walk of variance two up to the endpoint: the visit bound for them. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric HigherDimLFPP
open scoped ENNReal NNReal Classical RealInnerProductSpace

namespace CriticalFK.P122
open CriticalFK.P95 CriticalFK.S04

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex 2 → Ω → ℝ}

/-- The endpoint tilt of an event of the first `n` levels. -/
lemma endpoint_tilt_eq (hW : HigherDimLFPP.IsWhiteNoise P W) (s : ℕ → WhiteNoiseIndex 2)
    (f : WhiteNoiseIndex 2) (n : ℕ) (hs : SubcriticalLimit.Mx.IsWalk s n)
    (hf : ∀ i ≤ n, ⟪s i, f⟫ = 0) {E : Set (ℕ → ℝ)} (hE : MeasurableSet E)
    (hdep : ∀ c d : ℕ → ℝ, (∀ i ≤ n, c i = d i) → (c ∈ E ↔ d ∈ E)) :
    (P06.endpointTilt P W s f n)
      ((fun ω (i : ℕ) => 2 * (i : ℝ) - W (P06.semicircleVector s f i) ω) ⁻¹' E) =
    P ((fun ω (i : ℕ) => -(√2 * W (s i) ω) - W f ω - ‖f‖ ^ 2) ⁻¹' E) := by
  let g : (WhiteNoiseIndex 2 → ℝ) → ℕ → ℝ := fun z i => 2 * (i : ℝ) - z (P06.semicircleVector s f i)
  have hg : Measurable g := measurable_pi_iff.2 fun i =>
    measurable_const.sub (measurable_pi_apply _)
  have hmap := congrArg (fun μ : Measure (WhiteNoiseIndex 2 → ℝ) => μ (g ⁻¹' E))
    (P06.noise_tilt_map hW (P06.semicircleVector s f n))
  rw [Measure.map_apply (measurable_pi_iff.2 hW.measurable) (hg hE),
    Measure.map_apply (measurable_pi_iff.2 fun u => (hW.measurable u).add_const _) (hg hE)] at hmap
  refine Eq.trans hmap (measure_congr ?_)
  filter_upwards [ae_all_iff.2 fun i => hW.add_ae (√2 • s i) f,
    ae_all_iff.2 fun i => hW.smul_ae √2 (s i)] with ω hadd hsmul
  refine propext (hdep _ _ fun i hi => ?_)
  simp only [g]
  rw [P06.inner_semicircleVector hs hf hi le_rfl, min_eq_left hi]
  simp only [P06.semicircleVector, hadd, hsmul]
  ring

/-- The shifted walk satisfies the hypotheses of the visit bound. -/
lemma isWalkTo_noise (hW : HigherDimLFPP.IsWhiteNoise P W) {s : ℕ → WhiteNoiseIndex 2}
    {f : WhiteNoiseIndex 2} (hs : ∀ n, SubcriticalLimit.Mx.IsWalk s n)
    (hf : ∀ i, ⟪s i, f⟫ = 0) (b : ℝ) (N : ℕ) :
    IsWalkTo P (fun m ω => -(√2 * W (s (m + 5)) ω) - W f ω - ‖f‖ ^ 2 + b) N := by
  have hin : ∀ i j, ⟪s i, s j⟫ = ((min i j : ℕ) : ℝ) := fun i j =>
    hs (max i j) i (le_max_left _ _) j (le_max_right _ _)
  have hd : ∀ m ω, (-(√2 * W (s (m + 1 + 5)) ω) - W f ω - ‖f‖ ^ 2 + b) -
      (-(√2 * W (s (m + 5)) ω) - W f ω - ‖f‖ ^ 2 + b) =
      -√2 * (W (s (m + 1 + 5)) ω - W (s (m + 5)) ω) := fun m ω => by ring
  have hnorm : ∀ m, ‖s (m + 1 + 5) - s (m + 5)‖ ^ 2 = 1 := fun m => by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      hin, hin, hin, hin, min_self, min_self, min_eq_right (by omega), min_eq_left (by omega)]
    push_cast; ring
  refine ⟨fun m => ?_, fun m _ => ?_, fun m _ => ?_⟩
  · exact ((((hW.measurable _).const_mul √2).neg.sub (hW.measurable f)).sub_const _).add_const b
  · simp only [hd]
    have h1 := (hW.hasLaw_sub (s (m + 1 + 5)) (s (m + 5)))
    rw [hnorm] at h1
    have h2 := gaussianReal_map_const_mul (μ := 0) (v := (1 : ℝ).toNNReal) (-√2)
    rw [← h1.map_eq, Measure.map_map (measurable_const_mul _)
      (show Measurable fun ω => W (s (m + 1 + 5)) ω - W (s (m + 5)) ω from
        (hW.measurable _).sub (hW.measurable _))] at h2
    refine Eq.trans h2 ?_
    congr 1
    · simp
    · ext; simp
  · simp only [hd]
    let F₁ : Option ℕ → WhiteNoiseIndex 2 := fun o => o.elim f fun i => s (min i m + 5)
    let F₂ : Unit → WhiteNoiseIndex 2 := fun _ => s (m + 1 + 5) - s (m + 5)
    have h := hW.indepFun_of_inner_eq_zero F₁ F₂ fun o _ => by
      cases o with
      | none =>
        simp only [F₁, F₂, Option.elim, inner_sub_right]
        rw [real_inner_comm, hf, real_inner_comm, hf, sub_zero]
      | some i =>
        simp only [F₁, F₂, Option.elim, inner_sub_right, hin]
        rw [show min (min i m + 5) (m + 1 + 5) = min i m + 5 by omega,
          show min (min i m + 5) (m + 5) = min i m + 5 by omega, sub_self]
    have h2 := h.comp
      (φ := fun (v : Option ℕ → ℝ) (i : ℕ) => -(√2 * v (some i)) - v none - ‖f‖ ^ 2 + b)
      (ψ := fun v : Unit → ℝ => -√2 * v ())
      (measurable_pi_iff.2 fun i => by fun_prop)
      (show Measurable fun v : Unit → ℝ => -√2 * v () from
        (measurable_pi_apply (X := fun _ : Unit => ℝ) ()).const_mul _)
    refine h2.congr (Eventually.of_forall fun ω => ?_) ?_
    · funext i; rfl
    · filter_upwards [hW.sub_ae (s (m + 1 + 5)) (s (m + 5))] with ω hω
      simp only [Function.comp_apply, F₂, hω]

/-- The heights above the barrier along the averages at `x`, from level five on. -/
def heights (y : ℝ) (c : ℕ → ℝ) (m : ℕ) : ℝ := 2 * ((m + 5 : ℕ) : ℝ) - c (m + 5) + y

lemma measurable_heights (y : ℝ) : Measurable (heights y) :=
  measurable_pi_iff.2 fun m => show Measurable fun c : ℕ → ℝ => 2 * ((m + 5 : ℕ) : ℝ) - c (m + 5) + y
    by fun_prop

/-- **Visits under the endpoint tilt.** -/
theorem tilt_visits {x : ℝ} (hx : x ∈ enlargedInterval) (n : ℕ) (y : ℝ) {B l a : ℝ}
    (hB : 0 ≤ B) (hl : 0 < l) (hl1 : l ≤ 1) (ha : l * a ≤ B) (k : ℕ) :
    gaussianTilt 1 ((n + 5 : ℕ) : ℝ) x
        (path x ⁻¹' {c | k ≤ cnt a (n + 1) (heights y c)}) ≤
      ENNReal.ofReal (Real.exp 1 * MM * Real.exp (-(rate B l * k))) := by
  obtain ⟨κ, hκ⟩ := (HigherDimLFPP.field_exists_impl 2 (by norm_num)).1
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise 2
  obtain ⟨s, f, hv, -, hwalk, horth⟩ := walk hκ (abs_le.2 hx)
  have := hW.isProbabilityMeasure
  have hE : MeasurableSet {c : ℕ → ℝ | k ≤ cnt a (n + 1) (heights y c)} :=
    ((measurable_cnt a (n + 1)).comp (measurable_heights y)) (measurableSet_Ici (a := k))
  rw [tilt_eq hW hκ x (n + 5) hv hE]
  let E' : Set (ℕ → ℝ) := {d | k ≤ cnt a (n + 1) fun m => d (m + 5) + y}
  have hE' : MeasurableSet E' := ((measurable_cnt a (n + 1)).comp (measurable_pi_iff.2 fun m =>
    (show Measurable fun d : ℕ → ℝ => d (m + 5) + y by fun_prop))) (measurableSet_Ici (a := k))
  have h1 := endpoint_tilt_eq hW s f (n + 5) (hwalk _) (fun i _ => horth i) hE' fun c d h => by
    simp only [E', mem_ofPred_eq]
    rw [cnt_congr fun i hi => by rw [h (i + 5) (by omega)]]
  refine (le_of_eq h1).trans ?_
  exact visits_le (isWalkTo_noise hW hwalk horth y n) hB hl hl1 ha k

end CriticalFK.P122
