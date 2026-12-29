import CriticalFK.P35Barrier
import CriticalFK.P35Bridge
import CriticalFK.P35Paths
import CriticalFK.P35Markov

/-! P35: a path on the line glued from a left tail, a middle piece on `[-T,T]` and a right tail; the event that a middle
piece is good for almost all tails below the barrier `K`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.Pf.S24_N7

/-- The left tail `p.1`, the middle piece `p.2.1` on `[0,2T]`, the right tail `p.2.2`. -/
def glue (T : ℝ≥0) (p : HalfPath × HalfPath × HalfPath) : C(ℝ, ℝ) :=
  ⟨fun t => p.1 (-(t + T)).toNNReal - p.1 0 + p.2.1 (min (t + T).toNNReal (2 * T)) + p.2.2 (t - T).toNNReal - p.2.2 0, by fun_prop⟩

theorem glue_apply (T : ℝ≥0) (p : HalfPath × HalfPath × HalfPath) (t : ℝ) : glue T p t =
    p.1 (-(t + T)).toNNReal - p.1 0 + p.2.1 (min (t + T).toNNReal (2 * T)) + p.2.2 (t - T).toNNReal - p.2.2 0 := rfl

theorem measurable_glue (T : ℝ≥0) : Measurable (glue T) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h1 (s : ℝ≥0) : Measurable fun p : HalfPath × HalfPath × HalfPath => p.1 s := (measurable_eval s).comp measurable_fst
  have h2 (s : ℝ≥0) : Measurable fun p : HalfPath × HalfPath × HalfPath => p.2.1 s := (measurable_eval s).comp measurable_snd.fst
  have h3 (s : ℝ≥0) : Measurable fun p : HalfPath × HalfPath × HalfPath => p.2.2 s := (measurable_eval s).comp measurable_snd.snd
  exact ((((h1 _).sub (h1 _)).add (h2 _)).add (h3 _)).sub (h3 _)

theorem glue_stop (T : ℝ≥0) (l x r : HalfPath) : glue T (l, stopPath (2 * T) x, r) = glue T (l, x, r) := by
  ext t
  rw [glue_apply, glue_apply]
  change _ + x (min (min _ _) _) + _ - _ = _
  rw [min_eq_left (min_le_right _ _)]

/-- Inside the window only the middle piece is seen. -/
theorem glue_mid (T : ℝ≥0) (p : HalfPath × HalfPath × HalfPath) {t : ℝ} (h1 : -(T : ℝ) ≤ t) (h2 : t ≤ T) :
    glue T p t = p.2.1 (t + T).toNNReal := by
  have h3 : (t + T).toNNReal ≤ 2 * T := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
  rw [glue_apply, Real.toNNReal_of_nonpos (by linarith : -(t + T) ≤ 0), Real.toNNReal_of_nonpos (by linarith : t - T ≤ 0),
    min_eq_left h3]
  ring

theorem glue_left (T : ℝ≥0) (p : HalfPath × HalfPath × HalfPath) (h0 : p.1 0 = p.2.1 0) {t : ℝ} (h : t < -(T : ℝ)) :
    glue T p t = p.1 (-(T : ℝ) - t).toNNReal := by
  rw [glue_apply, Real.toNNReal_of_nonpos (by linarith : t + T ≤ 0),
    Real.toNNReal_of_nonpos (by linarith [NNReal.coe_nonneg T] : t - T ≤ 0), min_eq_left zero_le, h0,
    show -(t + T) = -(T : ℝ) - t by ring]
  ring

theorem glue_right (T : ℝ≥0) (p : HalfPath × HalfPath × HalfPath) (h0 : p.2.2 0 = p.2.1 (2 * T)) {t : ℝ} (h : (T : ℝ) < t) :
    glue T p t = p.2.2 (t - T).toNNReal := by
  have h3 : 2 * T ≤ (t + T).toNNReal := by
    rw [Real.le_toNNReal_iff_coe_le (by linarith [NNReal.coe_nonneg T])]; push_cast; linarith
  rw [glue_apply, Real.toNNReal_of_nonpos (by linarith [NNReal.coe_nonneg T] : -(t + T) ≤ 0), min_eq_right h3, h0]
  ring

/-- A pair of paths below `B`, seen from the time `-T`. -/
theorem shift_depth (T : ℝ≥0) (B : ℝ) (z : HalfPath × HalfPath) :
    shiftC T (depth B z) = glue T (refl B z.2, refl B z.1, refl B (S04L1.shiftPath (2 * T) z.1)) := by
  ext t
  change B - (z.1 (t + T).toNNReal + z.2 (-(t + T)).toNNReal - z.2 0) =
    B - z.2 (-(t + T)).toNNReal - (B - z.2 0) + (B - z.1 (min (t + T).toNNReal (2 * T))) +
      (B - z.1 (2 * T + (t - T).toNNReal)) - (B - z.1 (2 * T + 0))
  have key : z.1 (min (t + T).toNNReal (2 * T)) + z.1 (2 * T + (t - T).toNNReal) = z.1 (t + T).toNNReal + z.1 (2 * T) := by
    rcases le_total t T with h | h
    · have h3 : (t + T).toNNReal ≤ 2 * T := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
      rw [min_eq_left h3, Real.toNNReal_of_nonpos (by linarith : t - T ≤ 0), add_zero]
    · have h3 : 2 * T ≤ (t + T).toNNReal := by
        rw [Real.le_toNNReal_iff_coe_le (by linarith [NNReal.coe_nonneg T])]; push_cast; linarith
      have h4 : 2 * T + (t - T).toNNReal = (t + T).toNNReal := by
        apply NNReal.eq
        push_cast
        rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith [NNReal.coe_nonneg T])]; ring
      rw [min_eq_right h3, h4]; ring
  rw [add_zero]
  linarith

/-- The tail below `K` from the height `c`. -/
def tail (K c : ℝ) (w : Fin 3 → HalfPath) : HalfPath := refl K (fullPath (axis (K - c)) w)

theorem measurable_tail_comp (K : ℝ) {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → Fin 3 → HalfPath} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => tail K (f a) (g a) := by
  have h1 := axis_measurable.comp (hf.const_sub K)
  have h2 := measurable_fullPath_comp h1 hg
  have h3 := (measurable_refl K).comp h2
  exact h3

theorem tail_zero {K c : ℝ} (h : c ≤ K) {w : Fin 3 → HalfPath} (hw : ∀ i, w i 0 = 0) : tail K c w 0 = c := by
  change K - MoT.Pf.S01_E2.nrm (fun i => axis (K - c) i + w i 0) = c
  simp only [hw, add_zero]
  rw [nrm_axis (sub_nonneg.2 h)]; ring

/-- The glued path from a middle piece and the two noises. -/
def glued (K : ℝ) (T : ℝ≥0) (p : HalfPath × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath))) : C(ℝ, ℝ) :=
  glue T (tail K (p.1 0) p.2.1, p.1, tail K (p.1 (2 * T)) p.2.2)

theorem measurable_glued (K : ℝ) (T : ℝ≥0) : Measurable (glued K T) := by
  have f0 : Measurable fun p : HalfPath × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) => p.1 := measurable_fst
  have f1 : Measurable fun p : HalfPath × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) => p.2.1 := measurable_snd.fst
  have f2 : Measurable fun p : HalfPath × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) => p.2.2 := measurable_snd.snd
  have h1 := measurable_tail_comp K ((measurable_eval 0).comp f0) f1
  have h2 := measurable_tail_comp K ((measurable_eval (2 * T)).comp f0) f2
  have h3 := (measurable_glue T).comp (h1.prodMk (f0.prodMk h2))
  exact h3

/-- The middle pieces for which almost all tails avoid `N`. -/
def Good (K : ℝ) (T : ℝ≥0) (N : Set C(ℝ, ℝ)) : Set HalfPath := {x | ∀ᵐ z ∂V3.prod V3, glued K T (x, z) ∉ N}

theorem measurableSet_Good (K : ℝ) (T : ℝ≥0) {N : Set C(ℝ, ℝ)} (hN : MeasurableSet N) : MeasurableSet (Good K T N) := by
  have h := measurable_measure_prodMk_left (ν := V3.prod V3) (measurable_glued K T hN)
  have e : Good K T N = (fun x => (V3.prod V3) (Prod.mk x ⁻¹' (glued K T ⁻¹' N))) ⁻¹' {0} := by
    ext x
    change (∀ᵐ z ∂V3.prod V3, glued K T (x, z) ∉ N) ↔ (V3.prod V3) _ = 0
    rw [ae_iff]
    simp only [not_not]
    rfl
  rw [e]; exact h (measurableSet_singleton 0)

theorem Good_stop (K : ℝ) (T : ℝ≥0) (N : Set C(ℝ, ℝ)) (x : HalfPath) : stopPath (2 * T) x ∈ Good K T N ↔ x ∈ Good K T N := by
  have e : ∀ z, glued K T (stopPath (2 * T) x, z) = glued K T (x, z) := fun z => by
    unfold glued
    have h1 : stopPath (2 * T) x 0 = x 0 := by change x (min 0 (2 * T)) = _; rw [min_eq_left zero_le]
    have h2 : stopPath (2 * T) x (2 * T) = x (2 * T) := by change x (min (2 * T) (2 * T)) = _; rw [min_self]
    simp only [h1, h2, glue_stop]
  change (∀ᵐ z ∂V3.prod V3, _) ↔ ∀ᵐ z ∂V3.prod V3, _
  simp only [e]

/-- One tail: almost surely for the higher barrier implies almost surely for the lower barrier. -/
theorem tail_lower {K B c : ℝ} (h1 : c < K) (h2 : K < B) {A : Set HalfPath} (hA : MeasurableSet A)
    (h : ∀ᵐ w ∂V3, tail B c w ∈ A) : ∀ᵐ w ∂V3, tail K c w ∈ A := by
  obtain ⟨-, -, -, hp, -, -, -, he⟩ := tail_barrier c K B h1 h2
  have hB : ∀ᵐ x ∂S16.tailLaw B c, x ∈ A := by
    rw [tailLaw_eq]; exact (ae_map_iff (measurable_tailMap B c).aemeasurable hA).2 h
  have hB2 := ae_restrict_of_ae (s := S16.avoidsBarrier K) hB
  rw [he] at hB2
  have hK : ∀ᵐ x ∂S16.tailLaw K c, x ∈ A := (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hp).ne').1 hB2
  rw [tailLaw_eq] at hK
  exact (ae_map_iff (measurable_tailMap K c).aemeasurable hA).1 hK

/-- **The lower barrier is absolutely continuous with respect to the higher one**, for the two tails together. -/
theorem Good_lower {K B : ℝ} (h2 : K < B) (T : ℝ≥0) {N : Set C(ℝ, ℝ)} (hN : MeasurableSet N) {x : HalfPath}
    (h0 : x 0 < K) (hT : x (2 * T) < K) (h : x ∈ Good B T N) : x ∈ Good K T N := by
  have mt (L c : ℝ) : Measurable (tail L c) := measurable_tailMap L c
  have mg : Measurable fun q : HalfPath × HalfPath => glue T (q.1, x, q.2) :=
    (measurable_glue T).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have mS (L L' : ℝ) : MeasurableSet {z : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) |
      glue T (tail L (x 0) z.1, x, tail L' (x (2 * T)) z.2) ∉ N} :=
    (mg.comp (((mt L _).comp measurable_fst).prodMk ((mt L' _).comp measurable_snd))) hN.compl
  have s1 : ∀ᵐ w ∂V3, ∀ᵐ w' ∂V3, glue T (tail B (x 0) w, x, tail B (x (2 * T)) w') ∉ N :=
    (Measure.ae_prod_iff_ae_ae (mS B B)).1 h
  have s2 : ∀ᵐ w ∂V3, ∀ᵐ w' ∂V3, glue T (tail B (x 0) w, x, tail K (x (2 * T)) w') ∉ N := by
    filter_upwards [s1] with w hw
    exact tail_lower hT h2 (A := {y | glue T (tail B (x 0) w, x, y) ∉ N}) ((mg.comp measurable_prodMk_left) hN.compl) hw
  have s3 : ∀ᵐ w' ∂V3, ∀ᵐ w ∂V3, glue T (tail B (x 0) w, x, tail K (x (2 * T)) w') ∉ N :=
    (Measure.ae_ae_comm (p := fun w w' => glue T (tail B (x 0) w, x, tail K (x (2 * T)) w') ∉ N) (mS B K)).1 s2
  have s4 : ∀ᵐ w' ∂V3, ∀ᵐ w ∂V3, glue T (tail K (x 0) w, x, tail K (x (2 * T)) w') ∉ N := by
    filter_upwards [s3] with w' hw
    exact tail_lower h0 h2 (A := {y | glue T (y, x, tail K (x (2 * T)) w') ∉ N}) ((mg.comp measurable_prodMk_right) hN.compl) hw
  exact (Measure.ae_prod_iff_ae_ae (mS K K)).2
    ((Measure.ae_ae_comm (p := fun w w' => glue T (tail K (x 0) w, x, tail K (x (2 * T)) w') ∉ N) (mS K K)).2 s4)

end CriticalFK.P35
