import CriticalFK.P615Odd

/-! P615: **the contraction**. The largest difference of the two sides is at most `(1-q)` times itself, so it vanishes. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

variable {R : Reader} {M ε : ℝ} {F : Rim → ℝ≥0∞} {G₁ G₂ : Core → ℝ≥0∞}

theorem per_ae {m : ℝ} (hm : 0 < m) : ∀ᵐ y ∂coreLaw m, per y = m := by
  haveI := (P601.E1_marks_of m hm).1
  have h : ∀ᵐ y ∂coreLaw m, S04.CircleLength (circleLen 2 y.1) m :=
    Measure.quasiMeasurePreserving_fst.ae ((P601.E1_marks_of m hm).2.1.mono fun _ h => h.1)
  filter_upwards [h] with y hy
  show (circleLen 2 y.1 univ).toReal = m
  rw [hy.2.1, ENNReal.toReal_ofReal hm.le]

/-- Weight of the lengths of the whole surface. -/
def φ₀ (l : ℝ) : ℝ≥0∞ := (Ioo (1 : ℝ) 2).indicator (fun _ => 1) l
theorem measurable_φ₀ : Measurable φ₀ := measurable_const.indicator measurableSet_Ioo

theorem φ₀_ne (l : ℝ) : φ₀ l ≠ ⊤ := by by_cases h : l ∈ Ioo (1 : ℝ) 2 <;> simp [φ₀, h]

/-- The test at perimeter 1, carried to all perimeters. -/
def famF (F : Rim → ℝ≥0∞) (q : ℝ × Rim) : ℝ≥0∞ := F (shiftRim (Real.log q.1⁻¹) q.2)
def famG (G : Core → ℝ≥0∞) (q : ℝ × Core) : ℝ≥0∞ := G (shiftCore (Real.log q.1⁻¹) q.2)
def famN (G₁ G₂ : Core → ℝ≥0∞) (q : ℝ × Core) : ℝ≥0∞ := famG G₁ q * nmean G₂ (q.1⁻¹ * per q.2)

theorem measurable_famF (h : Measurable F) : Measurable (famF F) :=
  h.comp (measurable_shiftRim_pair.comp ((Real.measurable_log.comp measurable_fst.inv).prodMk measurable_snd))
theorem measurable_famG (h : Measurable G₁) : Measurable (famG G₁) :=
  h.comp (measurable_shiftCore_pair.comp ((Real.measurable_log.comp measurable_fst.inv).prodMk measurable_snd))
theorem measurable_famN (h1 : Measurable G₁) (h2 : Measurable G₂) : Measurable (famN G₁ G₂) :=
  (measurable_famG h1).mul ((measurable_nmean h2).comp (measurable_fst.inv.mul (measurable_per.comp measurable_snd)))

theorem famN_eq (h2 : Measurable G₂) {l : ℝ} (hl : 0 < l) (I : Core) :
    famN G₁ G₂ (l, I) = famG G₁ (l, I) * nmean (fun J => famG G₂ (l, J)) (per I) := by
  show _ * _ = _ * nmean (fun J => G₂ (shiftCore (Real.log l⁻¹) J)) (per I)
  rw [nmean_shift h2 (inv_pos.2 hl)]

theorem fam_test (T : Test M ε F G₁ G₂) {l : ℝ} (hl : 0 < l) :
    Test M (ε / l⁻¹ ^ 2) (fun O => famF F (l, O)) (fun I => famG G₁ (l, I)) (fun I => famG G₂ (l, I)) := T.scale (inv_pos.2 hl)

theorem fam_A (C : CutReader 0) (T : Test M ε F G₁ G₂) {l : ℝ} (hl : 0 < l) :
    A C l (fun O => famF F (l, O)) (fun I => famG G₁ (l, I)) (fun I => famG G₂ (l, I)) = ENNReal.ofReal (l ^ 2) * A C 1 F G₁ G₂ := by
  have h := A_scale C T.mF T.m1 T.m2 hl (inv_pos.2 hl)
  rw [inv_mul_cancel₀ hl.ne'] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg l), show l ^ 2 * l⁻¹ ^ 2 = 1 by field_simp, ENNReal.ofReal_one, one_mul]
  rfl

/-- The mean of the second factor over a fresh core is symmetric. -/
theorem pair_int (h1 : Measurable G₁) (h2 : Measurable G₂) {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    ∫⁻ y, famN G₁ G₂ (l, y) ∂coreLaw m = ENNReal.ofReal (m ^ 2) * (nmean G₁ (l⁻¹ * m) * nmean G₂ (l⁻¹ * m)) := by
  have e : ∫⁻ y, famN G₁ G₂ (l, y) ∂coreLaw m = ∫⁻ y, famG G₁ (l, y) * nmean G₂ (l⁻¹ * m) ∂coreLaw m :=
    lintegral_congr_ae ((per_ae hm).mono fun y hy => by show _ * nmean G₂ (l⁻¹ * per y) = _; rw [hy])
  have mG : Measurable fun y => famG G₁ (l, y) := (measurable_famG h1).comp (measurable_const.prodMk measurable_id)
  rw [e, lintegral_mul_const _ mG]
  have h := nmean_shift h1 (inv_pos.2 hl) m
  have h' : nmean (fun I => G₁ (shiftCore (Real.log l⁻¹) I)) m = (∫⁻ y, famG G₁ (l, y) ∂coreLaw m) / ENNReal.ofReal (m ^ 2) := ite_eq_left hm
  rw [← h, h']
  have h0 : ENNReal.ofReal (m ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [← mul_assoc, ENNReal.mul_div_cancel h0 ENNReal.ofReal_ne_top]

theorem split_cells (H : RoundLaw R) (hr : E2_reach) (K : MDuo → ℝ≥0∞) :
    ∫⁻ p, K p ∂markedLaw = ∑' j : Side × List ℕ, ∫⁻ p in At j.1 j.2, K p ∂markedLaw := by
  have mA : ∀ j : Side × List ℕ, NullMeasurableSet (At j.1 j.2) markedLaw := fun j => by
    by_cases h : j.2 = []
    · have : At j.1 j.2 = ∅ := eq_empty_of_forall_notMem fun p hp => cell_mem hp h
      rw [this]; exact MeasurableSet.empty.nullMeasurableSet
    · exact (H.mcell j.1 j.2 h).1
  have hd : Pairwise (Function.onFun (AEDisjoint markedLaw) fun j : Side × List ℕ => At j.1 j.2) := by
    intro i j hij
    refine measure_mono_null ?_ (ae_iff.1 hr)
    intro p hp hn
    exact hij (hn.2.unique hp.1 hp.2)
  rw [← lintegral_iUnion₀ mA hd]
  have hu : (⋃ j : Side × List ℕ, At j.1 j.2) =ᵐ[markedLaw] univ := eventuallyEq_univ.2 (hr.mono fun p hp => mem_iUnion.2 hp.2.exists)
  rw [setLIntegral_congr hu, setLIntegral_univ]

end CriticalFK.P615
