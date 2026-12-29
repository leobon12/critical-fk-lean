import CriticalFK.P357Conv
import MoT.S03A10BC

/-! Reading a field from the tested logarithms of the ball masses: the property `Rec`, its restriction to
smaller windows, its behaviour under constants, and uniqueness. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P357
open P356

theorem asTest_of {U V : Window} (φ : Test U) (h : tsupport φ ⊆ points V) (z : ℂ) :
    asTest V φ z = φ z := congrFun (Lib.N2_3.coe_asTest φ h) z

theorem sum_val {U : Window} (I : Finset ℂ) (f : ℂ → Test U) (z : ℂ) :
    (∑ p ∈ I, f p) z = ∑ p ∈ I, f p z := by
  induction I using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- **Fields are determined by their restrictions to a cover.** -/
theorem glue {U : Window} {ι : Type} (V : ι → Window) (hV : ∀ i, V i ≤ U)
    (hc : ∀ z ∈ points U, ∃ i, z ∈ points (V i)) (g g' : Fld U)
    (h : ∀ i, restrictField (V i) g = restrictField (V i) g') : g = g' := by
  refine MoT.S03S2.fext fun φ => ?_
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric φ.hasCompactSupport.isCompact
    (fun i => (V i).isOpen) fun z hz => mem_iUnion.2 (hc z (φ.tsupport_subset hz))
  have hs : ∀ z, asTest ⊤ φ z = φ z := asTest_of φ (subset_univ _)
  have hts : tsupport (fun z => asTest ⊤ φ z) = tsupport fun z => φ z := by simp only [hs]
  obtain ⟨I, τ, hI, hτ⟩ := MoT.S03A10B.split_test (asTest ⊤ φ) hδ
  have h1 : ∀ p ∈ I, ∃ i, tsupport (fun z => τ p z) ⊆ points (V i) := fun p hp => by
    obtain ⟨i, hi⟩ := H p (hts ▸ hI p hp)
    exact ⟨i, (τ p).tsupport_subset.trans hi⟩
  have hφ : φ = ∑ p ∈ I, asTest U (τ p) := by
    refine TestFunction.ext fun z => ?_
    rw [sum_val, ← hs, hτ z]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨i, hi⟩ := h1 p hp
    exact (asTest_of _ (hi.trans (hV i)) z).symm
  rw [hφ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨i, hi⟩ := h1 p hp
  have e : asTest U (asTest (V i) (τ p)) = asTest U (τ p) := by
    refine congrArg _ (funext fun z => asTest_of _ hi z)
  have h2 := congrArg (fun k : Fld (V i) => k (asTest (V i) (τ p))) (h i)
  simp only [MoT.S03F1.restrict_eval (hV i), e] at h2
  exact h2

/-- One countable family of tests which determines the fields on all windows. -/
theorem exists_fam : ∃ fam : ℕ → PlaneTest, ∀ (V : Window) (g g' : Fld V),
    (∀ j, tsupport (fun z => fam j z) ⊆ points V → g (asTest V (fam j)) = g' (asTest V (fam j))) →
      g = g' := by
  obtain ⟨b, hbo, hb⟩ := exists_basis_seq
  let w : ℕ → Window := fun n => ⟨b n, hbo n⟩
  choose e he using fun n => MoT.S03A10B.exists_sep (w n)
  let fam : ℕ × ℕ × ℕ → PlaneTest := fun i => asTest ⊤ (e i.1 i.2)
  have hf : ∀ i z, fam i z = e i.1 i.2 z := fun i => asTest_of _ (subset_univ _)
  refine ⟨fun j => fam ((Denumerable.eqv (ℕ × ℕ × ℕ)).symm j), fun V g g' h => ?_⟩
  have h' : ∀ i, tsupport (fun z => fam i z) ⊆ points V →
      g (asTest V (fam i)) = g' (asTest V (fam i)) := fun i => by
    have := h (Denumerable.eqv (ℕ × ℕ × ℕ) i)
    simpa only [Equiv.symm_apply_apply] using this
  refine glue (fun n : {n // b n ⊆ points V} => w n.1) (fun n => n.2) (fun z hz => ?_) g g'
    fun n => he n.1 _ _ fun k => ?_
  · obtain ⟨n, hn, hs⟩ := hb z (points V) V.isOpen hz
    exact ⟨⟨n, hs⟩, hn⟩
  · have hle : w n.1 ≤ V := n.2
    rw [MoT.S03F1.restrict_eval hle, MoT.S03F1.restrict_eval hle]
    have e1 : (fun z => fam (n.1, k) z) = fun z => e n.1 k z := funext (hf (n.1, k))
    have := h' (n.1, k) (by rw [e1]; exact (e n.1 k).tsupport_subset.trans n.2)
    rwa [show (⇑(fam (n.1, k)) : ℂ → ℝ) = ⇑(e n.1 k) from e1] at this

def fam : ℕ → PlaneTest := exists_fam.choose

theorem fam_sep {V : Window} {g g' : Fld V}
    (h : ∀ j, tsupport (fun z => fam j z) ⊆ points V → g (asTest V (fam j)) = g' (asTest V (fam j))) :
    g = g' := exists_fam.choose_spec V g g' h

/-- The integrand of the tested reader. -/
def rd (μ : Measure ℂ) (η : ℝ) (j : ℕ) (z : ℂ) : ℝ := fam j z * S16.logBallReader μ m0 η z

/-- The field `g` is read from `μ` along the radii `η`. -/
def Rec (η : ℕ → ℝ) (V : Window) (μ : Measure ℂ) (g : Fld V) : Prop :=
  ∀ j, tsupport (fun z => fam j z) ⊆ points V →
    (∀ᶠ k in atTop, Integrable (rd μ (η k) j)) ∧
    Tendsto (fun k => ∫ z, rd μ (η k) j z) atTop (𝓝 (g (asTest V (fam j))))

variable {η : ℕ → ℝ} {U V : Window} {μ : Measure ℂ}

theorem Rec.unique {g g' : Fld V} (h : Rec η V μ g) (h' : Rec η V μ g') : g = g' :=
  fam_sep fun j hj => tendsto_nhds_unique (h j hj).2 (h' j hj).2

/-- Small balls about the support stay in a compact part of the window. -/
theorem room (hη : ∀ k, 0 < η k) (h0 : Tendsto η atTop (𝓝 0)) {j : ℕ}
    (hj : tsupport (fun z => fam j z) ⊆ points V) :
    ∀ᶠ k in atTop, ∀ z ∈ tsupport (fun z => fam j z), Metric.closedBall z (η k / 4) ⊆ points V := by
  obtain ⟨δ, hδ, H⟩ := (fam j).hasCompactSupport.isCompact.exists_cthickening_subset_open V.isOpen hj
  filter_upwards [h0.eventually (gt_mem_nhds hδ)] with k hk z hz
  refine (Metric.closedBall_subset_cthickening hz _).trans ((Metric.cthickening_mono ?_ _).trans H)
  linarith [hη k]

theorem Rec.restrict (hη : ∀ k, 0 < η k) (h0 : Tendsto η atTop (𝓝 0)) {g : Fld U} (hVU : V ≤ U)
    (h : Rec η U μ g) : Rec η V (μ.restrict (points V)) (restrictField V g) := by
  intro j hj
  have h1 := h j (hj.trans hVU)
  have he : ∀ᶠ k in atTop, rd (μ.restrict (points V)) (η k) j = rd μ (η k) j := by
    filter_upwards [room hη h0 hj] with k hk
    funext z
    by_cases hz : z ∈ tsupport fun z => fam j z
    · simp only [rd, S16.logBallReader]
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        inter_eq_left.2 (Metric.ball_subset_closedBall.trans (hk z hz))]
    · have : fam j z = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [rd, rd, this, zero_mul, zero_mul]
  refine ⟨?_, ?_⟩
  · filter_upwards [he, h1.1] with k a b
    rwa [a]
  · rw [MoT.S03F1.restrict_eval hVU, show asTest U (asTest V (fam j)) = asTest U (fam j) from
      congrArg _ (funext fun z => asTest_of _ hj z)]
    refine h1.2.congr' ?_
    filter_upwards [he] with k a
    rw [a]

theorem Rec.shift (hη : ∀ k, 0 < η k) (h0 : Tendsto η atTop (𝓝 0)) {g : Fld V}
    (hμ : S01.GoodChaos V μ) (c : ℝ) (h : Rec η V μ g) :
    Rec η V (ENNReal.ofReal (Real.exp (2 * c)) • μ) (shift g c) := by
  intro j hj
  have h1 := h j hj
  have he : ∀ᶠ k in atTop, rd (ENNReal.ofReal (Real.exp (2 * c)) • μ) (η k) j =
      fun z => rd μ (η k) j z + c * fam j z := by
    filter_upwards [room hη h0 hj] with k hk
    funext z
    by_cases hz : z ∈ tsupport fun z => fam j z
    · have a1 : μ (Metric.ball z (η k / 4)) ≠ ⊤ := ((measure_mono Metric.ball_subset_closedBall).trans_lt
        (hμ.1.2 _ (isCompact_closedBall _ _) (hk z hz))).ne
      have a2 : 0 < μ (Metric.ball z (η k / 4)) := hμ.2.2 _ Metric.isOpen_ball
        (Metric.ball_subset_closedBall.trans (hk z hz)) (Metric.nonempty_ball.2 (by linarith [hη k]))
      have a3 := ENNReal.toReal_pos a2.ne' a1
      simp only [rd, S16.logBallReader, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      rw [Real.log_mul (Real.exp_ne_zero _) a3.ne', Real.log_exp]
      ring
    · have : fam j z = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [rd, rd, this, zero_mul, zero_mul, mul_zero, add_zero]
  have hi : Integrable fun z => c * fam j z :=
    ((fam j).contDiff.continuous.integrable_of_hasCompactSupport (fam j).hasCompactSupport).const_mul c
  refine ⟨?_, ?_⟩
  · filter_upwards [he, h1.1] with k a b
    rw [a]; exact b.add hi
  · rw [MoT.S03F1.shift_eval, show ∫ z, asTest V (fam j) z = ∫ z, fam j z from
      integral_congr_ae (ae_of_all _ fun z => asTest_of _ hj z), ← integral_const_mul]
    refine (h1.2.add_const (∫ z, c * fam j z)).congr' ?_
    filter_upwards [he, h1.1] with k a b
    rw [a, integral_add b hi]

end CriticalFK.P357
