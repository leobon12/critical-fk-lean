import CriticalFK.P1379
import CriticalFK.P472Links
import CriticalFK.P754Meas
import CriticalFK.P151Readout
import CriticalFK.P654Tree
import CriticalFK.P1179Seen

/-! P1376: facts which hold for almost every pair of fans: the jump times of every node are dense
in its life, no jump has the size of a rational cutoff, and only finitely many children are large. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1376
open S48 S07 P1153 P1178

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The intrinsic clock for the path of a typical step. -/
theorem split_clock : ∀ᵐ v ∂uniformSplitLaw 1, IntrinsicClock v := by
  have h : uniformSplitLaw 1 {v : CornerPath | IntrinsicClock v}ᶜ = 0 := by
    have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) :=
      (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
    rw [uniformSplitLaw, Measure.bind_apply P754.measurableSet_clock.compl hk.aemeasurable]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_).trans lintegral_zero
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := by
      constructor
      · simpa using hu.1
      · simpa using hu.2
    have h1 : {v : CornerPath | IntrinsicClock v} ∈ ae (cornerLaw (1 * u, 1 * (1 - u))) :=
      (P151.corner_readouts hz).mono fun v hv => hv.1
    exact mem_ae_iff.1 h1
  exact mem_ae_iff.2 h

theorem fan_clock {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ z ∂Φ.law, ∀ a, IntrinsicClock (Φ.path z a) := by
  have h1 := split_clock
  rw [← (P488.path_law h.1).map_eq] at h1
  exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable
    ((P660.node_law h a).ae_le (ae_of_ae_map h.1.2.2.1.aemeasurable h1))

/-- Before each jump time of the scaled path there are jump times. -/
theorem jumps_before {v : CornerPath} (hv : CornerRegular v) (hI : IntrinsicClock v) {L : ℝ}
    (hL : 0 < L) {u τ : ℝ≥0} (hu : u < τ) (hτ : G (P661.limPath v L) τ ≠ 0) :
    ∃ σ ∈ Ioo u τ, G (P661.limPath v L) σ ≠ 0 := by
  obtain ⟨n, b, hn⟩ := P1379.jump_of_ne hv hτ
  have hJ : IsJump v (Real.toNNReal L⁻¹ * τ, b) := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨n, hn⟩
  have hc : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hcL : Real.toNNReal L⁻¹ * Real.toNNReal L = 1 := by
    rw [← Real.toNNReal_mul (inv_pos.2 hL).le, inv_mul_cancel₀ hL.ne', Real.toNNReal_one]
  obtain ⟨w, ⟨h1, h2⟩, h3⟩ := P472.jumps_dense hI .left (mul_lt_mul_of_pos_left hu hc) hJ.2.1
  have hw : Real.toNNReal L⁻¹ * (Real.toNNReal L * w) = w := by rw [← mul_assoc, hcL, one_mul]
  refine ⟨Real.toNNReal L * w, ⟨?_, ?_⟩, ?_⟩
  · rw [← hw] at h1; exact lt_of_mul_lt_mul_left h1 zero_le
  · rw [← hw] at h2; exact lt_of_mul_lt_mul_left h2 zero_le
  · obtain ⟨m, hm⟩ := ((P142.isJumpEnumeration.2 v).1 _).1 h3
    have h4 := P1379.jump_at hv hL (τ := Real.toNNReal L * w) (b := .left) (by rw [hw]; exact hm)
    rw [← abs_pos, h4]
    exact mul_pos hL (P660.jump_pos (by rw [hm]; rfl))

/-- The length of the pair is diffuse. -/
theorem length_avoids {Φ : FanSpace T Z} (h : IsFan Φ) (s : Bool) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ q ∂pairFanLaw Φ, ∀ a n,
      q.1 * (Φ.size (q.2 s) a * jumpSize (Φ.path (q.2 s) a) n) ≠ c := by
  have := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have hd : NullSingletonClass mixedLength := P661.mixedLength_diffuse
  have key : ∀ (l : List (List ℕ × ℕ)), ∀ᵐ q ∂pairFanLaw Φ,
      q.1 * P661.sizeOf Φ l (q.2 s) ≠ c := fun l => by
    have m0 : Measurable (P661.sizeOf Φ l) := by
      unfold P661.sizeOf
      induction l with
      | nil => exact measurable_const
      | cons e l ih =>
        simp only [List.map_cons, List.prod_cons]
        exact ((P156.measurable_jumpSize e.2).comp (h.1.2.2.1.comp (h.2.2.2.2.1 e.1))).mul ih
    have hS : MeasurableSet {q : ℝ × (Bool → Z) | q.1 * P661.sizeOf Φ l (q.2 s) = c} :=
      (measurable_fst.mul (m0.comp ((measurable_pi_apply s).comp measurable_snd)))
        (measurableSet_singleton c)
    have h1 : (mixedLength.prod (Measure.pi fun _ : Bool => Φ.law))
        {q | q.1 * P661.sizeOf Φ l (q.2 s) = c} = 0 := by
      rw [Measure.prod_apply_symm hS]
      refine (lintegral_congr fun f => ?_).trans lintegral_zero
      refine measure_mono_null (t := {c / P661.sizeOf Φ l (f s)}) (fun r hr => ?_) (measure_singleton _)
      have hr' : r * P661.sizeOf Φ l (f s) = c := hr
      have hF0 : P661.sizeOf Φ l (f s) ≠ 0 := by
        rintro h0; rw [h0, mul_zero] at hr'; exact hc.ne hr'
      exact (eq_div_iff hF0).2 hr'
    exact measure_eq_zero_iff_ae_notMem.1 h1
  filter_upwards [ae_all_iff.2 key] with q hq a n
  obtain ⟨l, hl⟩ := P661.size_list Φ (q.2 s) a []
  have h1 := hq (l ++ [(a, n)])
  unfold P661.sizeOf at h1 hl
  rw [List.map_append, List.prod_append, ← hl] at h1
  simpa using h1

/-- All that is asked of the pair of fans. -/
structure Typical (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) : Prop where
  pair : RegularPair Φ q
  clock : ∀ s a, IntrinsicClock (Φ.path (q.2 s) a)
  long : ∀ s (κ : ℚ), 0 < κ → ∀ a n, q.1 * (Φ.size (q.2 s) a * jumpSize (Φ.path (q.2 s) a) n) ≠ κ
  unit : ∀ s (κ : ℚ), 0 < κ → ∀ a n, Φ.size (q.2 s) a * jumpSize (Φ.path (q.2 s) a) n ≠ κ

theorem typical_ae [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ q ∂pairFanLaw Φ, Typical Φ q := by
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have side : ∀ {p : Z → Prop}, (∀ᵐ z ∂Φ.law, p z) → ∀ᵐ q ∂pairFanLaw Φ, ∀ s, p (q.2 s) :=
    fun {p} h => ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae h)
  have h1 : ∀ᵐ q ∂pairFanLaw Φ, ∀ s (κ : ℚ), 0 < κ → ∀ a n,
      q.1 * (Φ.size (q.2 s) a * jumpSize (Φ.path (q.2 s) a) n) ≠ κ :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun κ => by
      by_cases hκ : 0 < κ
      · exact (length_avoids h s (show (0:ℝ) < κ by exact_mod_cast hκ)).mono fun q hq _ => hq
      · exact Eventually.of_forall fun q hq => absurd hq hκ
  have h2 : ∀ᵐ z ∂Φ.law, ∀ κ : ℚ, 0 < κ → ∀ a n, Φ.size z a * jumpSize (Φ.path z a) n ≠ κ :=
    ae_all_iff.2 fun κ => by
      by_cases hκ : 0 < κ
      · exact (P1311.size_avoids h (show (0:ℝ) < κ by exact_mod_cast hκ)).mono fun q hq _ => hq
      · exact Eventually.of_forall fun q hq => absurd hq hκ
  filter_upwards [regularPair_ae h, side (fan_clock h), h1, side h2] with q q1 q2 q3 q4
  exact ⟨q1, q2, q3, q4⟩

/-- Only finitely many children of a cell are large, also after the closure of the disk. -/
theorem children_small {Φ : FanSpace T Z} {z : Z} (hg : ∀ a, P660.GoodStep T (Φ.node z a))
    (hR : ∀ a, Φ.path z a ∈ P660.RankSet) (e : S08.SphereClosureMap) (a : List ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    {i | ¬ I01.Small ε (S08.closureExtension e '' (Φ.view z (a ++ [i]) '' closedBall 0 1))}.Finite := by
  have hch : ∀ a i, P485.Chart (T.map (Φ.node z a) (bySize (Φ.path z a) i)) := fun a i =>
    P485.map_chart (hg a).1 ((hg a).1.2.2.2.2.2.2.2.2.1 _ ((hg a).2.2 i))
  have hf : ∀ a ε, 0 < ε → {i | ENNReal.ofReal ε ≤ ediam
      (T.map (Φ.node z a) (bySize (Φ.path z a) i) '' closedBall 0 1)}.Finite := by
    intro a ε hε
    have hreg : CornerRegular (Φ.path z a) := (hg a).1.2.2.1.1
    have hinj := (P910.bySize_spec hreg.2.1 (hR a)).1
    have h1 := (hg a).1.2.2.2.2.2.2.2.2.2.2.2.2.1 ε hε
    refine Finite.of_finite_image (f := bySize (Φ.path z a)) (h1.subset ?_) hinj.injOn
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨(hg a).1.2.2.2.2.2.2.2.2.1 _ ((hg a).2.2 i), ?_⟩
    have hb : Bornology.IsBounded (T.map (Φ.node z a) (bySize (Φ.path z a) i) '' closedBall 0 1) :=
      isBounded_closedBall.subset (hch a i).closed.image_subset
    change ε ≤ (ediam _).toReal
    exact (ENNReal.ofReal_le_iff_le_toReal hb.ediam_ne_top).1 hi
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous e.continuous) ε hε
  refine (P654.cell_children_finite Φ z hch hf a hδ).subset fun i hi => ?_
  by_contra hn
  refine hi ?_
  have hc : P485.Chart (Φ.view z (a ++ [i])) := P654.viewFrom_chart Φ z hch [] _
  have hd : ediam (Φ.view z (a ++ [i]) '' closedBall 0 1) < ENNReal.ofReal δ := not_le.1 hn
  rintro _ ⟨u, hu1, rfl⟩ _ ⟨w, hw1, rfl⟩
  have hu2 := hc.closed.image_subset hu1
  have hw2 := hc.closed.image_subset hw1
  unfold S08.closureExtension
  rw [dite_eq_left hu2, dite_eq_left hw2]
  refine hu ?_
  have h3 := (edist_le_ediam_of_mem hu1 hw1).trans_lt hd
  rw [edist_dist] at h3
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).1 h3

end CriticalFK.P1376
#print axioms CriticalFK.P1376.typical_ae
#print axioms CriticalFK.P1376.children_small
#print axioms CriticalFK.P1376.jumps_before
