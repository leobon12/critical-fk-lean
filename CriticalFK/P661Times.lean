import CriticalFK.P661Pair
import CriticalFK.P661Path
import CriticalFK.P142Measurable
import CriticalFK.P156Readout

/-! P661: at a fixed positive time the limit paths do not jump: the length of the root has a diffuse law and is independent of the fans. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S07

/-- A regular path is continuous at each time which is not a jump time. -/
theorem side_cont {v : CornerPath} (hv : CornerRegular v) (a : Side) {u : ℝ≥0} (h : ¬ IsJump v (u, a)) :
    ContinuousAt (sidePath v a) u := by
  have hc := P142.cadlag_side v a
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, hc.1 u⟩
  rcases eq_or_ne u 0 with rfl | hu
  · have : Iio (0 : ℝ≥0) = ∅ := by ext x; simp
    rw [this, ContinuousWithinAt, nhdsWithin_empty]; exact tendsto_bot
  have hu : 0 < u := pos_iff_ne_zero.2 hu
  have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  have hl := hc.tendsto_nhdsLT_leftLim u
  have e : v.1 = v.1.toNNReal := (ENNReal.coe_toNNReal hv.2.1.ne).symm
  suffices hs : sideLeft v a u = sidePath v a u by
    unfold ContinuousWithinAt
    rw [← hs]; exact hl
  rcases lt_trichotomy (u : ℝ≥0∞) v.1 with h1 | h1 | h1
  · by_contra hn
    exact h ⟨hu, h1, fun h2 => hn (sub_eq_zero.1 h2).symm⟩
  · have h2 : u = v.1.toNNReal := by rw [← h1]; rfl
    have h3 : sidePath v a u = 0 := by
      unfold sidePath; rw [hv.2.2.2.2.2.1 u h1.ge]; cases a <;> rfl
    rw [h3]
    refine tendsto_nhds_unique hl ?_
    have h4 := hv.2.2.1
    unfold F04.ApproachesCorner at h4
    rw [← h2] at h4
    refine squeeze_zero' ?_ ?_ h4
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have h5 := hv.2.2.2.1 s (by rw [← h1]; exact_mod_cast hs)
      cases a
      · exact h5.1.le
      · exact h5.2.le
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have h5 := hv.2.2.2.1 s (by rw [← h1]; exact_mod_cast hs)
      cases a
      · exact le_add_of_nonneg_right h5.2.le
      · exact le_add_of_nonneg_left h5.1.le
  · have h3 : ∀ s : ℝ≥0, v.1 ≤ s → sidePath v a s = 0 := fun s hs => by
      unfold sidePath; rw [hv.2.2.2.2.2.1 s hs]; cases a <;> rfl
    rw [h3 u h1.le]
    refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
    have h5 : v.1.toNNReal < u := by rw [e] at h1; exact_mod_cast h1
    filter_upwards [Ioo_mem_nhdsLT h5] with s hs
    exact (h3 s (by rw [e]; exact_mod_cast hs.1.le)).symm

theorem limPath_cont {v : CornerPath} (hv : CornerRegular v) {L : ℝ} {h : ℝ≥0} (H : ∀ a, ¬ IsJump v (Real.toNNReal L⁻¹ * h, a)) :
    ContinuousAt (fun t => limPath v L t) h := by
  have hm : ContinuousAt (fun t : ℝ≥0 => Real.toNNReal L⁻¹ * t) h := by fun_prop
  have h1 : ContinuousAt (fun t : ℝ≥0 => sidePath v .left (Real.toNNReal L⁻¹ * t)) h :=
    ContinuousAt.comp (f := fun t : ℝ≥0 => Real.toNNReal L⁻¹ * t) (side_cont hv .left (H .left)) hm
  have h2 : ContinuousAt (fun t : ℝ≥0 => sidePath v .right (Real.toNNReal L⁻¹ * t)) h :=
    ContinuousAt.comp (f := fun t : ℝ≥0 => Real.toNNReal L⁻¹ * t) (side_cont hv .right (H .right)) hm
  have hg : Continuous fun p : ℝ × ℝ => (WithLp.toLp 2 ![L * p.1, L * p.2] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  exact hg.continuousAt.comp (h1.prodMk h2)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Product of the jump sizes named by a list. -/
def sizeOf (Φ : FanSpace T Z) (l : List (List ℕ × ℕ)) (z : Z) : ℝ := (l.map fun q => jumpSize (Φ.path z q.1) q.2).prod

theorem size_list (Φ : FanSpace T Z) (z : Z) : ∀ a b, ∃ l, Φ.sizeFrom z b a = sizeOf Φ l z
  | [], _ => ⟨[], rfl⟩
  | i :: a, b => by
    obtain ⟨l, hl⟩ := size_list Φ z a (b ++ [i])
    exact ⟨(b, bySize (Φ.path z b) i) :: l, by simp [FanSpace.sizeFrom, hl, sizeOf]⟩

theorem size_nonneg (Φ : FanSpace T Z) (z : Z) : ∀ a b, 0 ≤ Φ.sizeFrom z b a
  | [], _ => zero_le_one
  | i :: a, b => by
    refine mul_nonneg ?_ (size_nonneg Φ z a _)
    unfold jumpSize; split
    · exact le_rfl
    · exact abs_nonneg _

def jumpTime (v : CornerPath) (n : ℕ) : ℝ := ((jumpEnumeration v n).getD (0, .left)).1

theorem bad_measurable {Φ : FanSpace T Z} (h : IsFan Φ) (l : List (List ℕ × ℕ)) (a : List ℕ) (n : ℕ) :
    Measurable fun z => sizeOf Φ l z * jumpTime (Φ.path z a) n := by
  have hp : ∀ b, Measurable fun z => Φ.path z b := fun b => h.1.2.2.1.comp (h.2.2.2.2.1 b)
  refine Measurable.mul ?_ ?_
  · unfold sizeOf
    induction l with
    | nil => exact measurable_const
    | cons q l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact ((P156.measurable_jumpSize q.2).comp (hp q.1)).mul ih
  · exact measurable_subtype_coe.comp ((P142.measurable_code n).snd.fst.comp (hp a))

/-- **No jump at a fixed positive time.** -/
theorem no_jump {Φ : FanSpace T Z} (h : IsFan Φ) {m : Measure ℝ} [IsProbabilityMeasure m] [NullSingletonClass m] (s : Bool) (a : List ℕ)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ p ∂fairBit.prod (m.prod (Measure.pi fun _ : Bool => Φ.law)), 0 < p.2.1 → CornerRegular (Φ.path (p.2.2 s) a) →
      ContinuousAt (fun u => limPath (Φ.path (p.2.2 s) a) (p.2.1 * Φ.size (p.2.2 s) a) u) t := by
  have := h.2.2.2.1
  have key : ∀ (l : List (List ℕ × ℕ)) (n : ℕ), ∀ᵐ p ∂fairBit.prod (m.prod (Measure.pi fun _ : Bool => Φ.law)),
      p.2.1 * (sizeOf Φ l (p.2.2 s) * jumpTime (Φ.path (p.2.2 s) a) n) ≠ t := fun l n => by
    have hF : Measurable fun q : ℝ × (Bool → Z) => q.1 * (sizeOf Φ l (q.2 s) * jumpTime (Φ.path (q.2 s) a) n) :=
      measurable_fst.mul ((bad_measurable h l a n).comp ((measurable_pi_apply s).comp measurable_snd))
    have hS : MeasurableSet {q : ℝ × (Bool → Z) | q.1 * (sizeOf Φ l (q.2 s) * jumpTime (Φ.path (q.2 s) a) n) = t} :=
      hF (measurableSet_singleton (t : ℝ))
    have h1 : (m.prod (Measure.pi fun _ : Bool => Φ.law)) {q | q.1 * (sizeOf Φ l (q.2 s) * jumpTime (Φ.path (q.2 s) a) n) = t} = 0 := by
      rw [Measure.prod_apply_symm hS]
      refine (lintegral_congr fun f => ?_).trans lintegral_zero
      set F := sizeOf Φ l (f s) * jumpTime (Φ.path (f s) a) n
      refine measure_mono_null (t := {(t : ℝ) / F}) (fun r hr => ?_) (measure_singleton _)
      have hr' : r * F = t := hr
      have ht' : (0 : ℝ) < t := ht
      have hF0 : F ≠ 0 := by rintro h0; rw [h0, mul_zero] at hr'; exact ht'.ne hr'
      exact (eq_div_iff hF0).2 hr'
    have h2 : ∀ᵐ q ∂m.prod (Measure.pi fun _ : Bool => Φ.law), q.1 * (sizeOf Φ l (q.2 s) * jumpTime (Φ.path (q.2 s) a) n) ≠ t :=
      measure_eq_zero_iff_ae_notMem.1 h1
    exact Measure.quasiMeasurePreserving_snd.ae h2
  filter_upwards [ae_all_iff.2 fun l => ae_all_iff.2 (key l)] with p hp hr hv
  obtain ⟨l, hl⟩ := size_list Φ (p.2.2 s) a []
  have h0 : 0 ≤ Φ.size (p.2.2 s) a := size_nonneg Φ _ _ _
  refine limPath_cont hv fun b hb => ?_
  obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 hb
  have hL : 0 < p.2.1 * Φ.size (p.2.2 s) a := by
    refine (mul_nonneg hr.le h0).lt_of_ne fun h1 => ?_
    have h2 := hb.1
    simp [← h1] at h2
  refine hp l n ?_
  have e : jumpTime (Φ.path (p.2.2 s) a) n = (p.2.1 * Φ.size (p.2.2 s) a)⁻¹ * t := by
    simp only [jumpTime, hn, Option.getD_some, NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.2 hL.le)]
  rw [e, ← hl]
  change p.2.1 * (Φ.size (p.2.2 s) a * ((p.2.1 * Φ.size (p.2.2 s) a)⁻¹ * (t : ℝ))) = t
  rw [← mul_assoc, mul_inv_cancel_left₀ hL.ne']

/-- The law of the common length is diffuse. -/
theorem mixedLength_diffuse : NullSingletonClass mixedLength := by
  have : mixedLength ≪ volume := by
    unfold mixedLength S09.normalizedFinite
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  exact ⟨fun x => this (measure_singleton x)⟩

end CriticalFK.P661
