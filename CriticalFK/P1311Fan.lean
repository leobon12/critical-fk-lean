import CriticalFK.P1311Ray
import CriticalFK.P1153Node
import CriticalFK.P661Data

/-! P1311: no jump of a limit path of the pair has the size of a rational cutoff. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1311
open S48 S07 P660 P1153

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Jumps of the scaled path are scaled jumps. -/
theorem jump_scaled {v : CornerPath} (hv : CornerRegular v) {L : ℝ} (hL : 0 < L) (τ : ℝ≥0) :
    G (P661.limPath v L) τ = 0 ∨ ∃ n, |G (P661.limPath v L) τ| = L * jumpSize v n := by
  set c : ℝ≥0 := Real.toNNReal L⁻¹ with hc
  have hc0 : 0 < c := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have ht : ∀ t, tot (P661.limPath v L) t = L * sidePath v .left (c * t) + L * sidePath v .right (c * t) := fun t => by
    unfold tot; rw [P661.limPath_apply]; rfl
  by_cases hJ : ∃ b, IsJump v (c * τ, b)
  · obtain ⟨b, hb⟩ := hJ
    right
    obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 v).1 _).1 hb
    refine ⟨n, ?_⟩
    have hτ : 0 < τ := pos_of_mul_pos_right (a := c) hb.1 zero_le
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ⟩
    have hm : Tendsto (fun t : ℝ≥0 => c * t) (𝓝[<] τ) (𝓝[<] (c * τ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ≥0 => c * t := by fun_prop
        exact (this.tendsto τ).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using mul_lt_mul_of_pos_left ht hc0
    have hs : ∀ a, Tendsto (fun t => sidePath v a (c * t)) (𝓝[<] τ) (𝓝 (sideLeft v a (c * τ))) := fun a =>
      ((P142.cadlag_side v a).tendsto_nhdsLT_leftLim _).comp hm
    have h1 : Tendsto (tot (P661.limPath v L)) (𝓝[<] τ)
        (𝓝 (L * sideLeft v .left (c * τ) + L * sideLeft v .right (c * τ))) :=
      (((hs .left).const_mul L).add ((hs .right).const_mul L)).congr fun t => (ht t).symm
    have h2 : G (P661.limPath v L) τ = L * (sideJump v .left (c * τ) + sideJump v .right (c * τ)) := by
      unfold G
      rw [tendsto_nhds_unique (tot_left _ τ) h1, ht]
      unfold sideJump; ring
    have h3 : |sideJump v .left (c * τ) + sideJump v .right (c * τ)| = jumpSize v n := by
      unfold jumpSize
      rw [hn]
      dsimp only
      have h4 := hv.2.2.2.2.2.2 (c * τ)
      have h5 := hb.2.2
      cases b
      · rw [h4.resolve_left h5, add_zero]
      · rw [h4.resolve_right h5, zero_add]
    rw [h2, abs_mul, abs_of_pos hL, h3]
  · left
    have h1 : ContinuousAt (fun t => P661.limPath v L t) τ := P661.limPath_cont hv fun a ha => hJ ⟨a, ha⟩
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
    have h2 : ContinuousAt (tot (P661.limPath v L)) τ := h0.continuousAt.comp h1
    rcases eq_or_ne τ 0 with rfl | hτ
    · exact G_zero _
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hτ⟩
    unfold G
    rw [tendsto_nhds_unique (tot_left _ τ) (h2.tendsto.mono_left nhdsWithin_le_nhds), sub_self]

/-- **The unit of the scale**: the common length is diffuse. -/
theorem length_avoids {Φ : FanSpace T Z} (h : IsFan Φ) {m : Measure ℝ} [IsProbabilityMeasure m] [NullSingletonClass m]
    (s : Bool) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ q ∂fairBit.prod (m.prod (Measure.pi fun _ : Bool => Φ.law)), ∀ a n,
      q.2.1 * (Φ.size (q.2.2 s) a * jumpSize (Φ.path (q.2.2 s) a) n) ≠ c := by
  have := h.2.2.2.1
  have key : ∀ (l : List (List ℕ × ℕ)), ∀ᵐ q ∂fairBit.prod (m.prod (Measure.pi fun _ : Bool => Φ.law)),
      q.2.1 * P661.sizeOf Φ l (q.2.2 s) ≠ c := fun l => by
    have m0 : Measurable (P661.sizeOf Φ l) := by
      unfold P661.sizeOf
      induction l with
      | nil => exact measurable_const
      | cons e l ih =>
        simp only [List.map_cons, List.prod_cons]
        exact ((P156.measurable_jumpSize e.2).comp (h.1.2.2.1.comp (h.2.2.2.2.1 e.1))).mul ih
    have hS : MeasurableSet {q : ℝ × (Bool → Z) | q.1 * P661.sizeOf Φ l (q.2 s) = c} :=
      (measurable_fst.mul (m0.comp ((measurable_pi_apply s).comp measurable_snd))) (measurableSet_singleton c)
    have h1 : (m.prod (Measure.pi fun _ : Bool => Φ.law)) {q | q.1 * P661.sizeOf Φ l (q.2 s) = c} = 0 := by
      rw [Measure.prod_apply_symm hS]
      refine (lintegral_congr fun f => ?_).trans lintegral_zero
      refine measure_mono_null (t := {c / P661.sizeOf Φ l (f s)}) (fun r hr => ?_) (measure_singleton _)
      have hr' : r * P661.sizeOf Φ l (f s) = c := hr
      have hF0 : P661.sizeOf Φ l (f s) ≠ 0 := by rintro h0; rw [h0, mul_zero] at hr'; exact hc.ne hr'
      exact (eq_div_iff hF0).2 hr'
    exact Measure.quasiMeasurePreserving_snd.ae (measure_eq_zero_iff_ae_notMem.1 h1)
  filter_upwards [ae_all_iff.2 key] with q hq a n
  obtain ⟨l, hl⟩ := P661.size_list Φ (q.2.2 s) a []
  have h1 := hq (l ++ [(a, n)])
  unfold P661.sizeOf at h1 hl
  rw [List.map_append, List.prod_append, ← hl] at h1
  simpa using h1

/-- Sum of the sides at the start, for an entry of the table. -/
def start : Unit ⊕ S12.PrimaryNode → ℝ := Sum.elim (fun _ => 0) fun v => tot (path v) 0

/-- No jump of a node has the size of a rational cutoff, in the unit 1 or in the unit of the root. -/
def TreeFree (t : S12.PrimaryInput) : Prop :=
  ∀ a v, t a = .inr v → ∀ κ : ℚ, 0 < κ → ∀ τ, |G (path v) τ| ≠ κ ∧ |G (path v) τ| ≠ κ * start (t [])

/-- **The limit tree of a pair of fans.** -/
theorem pair_free {Φ : FanSpace T Z} {q : Bool × ℝ × (Bool → Z)} (hr : 0 < q.2.1)
    (hv : ∀ s a, CornerRegular (Φ.path (q.2.2 s) a)) (h1 : ∀ s, perimeter (Φ.path (q.2.2 s) []) 0 = 1)
    (hA : ∀ s (κ : ℚ), 0 < κ → ∀ a n, q.2.1 * (Φ.size (q.2.2 s) a * jumpSize (Φ.path (q.2.2 s) a) n) ≠ κ)
    (hB : ∀ s (κ : ℚ), 0 < κ → ∀ a n, Φ.size (q.2.2 s) a * jumpSize (Φ.path (q.2.2 s) a) n ≠ κ)
    {t : S12.PrimaryInput} (ht : ∀ A, t A = .inr (P661.treeLim Φ q A)) : TreeFree t := by
  intro A v hA' κ hκ τ
  obtain rfl := Sum.inr.inj ((ht A).symm.trans hA')
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  set s := (P661.sideOf A).1
  set a := (P661.sideOf A).2
  have e0 : start (t []) = q.2.1 := by
    rw [ht]
    change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
    rw [P661.limPath_start]
    change q.2.1 * Φ.size (q.2.2 false) [] * perimeter (Φ.path (q.2.2 false) []) 0 = _
    rw [h1]
    change q.2.1 * 1 * 1 = _
    ring
  have e1 : path (P661.treeLim Φ q A) = P661.limPath (Φ.path (q.2.2 s) a) (q.2.1 * Φ.size (q.2.2 s) a) := rfl
  rw [e0, e1]
  have hs0 : 0 ≤ Φ.size (q.2.2 s) a := P661.size_nonneg Φ _ _ _
  have hz : ∀ {x : ℝ}, x = 0 → |x| ≠ κ ∧ |x| ≠ κ * q.2.1 := by
    rintro x rfl
    rw [abs_zero]; exact ⟨hκ'.ne, (mul_pos hκ' hr).ne⟩
  rcases hs0.eq_or_lt with h0 | h0
  · refine hz ?_
    have e2 : tot (P661.limPath (Φ.path (q.2.2 s) a) (q.2.1 * Φ.size (q.2.2 s) a)) = fun _ => 0 := by
      funext t; unfold tot; rw [P661.limPath_apply]; simp [← h0]
    unfold G; rw [e2]
    have h2 := G_zero (P661.limPath (Φ.path (q.2.2 s) a) (q.2.1 * Φ.size (q.2.2 s) a))
    unfold G at h2; rw [e2] at h2
    rcases eq_or_ne τ 0 with rfl | hτ
    · exact h2
    · have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hτ⟩
      have h3 : Function.leftLim (fun _ : ℝ≥0 => (0 : ℝ)) τ = 0 := by
        have h4 := tot_left (P661.limPath (Φ.path (q.2.2 s) a) (q.2.1 * Φ.size (q.2.2 s) a)) τ
        rw [e2] at h4
        exact tendsto_nhds_unique h4 tendsto_const_nhds
      rw [h3, sub_zero]
  · rcases jump_scaled (hv s a) (mul_pos hr h0) τ with h2 | ⟨n, h2⟩
    · exact hz h2
    · rw [h2, mul_assoc]
      refine ⟨hA s κ hκ a n, fun h3 => hB s κ hκ a n ?_⟩
      rw [mul_comm (κ : ℝ)] at h3
      exact mul_left_cancel₀ hr.ne' h3

end CriticalFK.P1311
