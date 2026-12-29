import CriticalFK.P1771Cross
import CriticalFK.P1691Labels
import CriticalFK.P964Limit
import CriticalFK.P599Plan

/-! P1771: `Level` at the nodes of almost every fan, and so at all nodes of the limit trees. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1771
open I01 S48 S07 P660 P1691 P1230
open P661 (nodeLim slotOf limPath)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

theorem target_own (h : Tame Φ z) (a : List ℕ) : (Φ.rim z a).own (S48.entryAt Φ z a (firstIndex (Φ.rim z a) fun k => S48.entryAt Φ z a k)) =
    sidePath (Φ.path z a) .left 0 := by
  obtain ⟨u, ⟨n, h1, h2, h3⟩, h4⟩ := h.aims a
  have h12 : S48.entryAt Φ z a n ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := by rw [← h1] at h2; exact h2
  rw [P908.firstIndex_eq h12 h3, h4, ← h1]; rfl

/-- Place of an entry behind the source. -/
theorem place_own (h : Tame Φ z) (h0 : Φ.start = none) (hn : P661.Nice Φ z) {a : List ℕ} {j : ℕ}
    (hj : S48.entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi) :
    Int.fract (S48.placeAt Φ z a j - if Φ.Fresh z a then Φ.marks z a 0 else 0) = (Φ.rim z a).own (S48.entryAt Φ z a j) ∧
      (Φ.rim z a).own (S48.entryAt Φ z a j) ∈ Ioo (0 : ℝ) 1 := by
  have h1 := (h.state h0 a).2.2 _ hj
  refine ⟨?_, h1⟩
  unfold S48.placeAt
  split_ifs with hf
  · have e : Φ.rim z a = Rim.whole a := by
      rcases (P964.rim_state h0 h.good hn a).2 with e | ⟨e, -⟩
      · exact e
      · exact absurd ((fresh_iff h0 a).1 hf) e
    have e1 : (Φ.rim z a).own (S48.entryAt Φ z a j) = S48.entryAt Φ z a j := by rw [e]; simp [Rim.whole, Rim.own]
    rw [e1] at h1 ⊢
    have e2 : Int.fract (S48.entryAt Φ z a j + Φ.marks z a 0) - Φ.marks z a 0 =
        S48.entryAt Φ z a j - ⌊S48.entryAt Φ z a j + Φ.marks z a 0⌋ := by
      rw [← Int.self_sub_floor]; ring
    rw [e2, Int.fract_sub_intCast, Int.fract_eq_self]
    exact ⟨h1.1.le, h1.2⟩
  · rw [sub_zero, Int.fract_eq_self]; exact ⟨h1.1.le, h1.2⟩

theorem lim_left (v : CornerPath) (L : ℝ) (t : ℝ≥0) : limPath v L t 0 = L * sidePath v .left (Real.toNNReal L⁻¹ * t) := rfl
theorem lim_right (v : CornerPath) (L : ℝ) (t : ℝ≥0) : limPath v L t 1 = L * sidePath v .right (Real.toNNReal L⁻¹ * t) := rfl

/-- **One node of a fan.** -/
theorem level_fan (h : Tame Φ z) (h0 : Φ.start = none) (hn : P661.Nice Φ z) {a : List ℕ}
    (h1 : sidePath (Φ.path z a) .left 0 + sidePath (Φ.path z a) .right 0 = 1) {r : ℝ} (hr : 0 < r) (n : ℕ) (d : Bool) :
    Level (seen (.inr (nodeLim Φ n r d z a))) := by
  set v := Φ.path z a with hv
  have hL : 0 < r * Φ.size z a := mul_pos hr (size_pos h.good a [])
  set L := r * Φ.size z a with hLd
  have hnn : ∀ a t, 0 ≤ sidePath v a t := (h.good a).2.1.1
  intro j hj
  have e1 : (seen (.inr (nodeLim Φ n r d z a))).1.2.2.2.2 j = (slotOf Φ z a j).getD 1 := rfl
  have e2 : (seen (.inr (nodeLim Φ n r d z a))).1.2.1 = if Φ.Fresh z a then Φ.marks z a 0 else 0 := rfl
  have e3 : (seen (.inr (nodeLim Φ n r d z a))).2 = limPath v L := rfl
  rw [e1] at hj
  rw [e1, e2, e3]
  have hj' : S48.entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := by
    by_contra hc
    unfold slotOf at hj
    rw [ite_eq_right (show ¬ P661.entryAt Φ z a j ∈ _ from hc)] at hj
    exact lt_irrefl _ hj
  have e4 : (slotOf Φ z a j).getD 1 = S48.placeAt Φ z a j := by unfold slotOf; rw [ite_eq_left (show P661.entryAt Φ z a j ∈ _ from hj')]; rfl
  obtain ⟨g1, g2⟩ := place_own h h0 hn hj'
  rw [e4, g1]
  refine ⟨g2.1, fun h2 => ?_⟩
  set o := (Φ.rim z a).own (S48.entryAt Φ z a j) with ho
  have t0 : limPath v L 0 0 = L * sidePath v .left 0 := by rw [lim_left, mul_zero]
  have t1 : limPath v L 0 1 = L * sidePath v .right 0 := by rw [lim_right, mul_zero]
  have e5 : limPath v L 0 0 + limPath v L 0 1 = L := by rw [t0, t1, ← mul_add, h1, mul_one]
  rw [e5] at h2 ⊢
  rw [t0] at h2 ⊢
  have hh : height v .right o = o - sidePath v .left 0 := rfl
  have h3 : 0 < o - sidePath v .left 0 := by
    have : L * sidePath v .left 0 < L * o := by linarith
    linarith [lt_of_mul_lt_mul_left this hL.le]
  have hne : j ≠ firstIndex (Φ.rim z a) (fun k => S48.entryAt Φ z a k) := by
    intro hc
    have := target_own h a
    rw [← hc] at this
    linarith
  obtain ⟨-, h4⟩ := h.swallow a j ⟨hj', hne⟩ .right
  obtain ⟨m, k1, k2, k3, k4⟩ := h4 (by rw [hh]; exact h3) (by rw [hh]; linarith [g2.2])
  rw [hh] at k3 k4
  set τ := (jumpAt v m).1 with hτ
  have hpos : 0 < τ := by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 k1
    have hJ : IsJump v q := ((P142.isJumpEnumeration.2 _).1 q).2 ⟨_, hq⟩
    have : jumpAt v m = q := by unfold jumpAt; rw [hq]; rfl
    rw [hτ, this]; exact hJ.1
  have low : ∀ s < τ, P908.lowM v .right τ ≤ sidePath v .right s := fun s hs => by
    rw [← P908.lowest_eq hnn .right hpos]
    exact csInf_le ⟨0, by rintro _ ⟨s, -, rfl⟩; exact hnn _ s⟩ ⟨s, hs, rfl⟩
  have hc : Real.toNNReal L⁻¹ * Real.toNNReal L = 1 := by
    rw [← Real.toNNReal_mul (inv_pos.2 hL).le, inv_mul_cancel₀ hL.ne', Real.toNNReal_one]
  have hL' : 0 < Real.toNNReal L := Real.toNNReal_pos.2 hL
  refine cross_of (τ := Real.toNNReal L * τ) (mul_pos hL' hpos) (l := L * P908.lowM v .right τ) ?_ ?_ fun s hs => ?_
  · rw [lim_right, ← mul_assoc, hc, one_mul]
    nlinarith [mul_lt_mul_of_pos_left k3 hL]
  · nlinarith [mul_lt_mul_of_pos_left k4 hL]
  · rw [lim_right]
    refine mul_le_mul_of_nonneg_left (low _ ?_) hL.le
    calc Real.toNNReal L⁻¹ * s < Real.toNNReal L⁻¹ * (Real.toNNReal L * τ) := mul_lt_mul_of_pos_left hs (Real.toNNReal_pos.2 (inv_pos.2 hL))
      _ = τ := by rw [← mul_assoc, hc, one_mul]

theorem pair_level : PairNodes Level := by
  intro Ω _ _ T Z _ _ Φ h h0
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have hp := h.2.2.2.1
  have h1 : ∀ᵐ z ∂Φ.law, Tame Φ z ∧ P661.Nice Φ z := (tame_ae h).and (P661.nice_ae h)
  have h2 : ∀ᵐ q ∂pairFanLaw Φ, ∀ s, Tame Φ (q.2 s) ∧ P661.Nice Φ (q.2 s) := ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae h1)
  filter_upwards [h2, P1376.typical_ae h] with q g1 g2 hr s a n d
  exact level_fan (g1 s).1 h0 (g1 s).2 ((g2.pair s).1.one a) hr n d

/-- **Labels and paths of all nodes of the limit trees.** -/
theorem level_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind}
    {p : PrimaryData Ω} (hp : P599.IsMarked κ p) : ∀ᵐ ω ∂p.law, ∀ A, Level (seen ((p.limit ω).tree A)) := by
  cases κ with
  | free => exact raw_nodes pair_level measurableSet_level h1 h3 hp
  | unit n => exact exact_nodes pair_level measurableSet_level h1 h3 hp.1

end CriticalFK.P1771
