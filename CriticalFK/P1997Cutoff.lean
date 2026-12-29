import CriticalFK.P1997Jump
import CriticalFK.P1771Level
import CriticalFK.P1456Mass
import CriticalFK.P1479

/-! P1997: `Cutoff` at the nodes of almost every fan, and so at all nodes of the limit trees. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1997
open I01 S48 S07 P660 P1691 P1230 P1771
open P661 (nodeLim slotOf limPath)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

def sideIx : Side → Fin 2 | .left => 0 | .right => 1

theorem lim_side (v : CornerPath) (L : ℝ) (t : ℝ≥0) (s : Side) : limPath v L t (sideIx s) = L * sidePath v s (Real.toNNReal L⁻¹ * t) := by cases s <;> rfl

theorem clock_mul {L : ℝ} (hL : 0 < L) : Real.toNNReal L⁻¹ * Real.toNNReal L = 1 := by
  rw [← Real.toNNReal_mul (inv_pos.2 hL).le, inv_mul_cancel₀ hL.ne', Real.toNNReal_one]

theorem lim_jump (v : CornerPath) {L : ℝ} (hL : 0 < L) {t : ℝ≥0} (ht : 0 < t) (s : Side) :
    Function.leftLim (fun u => limPath v L u) (Real.toNNReal L * t) (sideIx s) = L * sideLeft v s t := by
  have hL' : 0 < Real.toNNReal L := Real.toNNReal_pos.2 hL
  have ht' : 0 < Real.toNNReal L * t := mul_pos hL' ht
  have : (𝓝[<] (Real.toNNReal L * t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht'⟩
  refine tendsto_nhds_unique (coord_left _ (sideIx s) _) ?_
  have h1 : Tendsto (fun u : ℝ≥0 => Real.toNNReal L⁻¹ * u) (𝓝[<] (Real.toNNReal L * t)) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Tendsto (fun u : ℝ≥0 => Real.toNNReal L⁻¹ * u) (𝓝 (Real.toNNReal L * t)) (𝓝 (Real.toNNReal L⁻¹ * (Real.toNNReal L * t))) := by
        exact (continuous_const.mul continuous_id).tendsto _
      rw [← mul_assoc, clock_mul hL, one_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      calc Real.toNNReal L⁻¹ * u < Real.toNNReal L⁻¹ * (Real.toNNReal L * t) := mul_lt_mul_of_pos_left hu (Real.toNNReal_pos.2 (inv_pos.2 hL))
        _ = t := by rw [← mul_assoc, clock_mul hL, one_mul]
  exact (((P183.tendsto_sideLeft v s t).comp h1).const_mul L).congr fun u => (lim_side v L u s).symm

/-- **One node of a fan and a child.** -/
theorem cutoff_fan (h : Tame Φ z) (h0 : Φ.start = none) (hn : P661.Nice Φ z) {a : List ℕ} {k : ℕ}
    (h1 : ∀ a, sidePath (Φ.path z a) .left 0 + sidePath (Φ.path z a) .right 0 = 1) {r : ℝ} (hr : 0 < r) (n n' : ℕ) (d d' : Bool) :
    Cutoff (seen (.inr (nodeLim Φ n r d z a)), seen (.inr (nodeLim Φ n' r d' z (a ++ [k])))) := by
  set v := Φ.path z a with hv
  have hL : 0 < r * Φ.size z a := mul_pos hr (size_pos h.good a [])
  set L := r * Φ.size z a with hLd
  have hnn : ∀ a t, 0 ≤ sidePath v a t := (h.good a).2.1.1
  intro _ hs j hj
  have hgo := (h.goes (r := r) h0 (a ++ [k])).1 ⟨rfl, hs⟩
  have hj' : S48.entryAt Φ z (a ++ [k]) j ∈ Ioo (Φ.rim z (a ++ [k])).lo (Φ.rim z (a ++ [k])).hi := (h.here (r := r) h0 (a ++ [k]) j).1 hj
  obtain ⟨hrate, -, -⟩ := h.state h0 a
  -- the same entry at the parent
  obtain ⟨g1, g2⟩ : (Φ.rim z (a ++ [k])).birth = (Φ.rim z a).birth ∧ S48.entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := by
    rcases P1232.child_window (Φ.rim z a) (Φ.path z a) k (a ++ [k]) with h3 | ⟨h3, h4⟩
    · rw [rim_snoc, h3] at hgo; exact absurd rfl hgo
    · rw [← rim_snoc] at h3 h4
      refine ⟨h3, ?_⟩
      have := h4 hj'
      unfold S48.entryAt at this ⊢
      rwa [h3] at this
  have he : S48.entryAt Φ z (a ++ [k]) j = S48.entryAt Φ z a j := by unfold S48.entryAt; rw [g1]
  rw [he, rim_snoc] at hj'
  rw [rim_snoc] at hgo
  obtain ⟨⟨t, s⟩, q1, q2⟩ := child_arc hrate hgo hj'
  have hJ : IsJump v (t, s) := ((P142.isJumpEnumeration.2 _).1 (t, s)).2 ⟨_, q1⟩
  have ht : 0 < t := hJ.1
  have hlow := (h.good a).2.1.2 _ _ q1 s
  dsimp only at hlow
  -- places
  have e1 : (seen (.inr (nodeLim Φ n r d z a))).1.2.2.2.2 j = (slotOf Φ z a j).getD 1 := rfl
  have e2 : (seen (.inr (nodeLim Φ n r d z a))).1.2.1 = if Φ.Fresh z a then Φ.marks z a 0 else 0 := rfl
  have e3 : (seen (.inr (nodeLim Φ n r d z a))).2 = limPath v L := rfl
  have e4 : (slotOf Φ z a j).getD 1 = S48.placeAt Φ z a j := by unfold slotOf; rw [ite_eq_left (show P661.entryAt Φ z a j ∈ _ from g2)]; rfl
  obtain ⟨g3, -⟩ := place_own h h0 hn g2
  dsimp only
  rw [e1, e2, e3, e4, g3]
  set o := (Φ.rim z a).own (S48.entryAt Φ z a j) with ho
  have t0 : limPath v L 0 0 = L * sidePath v .left 0 := by rw [P1771.lim_left, mul_zero]
  have t1 : limPath v L 0 1 = L * sidePath v .right 0 := by rw [P1771.lim_right, mul_zero]
  have e5 : limPath v L 0 0 + limPath v L 0 1 = L := by rw [t0, t1, ← mul_add, h1 a, mul_one]
  rw [e5, t0]
  -- perimeter of the child
  have e6 : (seen (.inr (nodeLim Φ n' r d' z (a ++ [k])))).1.2.2.2.1 = L * (sideLeft v s t - sidePath v s t) := by
    change limPath (Φ.path z (a ++ [k])) (r * Φ.size z (a ++ [k])) 0 0 + limPath (Φ.path z (a ++ [k])) (r * Φ.size z (a ++ [k])) 0 1 = _
    rw [P1771.lim_left, P1771.lim_right, mul_zero, ← mul_add, h1, mul_one]
    have := P1456.size_snoc Φ z k a []
    rw [List.nil_append] at this
    change r * Φ.sizeFrom z [] (a ++ [k]) = _
    rw [this, hLd]
    have q3 : jumpSize v (bySize v k) = sideLeft v s t - sidePath v s t := by
      unfold jumpSize
      rw [q1]
      dsimp only
      have : sideJump v s t ≤ 0 := by
        have h5 : lowest v s t ≤ sideLeft v s t := hlow
        have h6 : sidePath v s t < lowest v s t := by
          cases s <;> (unfold P1232.arc at q2; dsimp only at q2; have := q2.1.trans q2.2; linarith)
        unfold sideJump; linarith
      rw [abs_of_nonpos this]; unfold sideJump; ring
    rw [q3]; ring
  rw [e6]
  -- the drop
  have drop {D : ℝ} (d1 : sidePath v s t < D) (d2 : D < lowest v s t) : Drop (sideIx s) (L * D) (L * (sideLeft v s t - sidePath v s t)) (limPath v L) := by
    have hL' : 0 < Real.toNNReal L := Real.toNNReal_pos.2 hL
    have e7 : limPath v L (Real.toNNReal L * t) (sideIx s) = L * sidePath v s t := by rw [lim_side, ← mul_assoc, clock_mul hL, one_mul]
    refine drop_of (τ := Real.toNNReal L * t) (mul_pos hL' ht) (l := L * lowest v s t) ?_ (mul_lt_mul_of_pos_left d2 hL) (fun u hu => ?_) ?_
    · rw [e7]; exact mul_lt_mul_of_pos_left d1 hL
    · rw [lim_side]
      refine mul_le_mul_of_nonneg_left (P1232.lowest_le hnn s ?_) hL.le
      calc Real.toNNReal L⁻¹ * u < Real.toNNReal L⁻¹ * (Real.toNNReal L * t) := mul_lt_mul_of_pos_left hu (Real.toNNReal_pos.2 (inv_pos.2 hL))
        _ = t := by rw [← mul_assoc, clock_mul hL, one_mul]
    · rw [lim_jump v hL ht, e7]; ring
  cases s with
  | left =>
    obtain ⟨a1, a2⟩ : sidePath v .left 0 - lowest v .left t < o ∧ o < sidePath v .left 0 - sidePath v .left t := q2
    have a3 := hnn .left t
    refine .inl ⟨by nlinarith [mul_lt_mul_of_pos_left (show o < sidePath v .left 0 by linarith) hL], ?_⟩
    have := drop (D := sidePath v .left 0 - o) (by linarith) (by linarith)
    rwa [show L * (sidePath v .left 0 - o) = L * sidePath v .left 0 - o * L by ring] at this
  | right =>
    obtain ⟨a1, a2⟩ : sidePath v .left 0 + sidePath v .right t < o ∧ o < sidePath v .left 0 + lowest v .right t := q2
    have a3 := hnn .right t
    refine .inr ⟨by nlinarith [mul_lt_mul_of_pos_left (show sidePath v .left 0 < o by linarith) hL], ?_⟩
    have := drop (D := o - sidePath v .left 0) (by linarith) (by linarith)
    rwa [show L * (o - sidePath v .left 0) = o * L - L * sidePath v .left 0 by ring] at this

theorem pair_cutoff : PairKids Cutoff := by
  intro Ω _ _ T Z _ _ Φ h h0
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have hp := h.2.2.2.1
  have h1 : ∀ᵐ z ∂Φ.law, Tame Φ z ∧ P661.Nice Φ z := (tame_ae h).and (P661.nice_ae h)
  have h2 : ∀ᵐ q ∂pairFanLaw Φ, ∀ s, Tame Φ (q.2 s) ∧ P661.Nice Φ (q.2 s) := ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae h1)
  filter_upwards [h2, P1376.typical_ae h] with q g1 g2 hr s a k n n' d d'
  exact cutoff_fan (g1 s).1 h0 (g1 s).2 (fun a => (g2.pair s).1.one a) hr n n' d d'

/-- **Labels which pass from a node to a child, at all nodes of the limit trees.** -/
theorem cutoff_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind}
    {p : PrimaryData Ω} (hp : P599.IsMarked κ p) : ∀ᵐ ω ∂p.law, ∀ A k, Cutoff (seen ((p.limit ω).tree A), seen ((p.limit ω).tree (P873.child A k))) := by
  have key : ∀ᵐ ω ∂p.law, ∀ s a k, Cutoff (twoSeen (p.limit ω).tree s a k) := by
    cases κ with
    | free => exact raw_kids pair_cutoff measurableSet_cutoff h1 h3 hp
    | unit n => exact exact_kids pair_cutoff measurableSet_cutoff h1 h3 hp.1
  filter_upwards [key] with ω h A k
  obtain ⟨s, a, rfl⟩ : ∃ s a, sideAddress s a = A := ⟨_, _, P661.sideAddress_sideOf A⟩
  rw [P1479.child_address]
  exact h s a k

end CriticalFK.P1997
