import CriticalFK.P229Segment
import CriticalFK.P230Good

/-! P229: two branches whose jumps off finite sets have partners, with equal sizes of the
components, have equal increments and equal elapsed clocks. Deterministic. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P229
open S07 S11

variable {B C : CriticalBranch} {f g : ℂ → Sph} {a b c e : ℝ≥0} {U : Window}
  {F G : Finset (ℝ≥0 × S07.Side)}

theorem component_mem {t : ℝ≥0} {s : S07.Side} {ch : S05.PinchDisk S05.D}
    (h : jumpComponent B t s = some ch) :
    ∃ n, B.exploration.offspring n = some ch ∧ ch.time = t ∧ ch.side = toBool s := by
  unfold jumpComponent at h
  split_ifs at h with h1
  obtain ⟨c, h2, h3, h4⟩ := Nat.find_spec h1
  obtain rfl : c = ch := Option.some.inj (h2.symm.trans h)
  exact ⟨_, h2, h3, h4⟩

theorem component_some (hM : MatchedJumps B) {t : ℝ≥0} {s : S07.Side} (h : IsJump (branchPath B) (t, s)) :
    ∃ ch, jumpComponent B t s = some ch := by
  obtain ⟨n, ⟨c, h1, h2, h3⟩, -⟩ := hM.2 _ h
  have h4 : ∃ n c, B.exploration.offspring n = some c ∧ c.time = t ∧ c.side = toBool s :=
    ⟨n, c, h1, h2, h3⟩
  obtain ⟨c', h5, -⟩ := Nat.find_spec h4
  exact ⟨c', by unfold jumpComponent; rw [dite_eq_left h4]; exact h5⟩

theorem component_jump (hM : MatchedJumps B) {t : ℝ≥0} {s : S07.Side} {ch : S05.PinchDisk S05.D}
    (h : jumpComponent B t s = some ch) : IsJump (branchPath B) (t, s) ∧
      ch.perimeter = |sideJump (branchPath B) s t| ∧
      (ch.positive = true ↔ 0 < sideJump (branchPath B) s t) := by
  obtain ⟨n, h1, rfl, h3⟩ := component_mem h
  obtain ⟨s', h4, h5, h6, h7⟩ := hM.1 n ch h1
  obtain rfl : s' = s := P230.toBool_inj (h4.trans h3)
  exact ⟨h5, h6, h7⟩

/-- Different cuts are different on the sphere. -/
def Apart (B : CriticalBranch) (f : ℂ → Sph) : Prop :=
  ∀ n m ch dh, B.exploration.offspring n = some ch → B.exploration.offspring m = some dh →
    f '' (ch.chart '' IGBlueprint.D) = f '' (dh.chart '' IGBlueprint.D) → n = m

/-- The perimeter of a component inside U does not depend on the branch. -/
def SameSizes (B C : CriticalBranch) (f g : ℂ → Sph) (U : Window) : Prop :=
  ∀ n m ch dh, B.exploration.offspring n = some ch → C.exploration.offspring m = some dh →
    closure (f '' (ch.chart '' IGBlueprint.D)) ⊆ onSphere U →
    f '' (ch.chart '' IGBlueprint.D) = g '' (dh.chart '' IGBlueprint.D) → ch.perimeter = dh.perimeter

/-- The jumps of one side in (a,b], off F. -/
def rest (v : CornerPath) (s : S07.Side) (a b : ℝ≥0) (F : Finset (ℝ≥0 × S07.Side)) : Set ℝ≥0 :=
  {u | u ∈ Ioc a b ∧ sideJump v s u ≠ 0 ∧ (u, s) ∉ F}

theorem partner_step (hB : MatchedJumps B) (hC : MatchedJumps C)
    (hb : (b : ℝ≥0∞) < (branchPath B).1) (hz : SameSizes B C f g U)
    (h : SharedJumps B C f g a b c e U F G) (s : S07.Side) {u : ℝ≥0}
    (hu : u ∈ rest (branchPath B) s a b F) : ∃ u' ∈ rest (branchPath C) s c e G,
      ∃ ch dh, jumpComponent B u s = some ch ∧ jumpComponent C u' s = some dh ∧
        f (B.exploration.geometry.trunk u) = g (C.exploration.geometry.trunk u') ∧
        f '' (ch.chart '' IGBlueprint.D) = g '' (dh.chart '' IGBlueprint.D) ∧
        sideJump (branchPath C) s u' = sideJump (branchPath B) s u := by
  obtain ⟨h1, h2, h3⟩ := hu
  obtain ⟨ch, hc⟩ := component_some hB (t := u) (s := s)
    ⟨zero_le.trans_lt h1.1, (ENNReal.coe_le_coe.2 h1.2).trans_lt hb, h2⟩
  obtain ⟨hU, u', h4, h5, dh, h6, h7, h8, h9⟩ := h u s ch h1 hc h3
  obtain ⟨j1, p1, q1⟩ := component_jump hB hc
  obtain ⟨j2, p2, q2⟩ := component_jump hC h6
  obtain ⟨n, hn, -⟩ := component_mem hc
  obtain ⟨m, hm, -⟩ := component_mem h6
  have e1 := hz n m ch dh hn hm hU h9
  rw [p1, p2] at e1
  have e2 : 0 < sideJump (branchPath B) s u ↔ 0 < sideJump (branchPath C) s u' := by
    rw [← q1, ← q2, h8]
  refine ⟨u', ⟨h4, j2.2.2, h5⟩, ch, dh, hc, h6, h7, h9, ?_⟩
  rcases abs_eq_abs.1 e1 with h | h
  · exact h.symm
  · exfalso
    have n1 : sideJump (branchPath B) s u ≠ 0 := h2
    rcases lt_or_gt_of_ne n1 with hl | hl
    · have : 0 < sideJump (branchPath C) s u' := by linarith
      exact absurd (e2.2 this) (not_lt.2 hl.le)
    · have := e2.1 hl; linarith

/-- **The partners.** -/
theorem exists_partner (hB : MatchedJumps B) (hC : MatchedJumps C)
    (hb : (b : ℝ≥0∞) < (branchPath B).1) (he : (e : ℝ≥0∞) < (branchPath C).1)
    (hz : SameSizes B C f g U) (hz' : SameSizes C B g f U) (aB : Apart B f) (aC : Apart C g)
    (h : SharedJumps B C f g a b c e U F G) (h' : SharedJumps C B g f c e a b U G F) (s : S07.Side) :
    ∃ π : ℝ≥0 → ℝ≥0, BijOn π (rest (branchPath B) s a b F) (rest (branchPath C) s c e G) ∧
      ∀ u ∈ rest (branchPath B) s a b F,
        sideJump (branchPath C) s (π u) = sideJump (branchPath B) s u ∧
        f (B.exploration.geometry.trunk u) = g (C.exploration.geometry.trunk (π u)) := by
  choose! π h1 ch dh h2 h3 h4 h5 h6 using fun u (hu : u ∈ rest (branchPath B) s a b F) =>
    partner_step hB hC hb hz h s hu
  refine ⟨π, ⟨h1, fun u hu w hw huw => ?_, fun u' hu' => ?_⟩, fun u hu => ⟨h6 u hu, h4 u hu⟩⟩
  · obtain ⟨n, hn, tn, -⟩ := component_mem (h2 u hu)
    obtain ⟨m, hm, tm, -⟩ := component_mem (h2 w hw)
    have e1 : dh u hu = dh w hw := by
      have := h3 u hu; rw [huw, h3 w hw] at this; exact (Option.some.inj this).symm
    have e2 := aB n m _ _ hn hm (by rw [h5 u hu, h5 w hw, e1])
    subst e2
    rw [← tn, ← tm, Option.some.inj (hn.symm.trans hm)]
  · obtain ⟨u, hu, dh', ch', k1, k2, -, k4, -⟩ := partner_step hC hB he hz' h' s hu'
    refine ⟨u, hu, ?_⟩
    obtain ⟨n, hn, tn, -⟩ := component_mem (h3 u hu)
    obtain ⟨m, hm, tm, -⟩ := component_mem k1
    have e1 : ch u hu = ch' := Option.some.inj ((h2 u hu).symm.trans k2)
    have e2 := aC n m _ _ hn hm (by rw [← h5 u hu, k4, e1])
    subst e2
    rw [← tn, ← tm, Option.some.inj (hn.symm.trans hm)]

theorem increments_eq {v w : CornerPath} (hv : PathRecovery v) (hw : PathRecovery w) {s : S07.Side}
    (hab : a ≤ b) (hce : c ≤ e) (hb : (b : ℝ≥0∞) < v.1) (he : (e : ℝ≥0∞) < w.1) {π : ℝ≥0 → ℝ≥0}
    (h1 : BijOn π (rest v s a b F) (rest w s c e G))
    (h2 : ∀ u ∈ rest v s a b F, sideJump w s (π u) = sideJump v s u) :
    localIncrement v s a b F = localIncrement w s c e G := by
  refine tendsto_nhds_unique (increment_limit hv s hab hb F)
    ((increment_limit hw s hce he G).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ : (0 : ℝ) < δ := hδ
  have k : ∀ (v : CornerPath) (a b F), keep v s a b F δ = {u ∈ rest v s a b F | δ < |sideJump v s u|} := by
    intro v a b F
    ext u
    refine ⟨fun h => ⟨⟨h.1, fun h0 => ?_, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩
    have := h.2.1; rw [h0, abs_zero] at this; exact lt_asymm this hδ
  symm
  refine finsum_mem_eq_of_bijOn π ?_ fun u hu => (h2 u (by rw [k] at hu; exact hu.1)).symm
  rw [k, k]
  refine ⟨fun u hu => ⟨h1.mapsTo hu.1, by rw [h2 u hu.1]; exact hu.2⟩,
    h1.injOn.mono fun u hu => hu.1, fun u' hu' => ?_⟩
  obtain ⟨u, hu, rfl⟩ := h1.surjOn hu'.1
  exact ⟨u, ⟨hu, by rw [← h2 u hu]; exact hu'.2⟩, rfl⟩

theorem counts_eq {v w : CornerPath} {s : S07.Side} (hb : (b : ℝ≥0∞) < v.1) (he : (e : ℝ≥0∞) < w.1)
    {π : ℝ≥0 → ℝ≥0} (h1 : BijOn π (rest v s a b F) (rest w s c e G))
    (h2 : ∀ u ∈ rest v s a b F, sideJump w s (π u) = sideJump v s u) {ε : ℝ} (hε : 0 < ε) :
    positiveJumpCount v s a b ε F = positiveJumpCount w s c e ε G := by
  have k : ∀ (v : CornerPath) (a b : ℝ≥0) (F) (_ : (b : ℝ≥0∞) < v.1),
      {u : ℝ≥0 | u ∈ Ioc a b ∧ (u : ℝ≥0∞) < v.1 ∧ ε < sideJump v s u ∧ (u, s) ∉ F} =
        {u ∈ rest v s a b F | ε < sideJump v s u} := by
    intro v a b F hb
    ext u
    exact ⟨fun h => ⟨⟨h.1, (hε.trans h.2.2.1).ne', h.2.2.2⟩, h.2.2.1⟩, fun h => ⟨h.1.1,
      (ENNReal.coe_le_coe.2 h.1.1.2).trans_lt hb, h.2, h.1.2.2⟩⟩
  unfold positiveJumpCount
  rw [k v a b F hb, k w c e G he]
  congr 1
  refine BijOn.ncard_eq (f := π) ⟨fun u hu => ⟨h1.mapsTo hu.1, by rw [h2 u hu.1]; exact hu.2⟩,
    h1.injOn.mono fun u hu => hu.1, fun u' hu' => ?_⟩
  obtain ⟨u, hu, rfl⟩ := h1.surjOn hu'.1
  exact ⟨u, ⟨hu, by rw [← h2 u hu]; exact hu'.2⟩, rfl⟩

/-- **Increments and clocks of matched segments.** -/
theorem segment_eq (hB : MatchedJumps B) (hC : MatchedJumps C) (rB : PathRecovery (branchPath B))
    (rC : PathRecovery (branchPath C)) (hab : a ≤ b) (hce : c ≤ e)
    (hb : (b : ℝ≥0∞) < (branchPath B).1) (he : (e : ℝ≥0∞) < (branchPath C).1)
    (hz : SameSizes B C f g U) (hz' : SameSizes C B g f U) (aB : Apart B f) (aC : Apart C g)
    (h : SharedJumps B C f g a b c e U F G) (h' : SharedJumps C B g f c e a b U G F) :
    (∀ s, localIncrement (branchPath B) s a b F = localIncrement (branchPath C) s c e G) ∧
      elapsedClock (branchPath B) a b F = elapsedClock (branchPath C) c e G := by
  have key := fun s => exists_partner hB hC hb he hz hz' aB aC h h' s
  refine ⟨fun s => ?_, ?_⟩
  · obtain ⟨π, h1, h2⟩ := key s
    exact increments_eq rB rC hab hce hb he h1 fun u hu => (h2 u hu).1
  · obtain ⟨π, h1, h2⟩ := key .left
    obtain ⟨ρ, h3, h4⟩ := key .right
    unfold elapsedClock bothPositiveCount
    congr 1
    funext n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [counts_eq hb he h1 (fun u hu => (h2 u hu).1) hε,
      counts_eq hb he h3 (fun u hu => (h4 u hu).1) hε]

end CriticalFK.P229
