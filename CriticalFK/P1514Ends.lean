import CriticalFK.P1160Quiet
import CriticalFK.P1160Small
import CriticalFK.P1160Step

/-! P1514: ends of windows are eventually ordered; a triangle in the disk cut off at a jump of the limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1514
open S08 I01 P1153 P1374 P1160 P594

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- The end `f` is not the jump step itself: either no jump is there or it is the step after the jump. -/
def Past (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (f : ℕ → ℕ) (s : ℝ≥0) : Prop :=
  (G (path v) s = 0 ∧ ∀ j, f j = ⌊F05.peelingTime (p.scale j) * s⌋₊) ∨
    (G (path v) s ≠ 0 ∧ ∃ I, At p ω a v I s ∧ ∀ᶠ j in atTop, f j = I j + 1)

theorem end_cases {f s} (h : End p ω a v f s) :
    Past p ω a v f s ∨ (G (path v) s ≠ 0 ∧ ∃ I, At p ω a v I s ∧ ∀ᶠ j in atTop, f j = I j) := by
  rcases h with h | ⟨h0, I, c, hc, h1, h2⟩
  · exact .inl (.inl h)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl
    · exact .inr ⟨h0, I, h1, h2⟩
    · exact .inl (.inr ⟨h0, I, h1, h2⟩)

theorem lt_end (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f f' s s'} (h : End p ω a v f s) (h' : End p ω a v f' s')
    (hs : s < s') : ∀ᶠ j in atTop, f j < f' j :=
  lt_ev g tendsto_id (h.tendsto g hv) (h'.tendsto g hv) (NNReal.coe_lt_coe.2 hs)

/-- An end at or before a past end stays before it. -/
theorem le_past (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f f' s s'} (hf : End p ω a v f s) (h : Past p ω a v f s)
    (h' : End p ω a v f' s') (hs : s' ≤ s) : ∀ᶠ j in atTop, f' j ≤ f j := by
  rcases hs.lt_or_eq with h1 | rfl
  · exact (lt_end g hv h' hf h1).mono fun j h => h.le
  · rcases h with ⟨h0, h⟩ | ⟨h0, I, h1, h2⟩
    · obtain ⟨-, h3⟩ := h'.resolve_right fun h => h.1 h0
      exact Eventually.of_forall fun j => by rw [h, h3]
    · obtain ⟨-, I', c, hc, h3, h4⟩ := h'.resolve_left fun h => h0 h.1
      filter_upwards [h2, h4, h1.same g hv h3] with j q1 q2 q3
      omega

/-- **The order of two ends is eventually constant.** -/
theorem end_order (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f f' s s'} (h : End p ω a v f s) (h' : End p ω a v f' s') :
    (∀ᶠ j in atTop, f j ≤ f' j) ∨ ∀ᶠ j in atTop, f' j < f j := by
  rcases lt_trichotomy s s' with h1 | rfl | h1
  · exact .inl ((lt_end g hv h h' h1).mono fun j h => h.le)
  · rcases end_cases h' with h2 | ⟨h0, I, h2, h3⟩
    · exact .inl (le_past g hv h' h2 h le_rfl)
    · rcases h with h | ⟨-, I', c, hc, h4, h5⟩
      · exact (h0 h.1).elim
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl
        · left; filter_upwards [h3, h5, h2.same g hv h4] with j q1 q2 q3; omega
        · right; filter_upwards [h3, h5, h2.same g hv h4] with j q1 q2 q3; omega
  · exact .inr (lt_end g hv h' h h1)

/-- **A triangle in the disk cut off at a jump.** -/
theorem jump_flag (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hv : (p.limit ω).tree a = .inr v) {n : S12.Address}
    (hf : P873.Follows p ω n a) {τ : ℝ≥0} (hτ : τ ≤ top v) (h0 : G (path v) τ ≠ 0) {I : ℕ → ℕ} (hI : At p ω a v I τ) :
    ∀ᶠ j in atTop, ∃ (e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1)) (t : ST1.Flag (ST4.size (p.finite j ω).1)),
      (mosaicTrace (p.finite j ω) n)[I j]? = some e ∧ (.inl t) ∈ range e.child.dart := by
  obtain ⟨I', k, h1, h2⟩ := jump_kid g hv hτ h0
  have hA := area_tendsto g hG (P873.child a k)
  have hpos : 0 < area (p.limit ω) (P873.child a k) := (hG (P873.child a k)).area_pos
  filter_upwards [h2, hI.same g hv h1, hf, hA.eventually (lt_mem_nhds hpos)] with j ⟨e, c, q1, q2, q3⟩ q4 q5 q6
  have h3 : diskSize (P873.child a k) (p.finite j ω) ≠ 0 := by
    intro h
    rw [h] at q6
    simp at q6
  have h4 : (flags (p.finite j ω) (P873.child a k)).Nonempty := by
    rw [← Finset.card_pos, flags_card]
    omega
  obtain ⟨t, ht⟩ := h4
  obtain ⟨-, d, hd, ht⟩ := Finset.mem_filter.1 ht
  obtain rfl := Option.some.inj (hd.symm.trans q3)
  rw [P505.detachedCaller_disk] at ht
  exact ⟨e, t, by rw [P1374.trace_same q5, q4]; exact q1, ht⟩

theorem tendsto_nat {N : ℕ → ℕ} {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ j in atTop, c * P j ≤ N j) : Tendsto N atTop atTop :=
  tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' _ h (hP.const_mul_atTop hc))

theorem blue_tendsto (g : Base p ω) : Tendsto (fun j => palmBlue (p.finite j ω)) atTop atTop := by
  refine tendsto_nat g.scale (half_pos g.len) ?_
  filter_upwards [g.blue.eventually (lt_mem_nhds (half_lt_self g.len)), g.scale.eventually_gt_atTop 0] with j h1 h2
  exact ((lt_div_iff₀ h2).1 h1).le

/-- **The outer length of a ring at a jump goes to infinity.** -/
theorem ring_large (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {n : S12.Address} (hf : P873.Follows p ω n a)
    {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0) {I : ℕ → ℕ} (hI : At p ω a v I τ) (N : ℕ) :
    ∀ᶠ j in atTop, ∀ (e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1)) side runs,
      (mosaicTrace (p.finite j ω) n)[I j]? = some e → e.step = .face side runs → N ≤ runs.length := by
  have hp := abs_pos.2 h0
  have hq : 0 < |G (path v) τ| / 4 := by positivity
  filter_upwards [hI.size g hv hq, g.ring a _ hq, hf, g.scale.eventually_gt_atTop 0,
    (g.scale.const_mul_atTop hq).eventually_ge_atTop (N : ℝ)] with j h1 h2 h3 h4 h5 e side runs he hs
  rw [P1374.trace_same h3] at he
  have h6 := (abs_le.1 (h1 e he)).1
  have h7 := abs_lt.1 (h2 e (List.mem_of_getElem? he) side runs hs)
  have h8 : 3 * (|G (path v) τ| / 4) ≤ (stepSize e.step : ℝ) / p.scale j := by linarith
  rw [le_div_iff₀ h4] at h8
  simp only [hs, stepSize, Nat.cast_max] at h8
  have h9 : (max (runs.length : ℝ) (runs.sum : ℝ)) ≤ runs.length + |G (path v) τ| / 4 * p.scale j :=
    max_le (by nlinarith) (by linarith)
  have : (N : ℝ) ≤ runs.length := by nlinarith
  exact_mod_cast this

end CriticalFK.P1514
