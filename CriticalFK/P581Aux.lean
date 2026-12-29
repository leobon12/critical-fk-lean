import CriticalFK.P581Helper

/-! P581: the two auxiliary witnesses of a protected half (Lemma 11.1 (iii), pp. 197--198). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- An accessible helper which starts next to the label. -/
theorem wit_origin (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s) {x : PassageArray c.moment}
    {a : Fin c.moment} {b : S21.Bit} (hF : S20.FiniteCore (x 0 a).main)
    (hT : S20.TangentPositive (x 0 a).main b) {κ : Fin (2*c.moment)}
    (hav : ((lim x a b).helper κ).available = true)
    (hcon : ∀ k < κ, ((lim x a b).helper k).consumption = ∞)
    (hper : ((lim x a b).helper κ).perimeter = ∞) (hsd : ((lim x a b).helper κ).seedDistance = 0)
    (halt : S20.SingularCore ((lim x a b).helper κ).record ∨ S20.FiniteCore ((lim x a b).helper κ).record ∧
      ∃ e, S20.TangentPositive ((lim x a b).helper κ).record ⟨e,true⟩) (K : ℕ) (L : ℝ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ p in near c buffers s interval x, ∃ g, Reads s p a b g ∧
      S21.WitnessHolds (obs s p) (shells s p) L 1 1 α a (probe p) (assigned K p) (.auxiliary b g) 0 := by
  obtain ⟨bit,sing,hO⟩ := near_origin (buffers := buffers) (interval := interval) hs hav hper halt K
  set E := Real.exp (2*L) + 1 with hE
  have hE1 : 1 ≤ E := by have := Real.exp_pos (2*L); linarith
  have hε : 0 < min α 1 := lt_min hα one_pos
  have h0 := ((P574.helperHomeo.continuous.snd.snd.snd.snd.snd.fst.continuousAt.tendsto).comp
    (near_helper (buffers := buffers) (s := s) (interval := interval) x a b κ)).eventually_lt_const
      (u := ENNReal.ofReal (min α 1)) (by
        change ((lim x a b).helper κ).seedDistance < _; rw [hsd]; exact ENNReal.ofReal_pos.2 hε)
  filter_upwards [hO, near_bit (interval := interval) hb hs x a hF hT K, near_levels hs K x, h0,
    near_charge (buffers := buffers) (s := s) (interval := interval) hav hcon (E+1),
    near_perimeter (buffers := buffers) (interval := interval) hs hav hper (2*(E+1)),
    near_available (buffers := buffers) (s := s) (interval := interval) hav,
    unit_large (buffers := buffers) (interval := interval) hs 1 x]
    with p h1 h2 ⟨h3,h3',_⟩ h4 ⟨q,hq,h5⟩ h6 h7 h8
  have hP0 : 0 < unit s p := by linarith
  change (hread s p a b κ).seedDistance < _ at h4
  unfold hread at h4
  rw [(read_unique hq h7).2.2] at h4
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := P580.charge_data hq
  have hM1 := Nat.floor_le (show 0 ≤ E * unit s p by positivity)
  have hM2 := Nat.lt_floor_add_one (E * unit s p)
  have hM : ((⌊E * unit s p⌋₊+1 : ℕ) : ℝ) ≤ (E+1) * unit s p := by push_cast; linarith
  have hεM : min α 1 * unit s p ≤ ((⌊E * unit s p⌋₊+1 : ℕ) : ℝ) := by
    push_cast
    have : min α 1 * unit s p ≤ E * unit s p :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hE1) hP0.le
    linarith
  have h9 := h6 q hq
  obtain ⟨m1,m2,-⟩ := P580.anchor_facts (H := 0) g4 g5 g6 h5 h4 hP0 hM hεM (by
    have : (2:ℝ) * ((⌊E * unit s p⌋₊+1 : ℕ) : ℝ) < q.run.filling.1 := by linarith
    exact_mod_cast this)
  set g : S21.AuxiliaryTag c.moment := ⟨seedOf a b.coordinate, ⟨κ.1, by omega⟩,
    if b.forward then 1 else 0, .origin, bit, sing⟩ with hg
  have ht : taggedHelper p.2.1.1 p.2.1.2 (rad s p) a g = q.observation
      (p.2.1.1.trace.fillingAt q.aperture.step) := by
    refine tagged_eq hq g rfl rfl κ.2 ?_
    unfold tagPast; rw [hg]
    cases b.forward <;> simp
  refine ⟨g,⟨q,κ,hq,ht⟩,fun j hj => ⟨h2 j hj,?_⟩⟩
  have ho : (obs s p).helper a (probe p) g = q.observation (p.2.1.1.trace.fillingAt q.aperture.step) := by
    change taggedHelper p.2.1.1 p.2.1.2 ((shells s p).r (probe p)) a g = _
    rw [h3, ht]
  unfold S21.AuxiliaryTest
  dsimp only
  rw [ho, h3']
  have hclear : ∀ ccw, 1 * Real.exp (2*L) * unit s p <
      (q.before.margin (p.2.1.1.trace.fillingAt q.aperture.step) q.slot ccw : ℝ) := by
    intro ccw
    have : ((⌊E * unit s p⌋₊+1 : ℕ) : ℝ) ≤
      (q.before.margin (p.2.1.1.trace.fillingAt q.aperture.step) q.slot ccw : ℝ) := by exact_mod_cast m1 ccw
    push_cast at this
    have h10 : E * unit s p = Real.exp (2*L) * unit s p + unit s p := by rw [hE]; ring
    linarith
  exact ⟨⟨rfl,rfl,rfl,hclear false,hclear true⟩,
    m2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hP0.le), h1 q hq _ j hj⟩

/-- An earlier run which consumes the label. -/
theorem wit_obstruct (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s) {x : PassageArray c.moment}
    {a : Fin c.moment} {b : S21.Bit} (hF : S20.FiniteCore (x 0 a).main)
    (hT : S20.TangentPositive (x 0 a).main b) {κ : Fin (2*c.moment)} (hx : (near c buffers s interval x).NeBot)
    (hcon : ∀ k < κ, ((lim x a b).helper k).consumption = ∞)
    (hsrc : ∀ e, ((lim x a b).helper κ).source e = ∞) (hlad : ((lim x a b).helper κ).ladder = 0)
    (K : ℕ) (L α : ℝ) :
    ∀ᶠ p in near c buffers s interval x, ∃ g, Reads s p a b g ∧
      S21.WitnessHolds (obs s p) (shells s p) L 1 1 α a (probe p) (assigned K p) (.auxiliary b g) 0 := by
  set E := Real.exp (2*L) + 1 with hE
  have hE1 : 1 ≤ E := by have := Real.exp_pos (2*L); linarith
  have h0 := ((continuous_dist2 false).continuousAt.tendsto.comp
    (near_helper (buffers := buffers) (s := s) (interval := interval) x a b κ)).eventually_lt_const
      (u := ENNReal.ofReal 1) (by
        change ((lim x a b).helper κ).ladder < _; rw [hlad]; exact ENNReal.ofReal_pos.2 one_pos)
  have hav : ((lim x a b).helper κ).available = true := by
    by_contra hn
    have h1 := ((P574.helperHomeo.continuous.snd.fst.continuousAt.tendsto).comp
      (near_helper (buffers := buffers) (s := s) (interval := interval) x a b κ)).eventually
        ((isOpen_discrete {false}).mem_nhds (by
          change ((lim x a b).helper κ).available = false; simpa using hn))
    obtain ⟨p,h2,h3⟩ := (h1.and h0).exists
    have h4 : (hread s p a b κ).available = false := h2
    have h5 : (hread s p a b κ).available = true := ladder_available (lt_of_lt_of_le h3 le_top)
    rw [h4] at h5; simp at h5
  have h1 : ∀ᶠ p in near c buffers s interval x, ∀ e, ENNReal.ofReal (E+1) < (hread s p a b κ).source e := by
    refine eventually_all.2 fun e => ?_
    refine (((continuous_apply e).comp P574.helperHomeo.continuous.snd.snd.snd.snd.snd.snd.snd.fst).continuousAt.tendsto.comp
      (near_helper (buffers := buffers) (s := s) (interval := interval) x a b κ)).eventually_const_lt ?_
    change _ < ((lim x a b).helper κ).source e
    rw [hsrc]; exact ENNReal.ofReal_lt_top
  filter_upwards [h0, h1, near_bit (interval := interval) hb hs x a hF hT K, near_levels hs K x,
    near_charge (buffers := buffers) (s := s) (interval := interval) hav hcon (E+1),
    unit_large (buffers := buffers) (interval := interval) hs 1 x]
    with p h4 h6 h2 ⟨h3,h3',_⟩ ⟨q,hq,h5⟩ h8
  have hP0 : 0 < unit s p := by linarith
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := P580.charge_data hq
  obtain ⟨r1,r2⟩ := source_read (P := unit s p) hq
  have hseg := (P574.run_some g6).2
  have hF0 := (run_budget hseg).1
  change (hread s p a b κ).ladder < _ at h4
  unfold hread at h4 h6
  rw [r2] at h4
  have hlad' : q.ladderError < ENNReal.ofReal (1 * unit s p) := by
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hP0).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul zero_le_one] at h4
    exact h4
  have hdep : ∀ e : Fin 2, (E+1) * unit s p < (if e = 0 then q.leftDepth else q.rightDepth : ℕ) := by
    intro e
    have h7 := h6 e
    rw [r1 e] at h7
    exact nat_div_lt hP0 h7
  have hl : (E+1) * unit s p < q.leftDepth := by simpa using hdep 0
  have hr : (E+1) * unit s p < q.rightDepth := by simpa using hdep 1
  have hM1 := Nat.floor_le (show 0 ≤ E * unit s p by positivity)
  have hM2 := Nat.lt_floor_add_one (E * unit s p)
  have hM : ((⌊E * unit s p⌋₊+1 : ℕ) : ℝ) ≤ (E+1) * unit s p := by push_cast; linarith
  have hMF : ⌊E * unit s p⌋₊+1 < q.run.filling.1 := by
    have h7 : ⌊E * unit s p⌋₊+1 < q.leftDepth := by exact_mod_cast hM.trans_lt hl
    exact h7.trans (Nat.mod_lt _ hF0)
  have m1 := margins_of g4 g5 g6 h5 hP0 hM hMF
  obtain ⟨e,he⟩ := ladder_record (p.2.1.1.trace.fillingAt q.aperture.step) hseg hlad'
  set g : S21.AuxiliaryTag c.moment := ⟨seedOf a b.coordinate, ⟨κ.1, by omega⟩,
    e, .obstruction, ⟨0,!b.forward⟩, false⟩ with hg
  have ht : taggedHelper p.2.1.1 p.2.1.2 (rad s p) a g = q.observation
      (p.2.1.1.trace.fillingAt q.aperture.step) :=
    tagged_eq hq g rfl rfl κ.2 rfl
  refine ⟨g,⟨q,κ,hq,ht⟩,fun j hj => ⟨h2 j hj,?_⟩⟩
  have ho : (obs s p).helper a (probe p) g = q.observation (p.2.1.1.trace.fillingAt q.aperture.step) := by
    change taggedHelper p.2.1.1 p.2.1.2 ((shells s p).r (probe p)) a g = _
    rw [h3, ht]
  unfold S21.AuxiliaryTest
  dsimp only
  rw [ho, h3']
  have h10 : E * unit s p = Real.exp (2*L) * unit s p + unit s p := by rw [hE]; ring
  have hclear : ∀ ccw, 1 * Real.exp (2*L) * unit s p <
      (q.before.margin (p.2.1.1.trace.fillingAt q.aperture.step) q.slot ccw : ℝ) := by
    intro ccw
    have : ((⌊E * unit s p⌋₊+1 : ℕ) : ℝ) ≤
      (q.before.margin (p.2.1.1.trace.fillingAt q.aperture.step) q.slot ccw : ℝ) := by exact_mod_cast m1 ccw
    push_cast at this
    linarith
  exact ⟨⟨rfl,rfl,rfl,hclear false,hclear true,
    (by linarith : 1 * Real.exp (2*L) * unit s p < (q.leftDepth : ℝ)),
    (by linarith : 1 * Real.exp (2*L) * unit s p < (q.rightDepth : ℝ))⟩, he⟩

end CriticalFK.P581
