import CriticalFK.P581Helper
import CriticalFK.P581Trace
import CriticalFK.P581Rare

/-! P581: two protected labels which reach the same offspring disk from distant bases have distant slots
in it (pp. 184, 197--198). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

section Finite
variable (T : SegmentTrace)

def behind (t : ℕ) (i : Fin 2) (past : Bool) (r : ℝ) : Aperture :=
  T.aperture (T.label t i) past (if past then t - ⌈r⌉₊ else t + ⌈r⌉₊)

/-- The label stays farther than `B` from both ends from its aperture up to `k+1` units from its base, and
the aperture is farther than `k+2` units away. -/
structure Clear (t : ℕ) (i : Fin 2) (past : Bool) (r : ℝ) (k : ℕ) (B : ℝ) : Prop where
  some : (behind T t i past r).kind ≠ .none
  wall : (behind T t i past r).kind ≠ .initialWall
  far : ∀ v ≤ T.steps.length, (if past then (behind T t i past r).step ≤ v ∧ (v:ℝ) + (k+1)*r ≤ t
      else (t:ℝ) + (k+1)*r ≤ v ∧ v ≤ (behind T t i past r).step+1) →
    B < |((T.height v - T.label t i : ℤ) : ℝ)| ∧ B < |((T.label t i - T.floor v : ℤ) : ℝ)|
  crossing : (k+2)*r < |(t:ℝ) - (behind T t i past r).step|

variable {T} {t t' : ℕ} {i i' : Fin 2} {past past' : Bool} {r B : ℝ} {k k' : ℕ}

theorem Clear.behind_past (h : Clear T t i true r k B) : (behind T t i true r).step < T.steps.length ∧
    ((behind T t i true r).step:ℝ) + (k+2)*r < t ∧ ¬ T.Inside (T.label t i) (behind T t i true r).step := by
  have h1 := h.crossing
  have h2 := h.some
  have h3 := h.wall
  unfold behind at h1 h2 h3 ⊢
  simp only [ite_true] at h1 h2 h3 ⊢
  rcases P580.aperture_past_cases T (H := T.label t i) (t - ⌈r⌉₊) with h4 | ⟨h4,-⟩ | ⟨-,h4,h5,h6,-⟩
  · exact absurd h4 h2
  · exact absurd h4 h3
  · have : ((T.aperture (T.label t i) true (t - ⌈r⌉₊)).step : ℝ) < t := by
      exact_mod_cast h4.trans_le (Nat.sub_le _ _)
    rw [abs_of_pos (by linarith)] at h1
    exact ⟨by omega,by linarith,h6⟩

theorem Clear.behind_future (h : Clear T t i false r k B) : (behind T t i false r).step ≤ T.steps.length ∧
    (t:ℝ) + (k+2)*r < (behind T t i false r).step ∧ T.Inside (T.label t i) (behind T t i false r).step := by
  have h1 := h.crossing
  have h2 := h.some
  unfold behind at h1 h2 ⊢
  simp only [Bool.false_eq_true, ite_false] at h1 h2 ⊢
  have key : ∀ u : ℕ, t + ⌈r⌉₊ ≤ u → (k+2)*r < |(t:ℝ) - u| → (t:ℝ) + (k+2)*r < u := by
    intro u hu h
    have : (t:ℝ) ≤ u := by exact_mod_cast (Nat.le_add_right _ _).trans hu
    rw [abs_of_nonpos (by linarith)] at h
    linarith
  rcases P580.aperture_future_cases T (H := T.label t i) (t + ⌈r⌉₊) with h4 | ⟨-,h4,h5,h6⟩ | ⟨-,h4,h5,-,h6⟩
  · exact absurd h4 h2
  · exact ⟨h4.le, key _ (h4 ▸ h5) h1, h6 _ (h4 ▸ h5) h4.le⟩
  · exact ⟨h5.le, key _ h4 h1, h6 _ h4 le_rfl⟩

theorem Clear.at_step (hr : 1 ≤ r) (h : Clear T t i past r k B) : (behind T t i past r).step ≤ T.steps.length ∧
    ∀ v, v = (behind T t i past r).step ∨ v = (behind T t i past r).step+1 → v ≤ T.steps.length →
      B < |((T.height v - T.label t i : ℤ) : ℝ)| ∧ B < |((T.label t i - T.floor v : ℤ) : ℝ)| := by
  cases past with
  | true =>
    obtain ⟨h1,h2,-⟩ := h.behind_past
    refine ⟨h1.le,fun v hv hl => h.far v hl ?_⟩
    simp only [ite_true]
    refine ⟨by omega,?_⟩
    have : (v:ℝ) ≤ (behind T t i true r).step + 1 := by exact_mod_cast (by omega : v ≤ (behind T t i true r).step + 1)
    nlinarith
  | false =>
    obtain ⟨h1,h2,-⟩ := h.behind_future
    refine ⟨h1,fun v hv hl => h.far v hl ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨?_,by omega⟩
    have : ((behind T t i false r).step : ℝ) ≤ v := by exact_mod_cast (by omega : (behind T t i false r).step ≤ v)
    nlinarith

theorem label_far {H : ℤ} {v : ℕ} (h : B < |((T.height v - H : ℤ) : ℝ)| ∧ B < |((H - T.floor v : ℤ) : ℝ)|)
    (i : Fin 2) : B < |((T.label v i - H : ℤ) : ℝ)| := by
  unfold SegmentTrace.label
  split_ifs
  · exact h.1
  · have := h.2
    rwa [← Int.cast_abs, abs_sub_comm, Int.cast_abs] at this

theorem apart_mixed (h : Clear T t i true r k B) (h' : Clear T t' i' false r k' B) (hr : 1 ≤ r)
    (hu : (behind T t i true r).step = (behind T t' i' false r).step) :
    B < |((T.label t i - T.label t' i' : ℤ) : ℝ)| := by
  obtain ⟨-,-,h3⟩ := h.behind_past
  obtain ⟨h4,-,h5⟩ := h'.behind_future
  obtain ⟨h6,h7⟩ := (h'.at_step hr).2 _ (Or.inl rfl) h4
  rw [hu] at h3
  set u := (behind T t' i' false r).step
  obtain ⟨g1,g2⟩ := h5
  rw [abs_of_pos (by exact_mod_cast (by omega : 0 < T.height u - T.label t' i'))] at h6
  rw [abs_of_pos (by exact_mod_cast (by omega : 0 < T.label t' i' - T.floor u))] at h7
  unfold SegmentTrace.Inside at h3
  rw [not_and_or, not_lt, not_lt] at h3
  rcases h3 with h3 | h3
  · have : ((T.label t' i' - T.floor u : ℤ) : ℝ) ≤ ((T.label t' i' - T.label t i : ℤ) : ℝ) := by
      exact_mod_cast (by omega : T.label t' i' - T.floor u ≤ T.label t' i' - T.label t i)
    rw [← Int.cast_abs, abs_sub_comm, Int.cast_abs]
    exact h7.trans_le (this.trans (le_abs_self _))
  · have : ((T.height u - T.label t' i' : ℤ) : ℝ) ≤ ((T.label t i - T.label t' i' : ℤ) : ℝ) := by
      exact_mod_cast (by omega : T.height u - T.label t' i' ≤ T.label t i - T.label t' i')
    exact h6.trans_le (this.trans (le_abs_self _))

theorem apart_same (h : Clear T t i past r k B) (h' : Clear T t' i' past r k' B) (hr : 1 ≤ r)
    (hu : (behind T t i past r).step = (behind T t' i' past r).step)
    (hk : (t:ℝ) + (k+1)*r ≤ t') (hk' : (t:ℝ) + (k'+1)*r ≤ t') :
    B < |((T.label t i - T.label t' i' : ℤ) : ℝ)| := by
  have h0 : (t:ℝ) ≤ t' := by
    have : 0 ≤ (k+1)*r := by positivity
    linarith
  have h0' : t ≤ t' := by exact_mod_cast h0
  cases past with
  | true =>
    obtain ⟨-,h2,-⟩ := h.behind_past
    have hst : (behind T t i true r).step ≤ t := by
      have : 0 ≤ (k+2)*r := by positivity
      exact_mod_cast (by linarith : ((behind T t i true r).step : ℝ) ≤ t)
    have ht' : t ≤ T.steps.length := by
      by_contra hn
      have h8 := h.some
      have h9 := h'.some
      unfold behind at h9
      simp only [ite_true] at h9
      rcases P580.aperture_past_cases T (H := T.label t' i') (t' - ⌈r⌉₊) with h4 | ⟨-,-,h4,-⟩ | ⟨-,-,h4,-,-⟩
      · exact h9 h4
      all_goals
        have h5 : t ≤ t' - ⌈r⌉₊ := by
          have h6 : ⌈r⌉₊ ≤ t' - t := by
            rw [Nat.ceil_le, Nat.cast_sub h0']
            have : r ≤ (k'+1)*r := by nlinarith [(Nat.cast_nonneg k' : (0:ℝ) ≤ k')]
            linarith
          omega
        omega
    refine label_far (h'.far t ht' ?_) i
    simp only [ite_true]
    exact ⟨hu ▸ hst, hk'⟩
  | false =>
    obtain ⟨h1,h2,-⟩ := h'.behind_future
    have hst : t' ≤ (behind T t' i' false r).step := by
      have : 0 ≤ (k'+2)*r := by positivity
      exact_mod_cast (by linarith : (t':ℝ) ≤ (behind T t' i' false r).step)
    have := label_far (h.far t' (hst.trans h1) (by
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨hk,by omega⟩)) i'
    rwa [← Int.cast_abs, abs_sub_comm, Int.cast_abs] at this

theorem apart_labels (h : Clear T t i past r k B) (h' : Clear T t' i' past' r k' B) (hr : 1 ≤ r)
    (hu : (behind T t i past r).step = (behind T t' i' past' r).step)
    (hk : (k+1)*r ≤ |(t:ℝ)-t'|) (hk' : (k'+1)*r ≤ |(t:ℝ)-t'|) :
    B < |((T.label t i - T.label t' i' : ℤ) : ℝ)| := by
  have sw : ∀ {x y : ℤ}, B < |((x-y : ℤ) : ℝ)| → B < |((y-x : ℤ) : ℝ)| := by
    intro x y h
    rwa [← Int.cast_abs, abs_sub_comm, Int.cast_abs] at h
  by_cases hp : past = past'
  · subst hp
    rcases le_total (t:ℝ) t' with h0 | h0
    · rw [abs_of_nonpos (by linarith)] at hk hk'
      exact apart_same h h' hr hu (by linarith) (by linarith)
    · rw [abs_of_nonneg (by linarith)] at hk hk'
      exact sw (apart_same h' h hr hu.symm (by linarith) (by linarith))
  · cases past <;> cases past' <;> simp only [not_true_eq_false, reduceCtorEq, not_false_eq_true] at hp
    · exact sw (apart_mixed h' h hr hu.symm)
    · exact apart_mixed h h' hr hu

end Finite

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- A protected half in the limit. -/
structure Prot (x : PassageArray c.moment) (a : Fin c.moment) (b : S21.Bit) : Prop where
  some : (lim x a b).kind ≠ .none
  wall : (lim x a b).kind ≠ .initialWall
  margin : ⨆ k, (lim x a b).margin k = ∞
  crossing : (lim x a b).crossing = ∞

theorem near_clear (hs : S20.AdmissibleSequence c s) {x : PassageArray c.moment} {a : Fin c.moment}
    {b : S21.Bit} (h : Prot x a b) (M : ℝ) : ∃ k : ℕ, ∀ᶠ p in near c buffers s interval x,
      Clear p.2.1.1.trace (base p a) b.coordinate (!b.forward) (rad s p) k (M * unit s p) := by
  obtain ⟨k,hk⟩ := lt_iSup_iff.1 (show ENNReal.ofReal M < ⨆ k, (lim x a b).margin k by
    rw [h.margin]; exact ENNReal.ofReal_lt_top)
  have h0 := near_zero_aperture (buffers := buffers) (s := s) (interval := interval) x a b.coordinate (!b.forward)
  refine ⟨k,?_⟩
  filter_upwards [((continuous_margin k).continuousAt.tendsto.comp h0).eventually_const_lt hk,
    (continuous_crossing.continuousAt.tendsto.comp h0).eventually_const_lt (u := ENNReal.ofReal (k+2)) (by
      change _ < (lim x a b).crossing; rw [h.crossing]; exact ENNReal.ofReal_lt_top),
    near_kind (buffers := buffers) (s := s) (interval := interval) x a b.coordinate (!b.forward),
    unit_large (buffers := buffers) (interval := interval) hs 1 x,
    rad_large (buffers := buffers) (interval := interval) hs 1 x] with p h1 h2 h3 h4 h5
  refine ⟨fun h6 => h.some (h3.symm.trans h6), fun h6 => h.wall (h3.symm.trans h6),
    (P580.margin_clear (by linarith) h1).2, P580.div_lt (by linarith) h2⟩

/-- Joint separation of two protected bases. -/
theorem near_apart (hs : S20.AdmissibleSequence c s) (hb : buffers.Admissible) {x : PassageArray c.moment}
    {a a' : Fin c.moment} {b b' : S21.Bit} (h : Prot x a b) (h' : Prot x a' b') {E : ℝ} (hE : 1 ≤ E)
    {l : ℕ → ℕ} (hl : ∀ᶠ n in atTop, ∀ i ∈ S20.logLevels c (s n), (l n : ℝ) ≤ levelPerimeter c (s n) i) :
    ∃ A : ℕ, ∀ᶠ p in near c buffers s interval x, p.2 ∉ CloseBases c (s p.1) (A+1) →
      p.2.1 ∉ RingBad (l p.1) → ∀ q q' k k', charge s p a b k = some q → charge s p a' b' k' = some q' →
        rad s p < |(p.2.1.2 a : ℝ) - p.2.1.2 a'| → q.aperture.step = q'.aperture.step →
          E * unit s p ≤ S20.cyclicSeparation (p.2.1.1.trace.fillingAt q.aperture.step).1 q.slot q'.slot := by
  obtain ⟨k,hk⟩ := near_clear (buffers := buffers) (interval := interval) hs h (2*E+3)
  obtain ⟨k',hk'⟩ := near_clear (buffers := buffers) (interval := interval) hs h' (2*E+3)
  refine ⟨k+k',?_⟩
  filter_upwards [hk, hk', near_placed (interval := interval) hb hs 0 le_rfl x,
    unit_large (buffers := buffers) (interval := interval) hs 1 x,
    rad_large (buffers := buffers) (interval := interval) hs 1 x,
    near_ev (Q := fun n z => (l n : ℝ) ≤ levelPerimeter c (s n) z.2) (hl.mono fun n h z hz => h _ hz.1) x]
    with p h1 h2 h3 h4 h5 h6 h7 h8 q q' m m' hq hq' h9 hu
  have hP0 : 0 < unit s p := by linarith
  have hgap : ((k+k' : ℕ) + 1 : ℝ) * rad s p < |(p.2.1.2 a : ℝ) - p.2.1.2 a'| := by
    by_contra hn
    exact h7 ⟨a,a',h9,not_lt.1 hn⟩
  rw [← (h3 a).1, ← (h3 a').1] at hgap
  push_cast at hgap
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hk0' : (0:ℝ) ≤ k' := Nat.cast_nonneg k'
  obtain ⟨g1,-,g3,-⟩ := P580.charge_data hq
  obtain ⟨g1',-,g3',-⟩ := P580.charge_data hq'
  have e : q.aperture = behind p.2.1.1.trace (base p a) b.coordinate (!b.forward) (rad s p) := g1
  have e' : q'.aperture = behind p.2.1.1.trace (base p a') b'.coordinate (!b'.forward) (rad s p) := g1'
  have hH := apart_labels h1 h2 h5 (by rw [← e, ← e', hu]) (le_trans (by nlinarith) hgap.le)
    (le_trans (by nlinarith) hgap.le)
  obtain ⟨-,f1⟩ := h1.at_step h5
  obtain ⟨f0,f2⟩ := h2.at_step h5
  rw [← e] at f1
  rw [← e', ← hu] at f2 f0
  rw [← hu] at g3'
  set D := ⌈2*E*unit s p⌉₊ with hD
  have hD1 : 2*E*unit s p ≤ D := Nat.le_ceil _
  have hD2 := Nat.ceil_lt_add_one (show 0 ≤ 2*E*unit s p by positivity)
  have hD3 : ((D+2 : ℕ) : ℝ) ≤ (2*E+3) * unit s p := by push_cast; linarith
  have key : ∀ {m : ℤ}, (2*E+3) * unit s p < |(m:ℝ)| → ((D+2 : ℕ) : ℤ) < |m| := by
    intro m hm
    have := hD3.trans_lt hm
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have hap := slots_apart p.2.1.1.main (l := l p.1) (D := D) (u := q.aperture.step) ?_
    (fun y hy hy' => h8 ⟨y,hy,hy'⟩)
    (H := p.2.1.1.trace.label (base p a) b.coordinate) (H' := p.2.1.1.trace.label (base p a') b'.coordinate)
    ⟨key (f1 _ (Or.inl rfl) f0).1, key (f1 _ (Or.inl rfl) f0).2⟩
    ⟨key (f2 _ (Or.inl rfl) f0).1, key (f2 _ (Or.inl rfl) f0).2⟩
    (fun hl => ⟨key (f1 _ (Or.inr rfl) hl).1, key (f1 _ (Or.inr rfl) hl).2⟩)
    (fun hl => ⟨key (f2 _ (Or.inr rfl) hl).1, key (f2 _ (Or.inr rfl) hl).2⟩)
    (by have := key hH; push_cast at this; omega) g3 g3'
  · exact le_trans (by linarith) hap
  · have h10 : (l p.1 : ℝ) ≤ D := by
      change (l p.1 : ℝ) ≤ unit s p at h6
      refine h6.trans (le_trans ?_ hD1)
      nlinarith
    exact_mod_cast h10

end CriticalFK.P581
