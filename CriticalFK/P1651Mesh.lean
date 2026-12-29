import CriticalFK.P1651View

/-! P1651: the moduli for sweeps, ends and rings pass to every recoupling. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1651
open I01 P1641

abbrev Family := (v : Key) → Set (Set (ST1.FlagSphere v.1.map.1.val))

def sweeps (s P : ℝ) : Family := fun v => {C | ∃ l r : ℕ, (r : ℝ) - l ≤ s * F05.peelingTime P ∧
  (∀ i e, l ≤ i → i < r → v.trace[i]? = some e → (stepSize e.step : ℝ) ≤ s * P) ∧ C = v.explored l r}

def ends (t P : ℝ) : Family := fun v => {C | ∃ (l : ℕ) (z : PeelState v.1.map),
  t * F05.peelingTime P ≤ l ∧ v.state l = some z ∧ C = z.disk.cell}

def centralSlices (s P : ℝ) : Family := fun v => {C | ∃ lo hi : ℕ, (hi : ℝ) - lo ≤ s * P ∧ C = v.central.slice lo hi}

def ringSlices (s P : ℝ) : Family := fun v => {C | ∃ (l : ℕ) (z : PeelState v.1.map) (e : PeelEvent v.1.map),
  v.state l = some z ∧ v.trace[l]? = some e ∧ ∃ lo hi : ℕ, (hi : ℝ) - lo ≤ s * P ∧ C = (v.ring z e).slice lo hi}

theorem sweep_transfers : P1382.Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law, SweepMesh y.primary ω := by
  refine transfers_point (fun Ω _ p ω => SweepMesh p ω) (I := S12.Address × ℕ × ℕ)
    (fun i P => smallEvent i.1 [] (sweeps (unitFrac i.2.2) P) (unitFrac i.2.1))
    (fun i P => smallEvent_measurable _ _ _ _) (fun κ Ω _ x hx => (mesh_of_surface hx).mono fun ω h => h.1) ?_
  intro Ω Ω' _ _ p ω q ω' ⟨h1,h2,_,hk⟩ hp a ε hε
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  obtain ⟨s,hs,hev⟩ := hp a (unitFrac n) (unitFrac_pos n)
  obtain ⟨m,hm⟩ := exists_unitFrac hs
  refine ⟨unitFrac m,unitFrac_pos m,?_⟩
  have h3 := hk (a,n,m) (by
    filter_upwards [hev, h1] with j hj h1
    refine mem_of_small ?_
    rintro C ⟨l,r,h4,h5,rfl⟩
    rw [explored_key]
    exact hj l r (h4.trans (mul_le_mul_of_nonneg_right hm.le (time_nonneg h1))) fun i e hi hr he =>
      (h5 i e hi hr he).trans (mul_le_mul_of_nonneg_right hm.le (by linarith)))
  filter_upwards [h3] with j hj l r h4 h5
  exact small_of_mem hn hj ⟨l,r,h4,h5,(explored_key a [] _ l r).symm⟩

/-- A rational time between a time and a lifetime. -/
theorem exists_time {t : ℝ} {L : ℝ≥0∞} (h : ENNReal.ofReal t < L) :
    ∃ q : ℚ, t < q ∧ ENNReal.ofReal (q : ℝ) < L := by
  obtain ⟨q,-,h1,h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
  exact ⟨q,lt_of_not_ge fun h3 => (ENNReal.ofReal_le_ofReal h3).not_gt h1,h2⟩

theorem end_transfers : P1382.Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law, EndMesh y.primary ω := by
  refine transfers_point (fun Ω _ p ω => EndMesh p ω) (I := S12.Address × ℕ × ℚ)
    (fun i P => smallEvent i.1 [] (ends i.2.2 P) (unitFrac i.2.1))
    (fun i P => smallEvent_measurable _ _ _ _) (fun κ Ω _ x hx => (mesh_of_surface hx).mono fun ω h => h.2.1) ?_
  intro Ω Ω' _ _ p ω q ω' ⟨h1,h2,hl,hk⟩ hp a ε hε v hv
  rw [hl] at hv
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  obtain ⟨h0,t,ht,htL,hev⟩ := hp a (unitFrac n) (unitFrac_pos n) v hv
  obtain ⟨t',h3,h4⟩ := exists_time htL
  refine ⟨h0,t',ht.trans h3,h4,?_⟩
  have h5 := hk (a,n,t') (by
    filter_upwards [hev, h1] with j hj h1
    refine mem_of_small ?_
    rintro C ⟨l,z,h6,h7,rfl⟩
    exact hj l z ((mul_le_mul_of_nonneg_right h3.le (time_nonneg h1)).trans h6) ((state_key a [] _ l).symm.trans h7))
  filter_upwards [h5] with j hj l z h6 h7
  exact small_of_mem hn hj ⟨l,z,h6,(state_key a [] _ l).trans h7,rfl⟩

theorem central_transfers : P1382.Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law, ∀ ε : ℝ, 0 < ε →
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * y.primary.scale j →
      Small ε (y.primary.placement ω j '' (centralPanel (y.primary.finite j ω)).slice lo hi) := by
  refine transfers_point (fun Ω _ p ω => ∀ ε : ℝ, 0 < ε →
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * p.scale j →
      Small ε (p.placement ω j '' (centralPanel (p.finite j ω)).slice lo hi)) (I := ℕ × ℕ)
    (fun i P => smallEvent [] [] (centralSlices (unitFrac i.2) P) (unitFrac i.1))
    (fun i P => smallEvent_measurable _ _ _ _)
    (fun κ Ω _ x hx => (mesh_of_surface hx).mono fun ω h ε hε => (h.2.2.1 ε hε).1) ?_
  intro Ω Ω' _ _ p ω q ω' ⟨h1,h2,_,hk⟩ hp ε hε
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  obtain ⟨s,hs,hev⟩ := hp (unitFrac n) (unitFrac_pos n)
  obtain ⟨m,hm⟩ := exists_unitFrac hs
  refine ⟨unitFrac m,unitFrac_pos m,?_⟩
  have h3 := hk (n,m) (by
    filter_upwards [hev, h1] with j hj h1
    refine mem_of_small ?_
    rintro C ⟨lo,hi,h4,rfl⟩
    exact hj lo hi (h4.trans (mul_le_mul_of_nonneg_right hm.le (by linarith))))
  filter_upwards [h3] with j hj lo hi h4
  exact small_of_mem hn hj ⟨lo,hi,h4,rfl⟩

theorem slices_transfers : P1382.Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law, ∀ ε : ℝ, 0 < ε →
    ∀ a : S12.Address, ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ (l : ℕ) z e,
      requestState (y.primary.finite j ω) a l = some z → (requestTrace (y.primary.finite j ω) a)[l]? = some e →
      ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * y.primary.scale j →
        Small ε (y.primary.placement ω j '' (facePanel (y.primary.finite j ω).2.1 z e).slice lo hi) := by
  refine transfers_point (fun Ω _ p ω => ∀ ε : ℝ, 0 < ε →
    ∀ a : S12.Address, ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ (l : ℕ) z e,
      requestState (p.finite j ω) a l = some z → (requestTrace (p.finite j ω) a)[l]? = some e →
      ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * p.scale j →
        Small ε (p.placement ω j '' (facePanel (p.finite j ω).2.1 z e).slice lo hi)) (I := S12.Address × ℕ × ℕ)
    (fun i P => smallEvent i.1 [] (ringSlices (unitFrac i.2.2) P) (unitFrac i.2.1))
    (fun i P => smallEvent_measurable _ _ _ _)
    (fun κ Ω _ x hx => (mesh_of_surface hx).mono fun ω h ε hε => (h.2.2.1 ε hε).2) ?_
  intro Ω Ω' _ _ p ω q ω' ⟨h1,h2,_,hk⟩ hp ε hε a
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  obtain ⟨s,hs,hev⟩ := hp (unitFrac n) (unitFrac_pos n) a
  obtain ⟨m,hm⟩ := exists_unitFrac hs
  refine ⟨unitFrac m,unitFrac_pos m,?_⟩
  have h3 := hk (a,n,m) (by
    filter_upwards [hev, h1] with j hj h1
    refine mem_of_small ?_
    rintro C ⟨l,z,e,h5,h6,lo,hi,h4,rfl⟩
    exact hj l z e ((state_key a [] _ l).symm.trans h5) h6 lo hi
      (h4.trans (mul_le_mul_of_nonneg_right hm.le (by linarith))))
  filter_upwards [h3] with j hj l z e h5 h6 lo hi h4
  exact small_of_mem hn hj ⟨l,z,e,(state_key a [] _ l).trans h5,h6,lo,hi,h4,rfl⟩

end CriticalFK.P1651
