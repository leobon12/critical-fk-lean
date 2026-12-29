import CriticalFK.P2234Slot

/-! P2234: the face step at the birth of a positive child: its number, its ring (`RingRun`), and its side. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2234
open I01 S08 P598 P2067 P1645 P2114 P2137 P2185
open P1153 (path G)
open P1374 (At)
open P1644 (len sw num J)
open P1867 (Seen RingRun)
open P2036 (nd)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : K13.Data} {V : S12.Address → K13.Visit}

/-- Lengths of sides in a state. -/
theorem len_eq {p : PrimaryData Ω} {A b : S12.Address} {j i : ℕ} (hf : mosaicCaller (p.finite j ω) A = finiteCaller (p.finite j ω) b) {z} (hz : mosaicState (p.finite j ω) A i = some z) (s : F14.Side) :
    len p ω b j i (num s) = (z.frame.sideList s).length := by
  rw [len, ← P1311.state_sides hf hz]
  cases s <;> rfl

theorem mos_eq {x : PalmSample} {A b : S12.Address} (hf : mosaicCaller x A = finiteCaller x b) (i : ℕ) : mosaicState x A i = requestState x b i := by
  simp only [mosaicState, requestState, hf]

/-- The jump of the side at a birth. -/
theorem jump_side {b n s τ f L} (h : Kid (surfaceInput x ω) b n s τ f L) (hp : nodeAt (surfaceInput x ω) b = some (nd (surfaceInput x ω) b)) : J (sw (nd (surfaceInput x ω) b) (num s)) τ := by
  have h1 := jump_left h hp
  have h2 := (alive_of hp h).2.2
  rw [P1674.side_eq] at h1
  intro h3
  rw [h3] at h1
  split_ifs at h1 <;> linarith

/-- **The ring of a birth.** -/
theorem born_run (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {b m s ρ M} (hm : Kid (surfaceInput x ω) b m s ρ true M) :
    ∃ (K : ℕ → ℕ) (R : ∀ j, RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1)), At x.primary ω b (nd (surfaceInput x ω) b) K ρ ∧
      RingRun x.primary ω (P598.kid b m) (turned (surfaceInput x ω) (P598.kid b m)) M R ∧
      ∀ᶠ j in atTop, ∃ z e runs, requestState (x.primary.finite j ω) b (K j) = some z ∧ (requestTrace (x.primary.finite j ω) b)[K j]? = some e ∧ e.step = .face s runs ∧
        R j = facePanel (x.primary.finite j ω).2.1 z e ∧ (R j).outer = runs.length := by
  have H := S.sam.fine
  have Y := ready S T
  have hv := node_nd S Y b
  have hp := (P2066.facts_of S).node_at b
  have ek : P598.kid b m = P873.child b m := P1860.kid_child b m
  obtain ⟨h0, h1, -⟩ := jump_of_born S Y hm.1
  obtain ⟨⟨K, hK, hk⟩, -⟩ := step_of_born S Y hm.1
  have hlife := (alive_of hp hm).2.1
  have hM := (alive_of hp hm).2.2
  have hGM : |G (path (nd (surfaceInput x ω) b)) ρ| = M := by
    rw [h1, ← ek]
    obtain ⟨-, c, c1, -, c2⟩ := hm
    rw [← c2]
    unfold nodeAt at c1
    change P594.perimOf ((surfaceInput x ω).1 (P598.kid b m)) = _
    split at c1
    · cases c1
    · next h => rw [h]; cases c1; rfl
  obtain ⟨A, hA⟩ := P1640.name_exists (P1160.present_all H.good) H.requests b
  obtain ⟨w, hw, hbits⟩ := S'.bits (P598.kid b m)
  have hpos : w.2.1 = true := by
    obtain ⟨-, c, c1, c2, -⟩ := hm
    unfold nodeAt at c1
    rw [show (surfaceInput x ω).1 (P598.kid b m) = .inr w from hw] at c1
    cases c1; exact c2
  -- the step is a face step
  have key : ∀ᶠ j in atTop, ∃ z e t runs, requestState (x.primary.finite j ω) b (K j) = some z ∧ (requestTrace (x.primary.finite j ω) b)[K j]? = some e ∧ e.step = .face t runs ∧
      finiteCaller (x.primary.finite j ω) (P598.kid b m) = some (freshCaller (x.primary.finite j ω).2.1 e.child true) ∧
      (facePanel (x.primary.finite j ω).2.1 z e).outer = runs.length ∧ 0 < e.child.filling.1 := by
    filter_upwards [hk, hbits, P1374.kid_pos H.base hv hK h0] with j ⟨e, c, e1, e2, e3⟩ ⟨c', c1, c2, _⟩ j4
    obtain ⟨z, z1, z2, -, -⟩ := P1479.state_before e2 e1
    rw [ek, e3] at c1
    cases c1
    rcases hs : e.step with ⟨t, k⟩ | ⟨t, runs⟩
    · exfalso
      rw [hpos] at c2
      unfold detachedCaller at c2
      rw [hs] at c2
      dsimp only at c2
      split_ifs at c2; cases c2
    · refine ⟨z, e, t, runs, z1, e1, hs, ?_, P1481.panel_outer z2 hs, j4 e e1⟩
      rw [ek, e3]
      simp [detachedCaller, hs]
  have hR : ∀ j, ∃ R : RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1), ∀ z e, requestState (x.primary.finite j ω) b (K j) = some z →
      (requestTrace (x.primary.finite j ω) b)[K j]? = some e → R = facePanel (x.primary.finite j ω).2.1 z e := by
    intro j
    by_cases h : ∃ z e, requestState (x.primary.finite j ω) b (K j) = some z ∧ (requestTrace (x.primary.finite j ω) b)[K j]? = some e
    · obtain ⟨z, e, h1, h2⟩ := h
      refine ⟨facePanel (x.primary.finite j ω).2.1 z e, fun z' e' h1' h2' => ?_⟩
      cases h1.symm.trans h1'; cases h2.symm.trans h2'; rfl
    · exact ⟨emptyPanel _, fun z e h1 h2 => absurd ⟨z, e, h1, h2⟩ h⟩
  choose R hR using hR
  have hout : Tendsto (fun j => ((R j).outer : ℝ) / x.primary.scale j) atTop (𝓝 M) := by
    rw [← hGM]
    refine P1311.tendsto_of_close fun ε hε => ?_
    filter_upwards [key, hK.size H.base hv (half_pos hε), H.base.ring b (ε / 2) (half_pos hε), H.base.scale.eventually_gt_atTop 0]
      with j ⟨z, e, t, runs, a1, a2, a3, _, a6, _⟩ q1 q2 hP
    have q3 := q1 e a2
    rw [a3] at q3
    have := P1481.outer_near hP q3 (q2 e (List.mem_of_getElem? a2) t runs a3)
    rw [hR j z e a1 a2, a6]; linarith
  have hside : ∀ᶠ j in atTop, ∃ z e runs, requestState (x.primary.finite j ω) b (K j) = some z ∧ (requestTrace (x.primary.finite j ω) b)[K j]? = some e ∧ e.step = .face s runs ∧
      R j = facePanel (x.primary.finite j ω).2.1 z e ∧ (R j).outer = runs.length := by
    have hst : ∀ t : F14.Side, t ≠ s → ∀ᶠ j in atTop, len x.primary ω b j (K j) (num t) = len x.primary ω b j (K j + 1) (num t) := fun t ht =>
      P1644.still H.base hv hlife h0 hK (by cases t <;> cases s <;> first | exact absurd rfl ht | decide) (jump_side hm hp)
    have hst' : ∀ᶠ j in atTop, ∀ t : F14.Side, t ≠ s → len x.primary ω b j (K j) (num t) = len x.primary ω b j (K j + 1) (num t) := by
      by_cases hs : s = .left
      · subst hs
        exact (hst .right (by decide)).mono fun j h t ht => by cases t; exacts [absurd rfl ht, h]
      · obtain rfl := P1649.side_right hs
        exact (hst .left (by decide)).mono fun j h t ht => by cases t; exacts [h, absurd rfl ht]
    filter_upwards [key, hst', hA, hout.eventually_const_lt (half_lt_self hM), H.base.scale.eventually_gt_atTop (6 / M), H.base.scale.eventually_gt_atTop 0]
      with j ⟨z, e, t, runs, a1, a2, a3, a4, a5, a6⟩ q1 q2 q3 q4 q5
    have hO : (R j).outer = runs.length := by rw [hR j z e a1 a2, a5]
    have hN : 3 < runs.length := by
      rw [hO, lt_div_iff₀ q5] at q3
      rw [div_lt_iff₀ hM] at q4
      have : (3:ℝ) < runs.length := by nlinarith
      exact_mod_cast this
    refine ⟨z, e, runs, a1, a2, ?_, hR j z e a1 a2, hO⟩
    by_contra hne
    have hts : t ≠ s := fun h => hne (h ▸ a3)
    have m1 : mosaicState (x.primary.finite j ω) A (K j) = some z := (mos_eq q2 _).trans a1
    have m2 : (mosaicTrace (x.primary.finite j ω) A)[K j]? = some e := by rw [P1374.trace_same q2]; exact a2
    obtain ⟨c, hc⟩ := P1312.caller_of_state (Option.isSome_iff_exists.2 ⟨z, m1⟩)
    obtain ⟨-, -, -, -, -, m3⟩ := P872.step_data hc m2
    have f1 := (P1647.face_eats hc (by have := (List.getElem?_eq_some_iff.1 m2).1; omega) m1 m2 a3 (by omega)).2.1
    have f2 := q1 t hts
    rw [len_eq q2 m1, len_eq q2 m3] at f2
    omega
  refine ⟨K, R, hK, ?_, hside⟩
  have ht : turned (surfaceInput x ω) (P598.kid b m) = P1867.leftBit (x.primary.limit ω).tree (P598.kid b m) := by
    unfold P2067.turned
    rw [ite_eq_right (by rw [ek]; exact (P1696.child_ne b m).1)]; rfl
  rw [ht]
  refine S'.face_run (A := b) hM hout ?_
  filter_upwards [key] with j ⟨z, e, t, runs, a1, a2, a3, a4, a5, a6⟩
  exact ⟨K j, z, e, t, runs, a1, a2, a3, a4, hR j z e a1 a2, by rw [hR j z e a1 a2, a5], a6⟩

end CriticalFK.P2234
#print axioms CriticalFK.P2234.born_run
