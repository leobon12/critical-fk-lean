import CriticalFK.P1232Slots
import CriticalFK.P909Data
import CriticalFK.P910Walk
import CriticalFK.P956Geometry
import CriticalFK.P957Slots
import CriticalFK.P488Paths
import CriticalFK.P913FrameCells

/-! P1232: finite side at one root. Which entries a detached disk keeps, and the place of a kept entry on the rim of the root. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1232
open I01 S08 S48 P656 P658 P842 P909

theorem slot_near {p : ℕ} (hp : 0 < p) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : (slot p u : ℝ) / p ≤ u ∧ u < (slot p u : ℝ) / p + 1 / p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h0 : 0 ≤ u * p := mul_nonneg hu.1 hp'.le
  have h1 : ⌊u * p⌋₊ < p := (Nat.floor_lt h0).2 (by nlinarith [hu.2])
  rw [P957.slot_eq hp, Nat.mod_eq_of_lt h1, ← add_div, div_le_iff₀ hp', lt_div_iff₀ hp']
  exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩

theorem idx_of {l : List ℕ} (hl : l.Nodup) {s t : ℕ} (h : l[s]? = some t) : l.idxOf t = s := by
  obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact hl.idxOf_getElem s hs

theorem caller_event {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {ev} (h : ev ∈ callerTrace x c) :
    ∃ z, IsPeelEvent x z ev := by
  unfold callerTrace at h
  cases ht : c.target x with
  | none => simp [ht] at h
  | some t => rw [ht] at h; exact trace_event _ _ h

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w : Window)

theorem start_disk : (startCaller J u w).disk = J.interior := by cases w <;> rfl
theorem start_pool : (startCaller J u w).poolKey = J.interior.key := by cases w <;> rfl
theorem start_rim : (startCaller J u w).originalRim = J.interior.boundary.rotate (startCaller J u w).sourceIndex := by
  cases w
  · rfl
  · exact (List.rotate_zero _).symm

theorem interior_inj : Function.Injective J.interior.dart := P913.interior_injective J

theorem start_valid (hD : 0 < D.1) : CallerValid (x := seeded J u) (startCaller J u w) := by
  cases w with
  | none => exact fresh_valid (x := seeded J u) J.interior (interior_inj J) true
  | some p => exact ⟨interior_inj J, fun _ ht => List.mem_of_mem_take (List.mem_of_mem_drop ht), .inl hD⟩

/-- The entry `j` of the root list as a slot of the rim. -/
theorem start_entry (hD : 0 < D.1) (j : ℕ) : ∃ t, (startCaller J u w).targetAt (seeded J u) j = some t ∧ t ∈ J.interior.boundary ∧
    (J.interior.boundary.rotate (startCaller J u w).sourceIndex).idxOf t = slot D.1 (targetSeed u J.interior.key j) := by
  have hl : (startCaller J u w).originalRim.length = D.1 := by rw [start_rim, List.length_rotate, boundary_length]; rfl
  have h1 := P957.targetAt_slot (seeded J u) (startCaller J u w) (by omega) j
  rw [hl, start_pool] at h1
  have h2 := P957.slot_lt hD (targetSeed u J.interior.key j)
  obtain ⟨t, ht⟩ : ∃ t, (startCaller J u w).originalRim[slot D.1 (targetSeed u J.interior.key j)]? = some t :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine ⟨t, h1.trans ht, ?_, ?_⟩
  · have := List.mem_of_getElem? ht
    rw [start_rim] at this
    exact List.mem_rotate.1 this
  · refine idx_of (List.nodup_rotate.2 (boundary_nodup _ (interior_inj J))) ?_
    rw [← start_rim]; exact ht

/-- The detached disk `ev` keeps the entry `j` of the root list. -/
def Kept (ev : PeelEvent (ST1.representative J.sample.1)) (j : ℕ) : Prop :=
  ∃ t, (startCaller J u w).targetAt (seeded J u) j = some t ∧ (detachedCaller (seeded J u) (startCaller J u w) ev).fresh = false ∧
    t ∈ (detachedCaller (seeded J u) (startCaller J u w) ev).eligible

theorem kept_unique (hD : 0 < D.1) {i i' : ℕ} {ev ev'} (h : (callerTrace (seeded J u) (startCaller J u w))[i]? = some ev)
    (h' : (callerTrace (seeded J u) (startCaller J u w))[i']? = some ev') {j : ℕ} (hk : Kept J u w ev j) (hk' : Kept J u w ev' j) : i = i' := by
  obtain ⟨t, h1, -, h2⟩ := hk
  obtain ⟨t', h1', -, h2'⟩ := hk'
  obtain rfl := Option.some.inj (h1.symm.trans h1')
  have h3 := (detached_valid (x := seeded J u) (List.mem_of_getElem? h)).2.1 _ h2
  have h4 := (detached_valid (x := seeded J u) (List.mem_of_getElem? h')).2.1 _ h2'
  rw [P910.detached_disk] at h3 h4
  by_contra hne
  exact (P956.caller_sep (x := seeded J u) _ (start_valid J u w hD)).2 i i' ev ev' hne h h' _ h3 h4

variable {J} {w}

/-- What the rich record says about an entry. -/
theorem board_finite {x : FanInput} {J : JoinedDisk x.1.1 x.1.2} (hJ : joinedDisk x.1.2 = some J) (hD : 0 < x.1.1) (w : Window) (j : ℕ) :
    ((board w x j).1 = 0 ∧ (board w x j).2 = targetSeed x.2 J.interior.key j ∧
      ∀ (i : ℕ) (ev), (callerTrace (seeded J x.2) (startCaller J x.2 w))[i]? = some ev → ¬ Kept J x.2 w ev j) ∨
    ∃ i, (board w x j).1 = i + 1 ∧ ∀ (i' : ℕ) (ev), (callerTrace (seeded J x.2) (startCaller J x.2 w))[i']? = some ev →
      (Kept J x.2 w ev j ↔ i' = i) := by
  set S := {i | ∃ i' ev t, i = i' + 1 ∧ (callerTrace (seeded J x.2) (startCaller J x.2 w))[i']? = some ev ∧
      (startCaller J x.2 w).targetAt (seeded J x.2) j = some t ∧ (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).fresh = false ∧
      t ∈ (detachedCaller (seeded J x.2) (startCaller J x.2 w) ev).eligible} with hS
  have e : board w x j = if sInf S = 0 then (0, targetSeed x.2 J.interior.key j) else (sInf S, 0) := by
    unfold board; rw [hJ]
  have hmem : ∀ (i' : ℕ) (ev), (callerTrace (seeded J x.2) (startCaller J x.2 w))[i']? = some ev → (i' + 1 ∈ S ↔ Kept J x.2 w ev j) := by
    intro i' ev hev
    constructor
    · rintro ⟨i, ev', t, hi, h1, h2⟩
      obtain rfl : i' = i := by omega
      obtain rfl := Option.some.inj (hev.symm.trans h1)
      exact ⟨t, h2⟩
    · rintro ⟨t, h2⟩
      exact ⟨i', ev, t, rfl, hev, h2⟩
  by_cases hn : S.Nonempty
  · have h0 := Nat.sInf_mem hn
    obtain ⟨i, ev, t, hi, h1, h2⟩ := h0
    have h3 : Kept J x.2 w ev j := ⟨t, h2⟩
    refine .inr ⟨i, by rw [e, ite_eq_right (by omega)]; exact hi, fun i' ev' h' => ⟨fun h => kept_unique J x.2 w hD h' h1 h h3, ?_⟩⟩
    rintro rfl
    obtain rfl := Option.some.inj (h'.symm.trans h1)
    exact h3
  · have h0 : sInf S = 0 := by rw [not_nonempty_iff_eq_empty.1 hn]; exact Nat.sInf_empty
    exact .inl ⟨by rw [e, ite_eq_left h0], by rw [e, ite_eq_left h0], fun i ev hi h => hn ⟨i + 1, (hmem i ev hi).2 h⟩⟩

/-- **The value of a kept entry**, from its slot on the rim of the child. -/
theorem kept_value (hD : 0 < D.1) {p : ℕ} {ev} (hev : (callerTrace (seeded J u) (startCaller J u w))[p]? = some ev) {j t : ℕ}
    (h1 : (startCaller J u w).targetAt (seeded J u) j = some t) (h2 : (detachedCaller (seeded J u) (startCaller J u w) ev).fresh = false)
    (h3 : t ∈ (detachedCaller (seeded J u) (startCaller J u w) ev).eligible) (hu : targetSeed u J.interior.key j ∈ Ico (0 : ℝ) 1)
    {u' : ℝ} (hu' : u' ∈ Ico (0 : ℝ) 1) (hs : slot ev.child.filling.1 u' = ev.child.boundary.idxOf t) {s0 : F14.Step} {c0 : SideLengths}
    (h4 : (callerSteps (seeded J u) (startCaller J u w))[p]? = some s0)
    (h5 : beforeLengths (callerSplit (seeded J u) (startCaller J u w)) (asSequence (callerSteps (seeded J u) (startCaller J u w))) p = some c0) :
    (s0.side = .left → |targetSeed u J.interior.key j - ((callerSplit (seeded J u) (startCaller J u w)).left / D.1 - c0.left / D.1 +
      u' * (ev.child.filling.1 / D.1))| ≤ 4 / D.1) ∧
    (s0.side = .right → |targetSeed u J.interior.key j - ((callerSplit (seeded J u) (startCaller J u w)).left / D.1 + c0.right / D.1 -
      ev.child.filling.1 / D.1 + u' * (ev.child.filling.1 / D.1))| ≤ 4 / D.1) := by
  have hval := start_valid J u w hD
  have hstep : s0 = ev.step := by
    unfold callerSteps at h4
    rw [List.getElem?_map, hev] at h4
    exact (Option.some.inj h4).symm
  subst hstep
  have hm := (detached_valid (x := seeded J u) (List.mem_of_getElem? hev)).2.1 _ h3
  rw [P910.detached_disk] at hm
  obtain ⟨t', h6, h7, h8⟩ := start_entry J u w hD j
  obtain rfl := Option.some.inj (h1.symm.trans h6)
  have hp0 : 0 < ev.child.filling.1 := by
    have := List.length_pos_of_mem hm
    rwa [boundary_length] at this
  obtain ⟨a1, a2⟩ := slot_near hD hu
  obtain ⟨b1, b2⟩ := slot_near hp0 hu'
  rw [← h8] at a1 a2
  rw [hs] at b1 b2
  have hD' : (0 : ℝ) < D.1 := by exact_mod_cast hD
  have hp' : (0 : ℝ) < ev.child.filling.1 := by exact_mod_cast hp0
  have hpl : p ≤ (callerSteps (seeded J u) (startCaller J u w)).length := by
    rw [P910.steps_length]; exact (List.getElem?_eq_some_iff.1 hev).1.le
  rw [P488.before_word _ _ hpl] at h5
  cases hst : ev.step with
  | face s runs => simp [detachedCaller, hst, freshCaller] at h2
  | bridge s jj =>
    have hjj : jj = ev.child.filling.1 := by
      have hc := caller_event (List.mem_of_getElem? hev)
      obtain ⟨z, hz⟩ := hc
      have := P910.event_child hz
      rw [hst] at this
      exact this
    obtain ⟨b, hb, hplace⟩ := bridge_place hval hev hst
    obtain rfl := Option.some.inj (h5.symm.trans hb)
    have hq := hplace t (by rw [start_disk]; exact h7) hm
    rw [start_disk] at hq
    generalize ((J.interior.boundary.rotate (startCaller J u w).sourceIndex).idxOf t : ℕ) = N at *
    generalize (ev.child.boundary.idxOf t : ℕ) = M at *
    generalize (callerSplit (seeded J u) (startCaller J u w)).left = L at *
    generalize targetSeed u J.interior.key j = U at *
    generalize ev.child.filling.1 = P at *
    subst hjj
    rw [div_le_iff₀ hD'] at a1
    rw [← add_div, lt_div_iff₀ hD'] at a2
    rw [div_le_iff₀ hp'] at b1
    rw [← add_div, lt_div_iff₀ hp'] at b2
    constructor
    · intro hside
      cases s with
      | right => cases hside
      | left =>
        have hq' : (N : ℝ) + c0.left = L + 1 + M := by exact_mod_cast hq
        have e : U - ((L : ℝ) / D.1 - c0.left / D.1 + u' * (jj / D.1)) = (U * D.1 - (L - c0.left + u' * jj)) / D.1 := by field_simp
        rw [e, abs_div, abs_of_pos hD', div_le_div_iff_of_pos_right hD', abs_le]
        constructor <;> linarith
    · intro hside
      cases s with
      | left => cases hside
      | right =>
        have hq' : (N : ℝ) + jj = L + 2 + c0.right + M := by exact_mod_cast hq
        have e : U - ((L : ℝ) / D.1 + c0.right / D.1 - jj / D.1 + u' * (jj / D.1)) = (U * D.1 - (L + c0.right - jj + u' * jj)) / D.1 := by field_simp
        rw [e, abs_div, abs_of_pos hD', div_le_div_iff_of_pos_right hD', abs_le]
        constructor <;> linarith

end CriticalFK.P1232
#print axioms CriticalFK.P1232.kept_value
#print axioms CriticalFK.P1232.board_finite
