import CriticalFK.S19DefsBadTimes
import CriticalFK.S20DefsCertificates

/-! P580: a separator which the tip meets only inside two short time blocks around a tested time is a
good-time witness (p. 196). Deterministic; no map enters. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P580

theorem odd_iff : ∀ (a : Bool) (l : List Bool),
    Odd (S20.sideSwitches (a :: l)) ↔ (a :: l).getLast? ≠ some a
  | a, [] => by simp [S20.sideSwitches]
  | a, b :: l => by
    have ih := odd_iff b l
    rw [S20.sideSwitches, List.getLast?_cons_cons]
    by_cases h : a = b
    · subst h; simpa using ih
    · rw [ite_eq_right h, add_comm, Nat.odd_add_one, ih]
      cases hx : (b :: l).getLast? with
      | none => simp at hx
      | some x => cases a <;> cases b <;> cases x <;> simp_all

theorem destutter_ends : ∀ (a : Bool) (l : List Bool),
    ((a :: l).destutter (· ≠ ·)).head? = some a ∧
      ((a :: l).destutter (· ≠ ·)).getLast? = (a :: l).getLast?
  | a, [] => by simp
  | a, b :: l => by
    by_cases h : a = b
    · subst h
      have := destutter_ends a l
      rw [List.destutter_cons_cons, ite_eq_right (by simp)]
      rw [List.destutter_cons'] at this
      rw [List.getLast?_cons_cons]
      exact this
    · have ih := destutter_ends b l
      rw [List.destutter_cons_cons, ite_eq_left h]
      rw [List.destutter_cons'] at ih
      refine ⟨rfl, ?_⟩
      rw [List.getLast?_cons_cons]
      cases hx : List.destutter' (· ≠ ·) b l with
      | nil => rw [hx] at ih; simp at ih
      | cons x xs => rw [hx] at ih; rw [List.getLast?_cons_cons]; exact ih.2

/-- An odd number of changes of side: the two ends lie on different sides. -/
theorem ends_ne {l : List Bool} (h : Odd (S20.sideSwitches (l.destutter (· ≠ ·)))) :
    l.head? ≠ l.getLast? := by
  cases l with
  | nil => simp [S20.sideSwitches] at h
  | cons a l =>
    obtain ⟨h1, h2⟩ := destutter_ends a l
    cases hx : (a :: l).destutter (· ≠ ·) with
    | nil => rw [hx] at h1; simp at h1
    | cons x xs =>
      rw [hx] at h h1 h2
      obtain rfl : x = a := by simpa using h1
      rw [odd_iff, h2] at h
      exact fun e => h e.symm

/-- The component of a time in the open set of a curve which starts and ends outside. -/
theorem exists_component {X : Type} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    {U : Set X} (hU : IsOpen U) {t L : ℝ} (h0t : 0 ≤ t) (htL : t ≤ L) (ht : f t ∈ U)
    (h0 : f 0 ∉ U) (hL : f L ∉ U) :
    ∃ l r : ℝ, 0 ≤ l ∧ l < t ∧ t < r ∧ r ≤ L ∧
      connectedComponentIn {u | u ∈ Icc 0 L ∧ f u ∈ U} t = Ioo l r ∧
      f l ∈ frontier U ∧ f r ∈ frontier U := by
  have hcl : IsClosed (f ⁻¹' Uᶜ) := hU.isClosed_compl.preimage hf
  obtain ⟨l, ⟨⟨hl0, hlt⟩, hlU⟩, hlmax⟩ := (isCompact_Icc.inter_right hcl (s := Icc 0 t)).exists_isGreatest
    ⟨0, ⟨le_rfl, h0t⟩, h0⟩
  obtain ⟨r, ⟨⟨htr, hrL⟩, hrU⟩, hrmin⟩ := (isCompact_Icc.inter_right hcl (s := Icc t L)).exists_isLeast
    ⟨L, ⟨htL, le_rfl⟩, hL⟩
  have hlt' : l < t := lt_of_le_of_ne hlt fun e => hlU (e ▸ ht)
  have htr' : t < r := lt_of_le_of_ne htr fun e => hrU (e ▸ ht)
  have hin : ∀ u ∈ Ioo l r, f u ∈ U := by
    intro u hu
    by_contra hn
    rcases le_total u t with h | h
    · exact absurd (hlmax ⟨⟨hl0.trans hu.1.le, h⟩, hn⟩) (not_le.2 hu.1)
    · exact absurd (hrmin ⟨⟨h, hu.2.le.trans hrL⟩, hn⟩) (not_le.2 hu.2)
  have hsub : Ioo l r ⊆ {u | u ∈ Icc 0 L ∧ f u ∈ U} := fun u hu =>
    ⟨⟨hl0.trans hu.1.le, hu.2.le.trans hrL⟩, hin u hu⟩
  refine ⟨l, r, hl0, hlt', htr', hrL, ?_, ?_, ?_⟩
  · refine Subset.antisymm (fun u hu => ?_)
      (isPreconnected_Ioo.subset_connectedComponentIn ⟨hlt', htr'⟩ hsub)
    have hoc : OrdConnected (connectedComponentIn {u | u ∈ Icc 0 L ∧ f u ∈ U} t) :=
      isPreconnected_connectedComponentIn.ordConnected
    have hmem : t ∈ connectedComponentIn {u | u ∈ Icc 0 L ∧ f u ∈ U} t :=
      mem_connectedComponentIn ⟨⟨h0t, htL⟩, ht⟩
    have hs := connectedComponentIn_subset {u | u ∈ Icc 0 L ∧ f u ∈ U} t
    constructor
    · by_contra hn
      exact hlU (hs (hoc.out hu hmem ⟨not_lt.1 hn, hlt'.le⟩)).2
    · by_contra hn
      exact hrU (hs (hoc.out hmem hu ⟨htr'.le, not_lt.1 hn⟩)).2
  · rw [hU.frontier_eq]
    refine ⟨?_, hlU⟩
    have h1 : l ∈ closure (Ioo l r) := by
      rw [closure_Ioo (hlt'.trans htr').ne]; exact ⟨le_rfl, (hlt'.trans htr').le⟩
    exact (closure_mono (image_subset_iff.2 hin)) (image_closure_subset_closure_image hf ⟨l, h1, rfl⟩)
  · rw [hU.frontier_eq]
    refine ⟨?_, hrU⟩
    have h1 : r ∈ closure (Ioo l r) := by
      rw [closure_Ioo (hlt'.trans htr').ne]; exact ⟨(hlt'.trans htr').le, le_rfl⟩
    exact (closure_mono (image_subset_iff.2 hin)) (image_closure_subset_closure_image hf ⟨r, h1, rfl⟩)

/-- No visit outside the two blocks `[t-o,t-i]`, `[t+i,t+o']`: the excursion is a good one. -/
theorem excursion {X V : Type} [TopologicalSpace X] (g : S19.SegmentGeometry X V)
    (w : S19.SeparatorData X V) (hw : S19.ValidSeparator g w) (hphys : ∀ v, g.trajectory v ∈ g.physical)
    (t L i o o' : ℕ) (hlife : g.lifetime = L) (hot : o < t) (htL : t + o' < L)
    (ht : g.trajectory t ∈ w.side) (h0 : g.trajectory 0 ∉ w.side) (hL : g.trajectory L ∉ w.side)
    (hv : ∀ u < L, ¬ ((t - o ≤ u ∧ u < t - i) ∨ (t + i ≤ u ∧ u < t + o')) →
      ∀ v ∈ Icc (u:ℝ) (u+1), g.trajectory v ∉ range w.boundary) :
    g.trajectory 0 ∉ closure w.side ∧ g.trajectory g.lifetime ∉ closure w.side ∧
    ∃ l r : ℝ, 0 ≤ l ∧ l < t ∧ (t:ℝ) < r ∧ r ≤ g.lifetime ∧
      connectedComponentIn {u | u ∈ Icc 0 g.lifetime ∧ g.trajectory u ∈ w.side} t = Ioo l r ∧
      (i:ℝ) < t - l ∧ (i:ℝ) < r - t ∧ t - l ≤ o ∧ r - t ≤ o' ∧
      g.trajectory l ∈ w.realTrace ∧ g.trajectory r ∈ w.realTrace := by
  obtain ⟨-, -, -, -, -, -, -, hrange, hcap, -, hopen, -, hfr⟩ := hw
  have hreal : ∀ v, g.trajectory v ∈ range w.boundary → g.trajectory v ∈ w.realTrace := by
    intro v h
    by_contra hn
    rw [hrange] at h
    have : g.trajectory v ∈ (w.capTrace \ w.realTrace) ∩ g.physical :=
      ⟨⟨h.resolve_left hn, hn⟩, hphys v⟩
    rw [hcap] at this; exact this
  have hclos : ∀ v, g.trajectory v ∉ w.side → g.trajectory v ∉ range w.boundary →
      g.trajectory v ∉ closure w.side := by
    intro v h1 h2 h3
    rw [closure_eq_self_union_frontier, hfr] at h3
    exact h3.elim h1 h2
  have hb0 : g.trajectory 0 ∉ range w.boundary :=
    hv 0 (by omega) (by omega) 0 (by constructor <;> norm_num)
  have hbL : g.trajectory L ∉ range w.boundary := by
    refine hv (L-1) (by omega) (by omega) L ?_
    have : ((L - 1 : ℕ) : ℝ) = L - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [this]; constructor <;> linarith
  rw [hlife]
  refine ⟨hclos 0 h0 hb0, hclos L hL hbL, ?_⟩
  obtain ⟨l, r, h1, h2, h3, h4, h5, h6, h7⟩ := exists_component (f := g.trajectory)
    g.trajectory.continuous hopen (Nat.cast_nonneg t)
    (by exact_mod_cast (by omega : t ≤ L)) ht h0 hL
  rw [hfr] at h6 h7
  have hl : (t - o ≤ ⌊l⌋₊ ∧ ⌊l⌋₊ < t - i) := by
    have hu : ⌊l⌋₊ < t := (Nat.floor_lt h1).2 h2
    have := not_imp_comm.1 (hv ⌊l⌋₊ (by omega)) (fun h => h l
      ⟨Nat.floor_le h1, (Nat.lt_floor_add_one l).le⟩ h6)
    omega
  have hr0 : 0 < r := (Nat.cast_nonneg t).trans_lt h3
  have hr1 : t < ⌈r⌉₊ := by exact_mod_cast h3.trans_le (Nat.le_ceil r)
  have hr2 : ⌈r⌉₊ ≤ L := Nat.ceil_le.2 h4
  have hr3 : ((⌈r⌉₊ - 1 : ℕ) : ℝ) < r := by
    have := Nat.ceil_lt_add_one hr0.le
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hr : t + i ≤ ⌈r⌉₊ - 1 ∧ ⌈r⌉₊ - 1 < t + o' := by
    have := not_imp_comm.1 (hv (⌈r⌉₊ - 1) (by omega)) (fun h => h r ⟨hr3.le, by
      have := Nat.le_ceil r
      rw [Nat.cast_sub (by omega)]; push_cast; linarith⟩ h7)
    omega
  refine ⟨l, r, h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, hreal l h6, hreal r h7⟩
  · have h8 := Nat.lt_floor_add_one l
    have h9 : ((⌊l⌋₊ + 1 + i : ℕ) : ℝ) ≤ t := by exact_mod_cast (by omega : ⌊l⌋₊ + 1 + i ≤ t)
    push_cast at h9; linarith
  · have h9 : ((t + i : ℕ) : ℝ) ≤ (⌈r⌉₊ - 1 : ℕ) := by exact_mod_cast hr.1
    push_cast at h9
    linarith
  · have h8 := Nat.floor_le h1
    have h9 : ((t : ℕ) : ℝ) ≤ (⌊l⌋₊ + o : ℕ) := by exact_mod_cast (by omega : t ≤ ⌊l⌋₊ + o)
    push_cast at h9; linarith
  · have h8 := Nat.le_ceil r
    have h9 : ((⌈r⌉₊ : ℕ) : ℝ) ≤ (t + o' : ℕ) := by exact_mod_cast (by omega : ⌈r⌉₊ ≤ t + o')
    push_cast at h9; linarith

end CriticalFK.P580
