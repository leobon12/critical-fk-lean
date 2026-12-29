import CriticalFK.P1207Defs
import CriticalFK.P209Enc
import CriticalFK.P209Loops

/-! Windows which select at most one wall per sample. For a point `q` in the
side and a scale `ε`, two walls with the same number of `ε`-large walls outside
the side are equal. The number is read from the record of a side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1207
open S10 P209

/-- Walls of diameter at least `ε`. -/
def Large (ε : ℝ) : Set S10.Wall := {V | ε ≤ V.loop.diameter}

theorem measurableSet_large (ε : ℝ) : MeasurableSet (Large ε) :=
  measurableSet_le measurable_const (P39.diameter_measurable.comp measurable_loop)

/-- The number of large walls which are not inside the side. -/
def outCount (S : WallSystem) (ε : ℝ) (W : S10.Wall) (s : Side) : ℝ≥0∞ :=
  P203.wallCounting S (Large ε ∩ {V | ¬ V.loop.trace ⊆ W.side s})

theorem measurableSet_out {W : S10.Wall} (hW : W.Valid) (s : Side) (ε : ℝ) :
    MeasurableSet (Large ε ∩ {V : S10.Wall | ¬ V.loop.trace ⊆ W.side s}) :=
  (measurableSet_large ε).inter
    (P203.measurableSet_wallTrace_subset_open (side_open hW s)).compl

theorem outCount_nat {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {ε : ℝ} (hε : 0 < ε)
    {W : S10.Wall} (hW : W.Valid) (s : Side) : ∃ k : ℕ, outCount S ε W s = k := by
  have hm := measurableSet_out hW s ε
  let T := (hS.2.2.1 ε hε).toFinset
  let f : ℕ → ℕ := fun n => if (S n).isSome ∧
    selectedWall S n ∈ Large ε ∩ {V : S10.Wall | ¬ V.loop.trace ⊆ W.side s} then 1 else 0
  refine ⟨∑ n ∈ T, f n, ?_⟩
  unfold outCount P203.wallCounting
  rw [Measure.sum_apply _ hm, tsum_eq_sum (s := T)]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : (S n).isSome
    · simp only [h, ite_true, true_and, f, Measure.dirac_apply' _ hm, indicator_apply, Pi.one_apply]
      split_ifs <;> simp
    · simp [h, f]
  · intro n hn
    by_cases h : (S n).isSome
    · simp only [h, ite_true, Measure.dirac_apply' _ hm]
      refine indicator_of_notMem (fun h1 => hn ?_) _
      obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 h
      have h2 : selectedWall S n = V := by simp [selectedWall, hV]
      exact (Set.Finite.mem_toFinset _).2 ⟨V, hV, h2 ▸ h1.1⟩
    · simp [h]

theorem one_le_counting {S : WallSystem} {V : S10.Wall} (hV : Occurs S V) {A : Set S10.Wall}
    (hA : MeasurableSet A) (hVA : V ∈ A) : 1 ≤ P203.wallCounting S A := by
  obtain ⟨n, hn⟩ := hV
  have h2 : selectedWall S n = V := by simp [selectedWall, hn]
  unfold P203.wallCounting
  rw [Measure.sum_apply _ hA]
  refine le_trans ?_ (ENNReal.le_tsum n)
  simp [hn, h2, Measure.dirac_apply' _ hA, hVA]

/-- A side which meets `W.side s` and whose wall does not see `W` lies in it. -/
theorem side_sub {W V : S10.Wall} (hW : W.Valid) (hV : V.Valid) {s : Side} {q : Sph}
    (hq : q ∈ W.side s) (hq' : q ∈ V.side s) (h : V.loop.trace ⊆ W.side s)
    (hn : ¬ W.loop.trace ⊆ V.side s) (hd : Disjoint W.loop.trace V.loop.trace) :
    V.side s ⊆ W.side s := by
  have hWo : W.loop.trace ⊆ V.side s.opp :=
    ((sides hV s).side_of (P202.trace_connected hW).isPreconnected hd).resolve_left hn
  have hVs : Disjoint (V.side s) W.loop.trace := (sides hV s).disj.mono_right hWo
  refine ((sides hW s).side_of (sides hV s).connA.isPreconnected hVs).resolve_right fun h1 => ?_
  exact (sides hW s).disj.le_bot ⟨hq, h1 hq'⟩

/-- Two sides which contain `q` and avoid `a` are nested. -/
theorem nested {W V : S10.Wall} (hW : W.Valid) (hV : V.Valid) {s : Side} {q a : Sph}
    (hq : q ∈ W.side s) (hq' : q ∈ V.side s) (ha : a ∉ W.side s) (ha' : a ∉ V.side s)
    (hd : Disjoint W.loop.trace V.loop.trace) :
    (V.loop.trace ⊆ W.side s ∧ ¬ W.loop.trace ⊆ V.side s) ∨
      (W.loop.trace ⊆ V.side s ∧ ¬ V.loop.trace ⊆ W.side s) := by
  have h1 := (sides hW s).side_of (P202.trace_connected hV).isPreconnected hd.symm
  have h2 := (sides hV s).side_of (P202.trace_connected hW).isPreconnected hd
  by_cases hWV : W.loop.trace ⊆ V.side s
  · refine Or.inr ⟨hWV, fun hVW => ?_⟩
    have h3 : Disjoint (W.side s.opp) V.loop.trace :=
      ((sides hW s).disj.symm).mono_right hVW
    have h4 : W.side s.opp ⊆ V.side s := by
      refine ((sides hV s).side_of (sides hW s).connB.isPreconnected h3).resolve_right fun h5 => ?_
      obtain ⟨x, hx⟩ := (P202.trace_connected hW).nonempty
      have h6 : x ∈ closure (V.side s.opp) := closure_mono h5 ((sides hW s).clB hx)
      exact ((sides hV s).disj.symm.closure_left (side_open hV s)).le_bot ⟨h6, hWV hx⟩
    by_cases hat : a ∈ W.loop.trace
    · exact ha' (hWV hat)
    · exact ha' (h4 (((sides hW s).union ▸ hat : a ∈ W.side s ∪ W.side s.opp).resolve_left ha))
  · refine Or.inl ⟨h1.resolve_right fun h3 => ?_, hWV⟩
    have h4 := h2.resolve_left hWV
    have h5 : V.side s ⊆ W.side s := by
      refine ((sides hW s).side_of (sides hV s).connA.isPreconnected
        ((sides hV s).disj.mono_right h4)).resolve_right fun h6 => ?_
      exact (sides hW s).disj.le_bot ⟨hq, h6 hq'⟩
    obtain ⟨x, hx⟩ := (P202.trace_connected hV).nonempty
    have h6 : x ∈ closure (W.side s) := closure_mono h5 ((sides hV s).clA hx)
    exact ((sides hW s).disj.closure_left (side_open hW s.opp)).le_bot ⟨h6, h3 hx⟩

theorem outCount_lt {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {ε : ℝ} (hε : 0 < ε)
    {W V : S10.Wall} (hW : W.Valid) (hV : V.Valid) (hVS : Occurs S V) (hVε : V ∈ Large ε)
    {s : Side} {q : Sph} (hq : q ∈ W.side s) (hq' : q ∈ V.side s)
    (h : V.loop.trace ⊆ W.side s) (hn : ¬ W.loop.trace ⊆ V.side s)
    (hd : Disjoint W.loop.trace V.loop.trace) : outCount S ε W s < outCount S ε V s := by
  have hsub := side_sub hW hV hq hq' h hn hd
  have hA : Large ε ∩ {X : S10.Wall | ¬ X.loop.trace ⊆ W.side s} ⊆
      Large ε ∩ {X : S10.Wall | ¬ X.loop.trace ⊆ V.side s} :=
    fun X hX => ⟨hX.1, fun hc => hX.2 (hc.trans hsub)⟩
  have hVV : ¬ V.loop.trace ⊆ V.side s := fun hc => by
    obtain ⟨x, hx⟩ := (P202.trace_connected hV).nonempty
    exact (sides hV s).disjA.le_bot ⟨hc hx, hx⟩
  have hmW := measurableSet_out hW s ε
  have hmV := measurableSet_out hV s ε
  obtain ⟨k, hk⟩ := outCount_nat hS hε hW s
  have h1 := one_le_counting hVS (hmV.diff hmW) ⟨⟨hVε, hVV⟩, fun hc => hc.2 h⟩
  have h2 : outCount S ε V s = P203.wallCounting S
      ((Large ε ∩ {X : S10.Wall | ¬ X.loop.trace ⊆ V.side s}) \
        (Large ε ∩ {X : S10.Wall | ¬ X.loop.trace ⊆ W.side s})) + outCount S ε W s := by
    have h3 := measure_sdiff_add_inter (μ := P203.wallCounting S)
      (Large ε ∩ {X : S10.Wall | ¬ X.loop.trace ⊆ V.side s}) hmW
    rw [inter_eq_self_of_subset_right hA] at h3
    exact h3.symm
  rw [h2, hk]
  calc (k : ℝ≥0∞) < k + 1 := by exact_mod_cast Nat.lt_succ_self k
    _ ≤ _ := by rw [add_comm]; gcongr

/-- At most one wall per sample in a window. -/
theorem window_unique {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {ε : ℝ} (hε : 0 < ε)
    {n m : ℕ} {W V : S10.Wall} (hWS : S n = some W) (hVS : S m = some V)
    (hWε : W ∈ Large ε) (hVε : V ∈ Large ε) {s : Side} {q a : Sph}
    (hq : q ∈ W.side s) (hq' : q ∈ V.side s) (ha : a ∉ W.side s) (ha' : a ∉ V.side s)
    (hc : outCount S ε W s = outCount S ε V s) : n = m := by
  have hW := (hS.1 W ⟨n, hWS⟩).1
  have hV := (hS.1 V ⟨m, hVS⟩).1
  by_contra hne
  have hl : W.loop ≠ V.loop := fun h => hne (hS.2.1 n m W V hWS hVS h)
  have hd := hS.2.2.2 W V ⟨n, hWS⟩ ⟨m, hVS⟩ hl
  rcases nested hW hV hq hq' ha ha' hd with h | h
  · exact (outCount_lt hS hε hW hV ⟨m, hVS⟩ hVε hq hq' h.1 h.2 hd).ne hc
  · exact (outCount_lt hS hε hV hW ⟨n, hWS⟩ hWε hq' hq h.1 h.2 hd.symm).ne hc.symm

end CriticalFK.P1207
