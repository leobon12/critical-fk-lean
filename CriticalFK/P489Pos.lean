import CriticalFK.P489Only
import CriticalFK.P489Track
import CriticalFK.P489Term

/-! P489: positions of occurrences along an ultrafilter. Conditions which hold along an ultrafilter pass to a
subsequence, so equal vertices have equal positions (`Consistent`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

/-- The time of the state `i`. -/
def ut (L : LevelData) (n i : ℕ) : ℝ := (i : ℝ) / F05.peelingTime (L.size n)

theorem size_one (hL : Level T ω L) (n : ℕ) : 1 < (L.size n : ℝ) := by
  have : 2 ≤ L.size n := (hL.2.1 n).1
  exact_mod_cast this

theorem size_lim (hL : Level T ω L) : Tendsto (fun n => (L.size n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL.1

theorem mesh (hL : Level T ω L) : Tendsto (fun n => 1 / F05.peelingTime (L.size n)) atTop (𝓝 0) := by
  simpa [Pi.inv_def, Function.comp_def] using (P33.tendsto_peelingTime.comp (size_lim hL)).inv_tendsto_atTop

theorem legal (hL : Level T ω L) (n : ℕ) : Legal (L.split n) (asSequence (L.word n)) := by
  obtain ⟨c, E, h⟩ := exists_track (hL.2.1 n).2.2.1
  refine ⟨fun i j hij hi => ?_, fun i c' a hc ha => ?_⟩
  · unfold asSequence at hi ⊢
    rw [List.getElem?_eq_none_iff] at hi ⊢; omega
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    rw [h.lens hi.le] at hc
    obtain rfl := Option.some.inj hc
    obtain ⟨-, -, -, -, h4, -⟩ := h.step i hi
    rw [h4]; rfl

/-- The path data along an ultrafilter. -/
abbrev Fr (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (𝒱 : Ultrafilter ℕ) (H : ℝ≥0) (l : ℕ → ℝ≥0 ≃o ℝ≥0) : Prop :=
  FR 𝒱 (fun n => (L.size n : ℝ)) L.split (fun n => wordReadout (L.word n)) (T.branch ω) H l

variable {𝒱 : Ultrafilter ℕ}

theorem exists_frame (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) {H : ℝ≥0} (hH : (H : ℝ≥0∞) < (T.path ω).1) :
    ∃ l, Fr T ω L 𝒱 H l := by
  let Φ : ℕ → ℕ → (ℝ≥0 ≃o ℝ≥0) → Prop := fun k n l => (∀ t ≤ H, |(l t : ℝ) - t| < 1 / ((k : ℝ) + 1)) ∧
      ∀ t ≤ H, dist (vectorEval (sequencePath (L.size n) (L.split n) (asSequence (L.word n))) (l t)) ((T.path ω).2.val t) < 1 / ((k : ℝ) + 1)
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => ∃ l, Φ k n l) n
  refine ⟨fun n => if h : ∃ l, Φ (K n) n l then h.choose else OrderIso.refl _, hL.2.2.2.1.2.2.1.1, size_one hL,
    (size_lim hL).mono_left h𝒱, hH, fun ε hε => h𝒱 ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hL.2.2.1.1 H hH (1 / ((k : ℝ) + 1)) (by positivity), eventually_ge_atTop k] with n h1 h2
  have h3 : ∃ l, Φ (K n) n l := Nat.findGreatest_spec (P := fun k => ∃ l, Φ k n l) h2 h1
  have h4 : k ≤ K n := Nat.le_findGreatest h2 h1
  have h5 : 1 / ((K n : ℝ) + 1) < ε := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h4)) hk
  simp only [h3, dite_true]
  exact ⟨fun t ht => (h3.choose_spec.1 t ht).trans h5, fun t ht => (h3.choose_spec.2 t ht).trans h5⟩

/-- The occurrences `o n` of the states `i n` have the position `h` on the side `a` of the copy `p` of the time `t`. -/
structure PosAt (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (𝒱 : Ultrafilter ℕ) (i : ℕ → ℕ) (o : ℕ → Occurrence)
    (t : ℝ≥0) (p : Bool) (a : F14.Side) (h : ℝ) : Prop where
  life : (t : ℝ≥0∞) < (T.path ω).1
  post : p = false → 0 < t
  nonneg : 0 ≤ h
  le : h ≤ stateHeight (T.path ω) (cs a) t p
  valid : ∀ᶠ n in 𝒱, ValidOccurrence (L.split n) (wordReadout (L.word n)) (i n) (o n) ∧ (o n).side = a
  time : Tendsto (fun n => ut L n (i n)) 𝒱 (𝓝 (t : ℝ))
  height : Tendsto (fun n => ((o n).height : ℝ) / L.size n) 𝒱 (𝓝 h)
  side : Tendsto (fun n => sd (L.size n) (L.split n) (asSequence (L.word n)) a (i n)) 𝒱 (𝓝 (stateHeight (T.path ω) (cs a) t p))

theorem posAt_of_loc {H : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0} (F : Fr T ω L 𝒱 H l) {i : ℕ → ℕ} {o : ℕ → Occurrence}
    {t : ℝ≥0} {p : Bool} {a : F14.Side} {h : ℝ}
    (A : Loc 𝒱 (fun n => (L.size n : ℝ)) L.split (fun n => wordReadout (L.word n)) H l i o t p a h) : PosAt T ω L 𝒱 i o t p a h where
  life := lt_trans (by exact_mod_cast A.1.1) F.life
  post := A.1.pos
  nonneg := (A.range F).1
  le := (A.range F).2
  valid := A.2.1
  time := (F.time_limit A.1.1).1 A.1.2.1
  height := A.2.2
  side := F.at_limit A.1 a

/-- The conditions of a position with an error. -/
def Good (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (i : ℕ → ℕ) (o : ℕ → Occurrence)
    (t : ℝ≥0) (p : Bool) (a : F14.Side) (h ε : ℝ) (n : ℕ) : Prop :=
  (ValidOccurrence (L.split n) (wordReadout (L.word n)) (i n) (o n) ∧ (o n).side = a) ∧ dist (ut L n (i n)) t < ε ∧
    dist (((o n).height : ℝ) / L.size n) h < ε ∧
    dist (sd (L.size n) (L.split n) (asSequence (L.word n)) a (i n)) (stateHeight (T.path ω) (cs a) t p) < ε

theorem PosAt.good {i o t p a h} (A : PosAt T ω L 𝒱 i o t p a h) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in 𝒱, Good T ω L i o t p a h ε n :=
  A.valid.and ((Metric.tendsto_nhds.1 A.time ε hε).and ((Metric.tendsto_nhds.1 A.height ε hε).and (Metric.tendsto_nhds.1 A.side ε hε)))

theorem lim_of_lt {u : ℕ → ℝ} {x : ℝ} (h : ∀ n : ℕ, dist (u n) x < 1 / ((n : ℝ) + 1)) : Tendsto u atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h n).le) tendsto_one_div_add_atTop_nhds_zero_nat)

theorem PosAt.proposed {i o t p a h} (A : PosAt T ω L 𝒱 i o t p a h) {r : ℕ → ℕ}
    (hr : ∀ n : ℕ, Good T ω L i o t p a h (1 / ((n : ℝ) + 1)) (r n)) :
    Proposed T ω (L.sub r) (i ∘ r) (o ∘ r) (Bstate (T.branch ω) (cs a) t p h) := by
  refine ⟨t, p, a, h, A.life, A.post, A.nonneg, A.le, .of_forall fun n => (hr n).1, lim_of_lt fun n => (hr n).2.1,
    lim_of_lt fun n => (hr n).2.2.1,
    ⟨fun n => (beforeLengths (L.split (r n)) (asSequence (L.word (r n))) (i (r n))).getD ⟨0, 0⟩, .of_forall fun n => ?_, ?_⟩, rfl⟩
  · obtain ⟨⟨⟨c, hc, -⟩, -⟩, -⟩ := hr n
    change beforeLengths (L.split (r n)) (asSequence (L.word (r n))) (i (r n)) = _ at hc
    change beforeLengths (L.split (r n)) (asSequence (L.word (r n))) (i (r n)) =
      some ((beforeLengths (L.split (r n)) (asSequence (L.word (r n))) (i (r n))).getD ⟨0, 0⟩)
    rw [hc]; rfl
  · refine lim_of_lt fun n => ?_
    obtain ⟨⟨⟨c, hc, -⟩, -⟩, -, -, h4⟩ := hr n
    change beforeLengths (L.split (r n)) (asSequence (L.word (r n))) (i (r n)) = _ at hc
    rw [sd, ← ht_eq hc] at h4
    change dist ((((beforeLengths (L.split (r n)) (asSequence (L.word (r n))) (i (r n))).getD ⟨0, 0⟩).get a : ℝ) / (L.size (r n) : ℝ))
      (stateHeight (T.path ω) (cs a) t p) < _
    rw [hc]; rw [Int.cast_natCast] at h4; exact h4

/-- **Equal vertices have equal positions.** -/
theorem consist (hC : Consistent T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) {i o t p a h j q s p' a' h'}
    (A : PosAt T ω L 𝒱 i o t p a h) (B : PosAt T ω L 𝒱 j q s p' a' h')
    (hv : ∀ᶠ n in 𝒱, ∃ d d', OccAt (L.x n) (L.split n) (L.word n) (i n) (o n) d ∧
      OccAt (L.x n) (L.split n) (L.word n) (j n) (q n) d' ∧ dartVertex _ d = dartVertex _ d') :
    Bstate (T.branch ω) (cs a) t p h = Bstate (T.branch ω) (cs a') s p' h' := by
  obtain ⟨r, hr, hrr⟩ := extraction_forall_of_frequently (P := fun k n => Good T ω L i o t p a h (1 / ((k : ℝ) + 1)) n ∧
      Good T ω L j q s p' a' h' (1 / ((k : ℝ) + 1)) n ∧ ∃ d d', OccAt (L.x n) (L.split n) (L.word n) (i n) (o n) d ∧
      OccAt (L.x n) (L.split n) (L.word n) (j n) (q n) d' ∧ dartVertex _ d = dartVertex _ d')
    fun k => ((A.good (by positivity)).and ((B.good (by positivity)).and hv)).frequently.filter_mono h𝒱
  choose d d' hd using fun n => (hrr n).2.2
  exact (hC r hr).1 _ _ _ _ d d' _ _ (A.proposed fun n => (hrr n).1) (B.proposed fun n => (hrr n).2.1) (.of_forall hd)

end CriticalFK.P489
