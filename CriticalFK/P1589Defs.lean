import CriticalFK.P1193Defs
import CriticalFK.P1589Rel

/-! P1589: the corrected statement, under own names. The texts are those of
`P564.entryCaller`, `P564.entryTree`, `P1193.Splits`, `P1193.FiniteBranch`; changed are the number of the slot for the
labels outside (B) and the premise `i < q.2.length` (A). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1589
open I01 P564 P1193

/-- `P564.entryCaller`; the additional slot has a number which no dart of the map has. -/
def entryCaller {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (u : Seeds) (m : EntryMode) :
    FanCaller (ST1.representative J.sample.1) :=
  if m.1 then freshCaller (J.sample,u) J.interior m.2.1.1 else
    { disk := J.interior
      poolKey := [2]
      originalRim := J.interior.boundary ++ [8 * (ST4.size J.index : ℕ)]
      eligible := J.interior.boundary.filter fun a =>
        ∃ j r, m.2.2.1 j = .inr r ∧ ⌊r * p⌋₊ = J.interior.boundary.idxOf a
      sourceIndex := 0
      fresh := false
      positive := false }

def entryTree (P : ℝ) (D : S08.Filling) (u : Seeds) (m : EntryMode) : S12.PrimaryInput :=
  match joinedDisk D.2 with
  | none => S12.emptyPrimary
  | some J => callerTree (J.sample,entryTape J u m) (entryCaller J (entryTape J u m) m) P
      (pairAreaUnit P)

/-- `P1193.Splits` for ranks `i` which exist. -/
def Splits (n : ℕ) (m : EntryMode) (x : S08.Filling × Seeds) (q : Word) (y : ℕ → S08.Filling × Seeds) : Prop :=
  (∑ i ∈ Finset.range q.2.length, S03.diskVolume (y i).1.2 ≤ S03.diskVolume x.1.2) ∧
  ∀ P : ℝ, entryTree P x.1 x.2 m [] = .inr (rootNode P n m q (S03.diskVolume x.1.2)) ∧
    ∀ i, i < q.2.length → survivor q < P909.sizeAt q (P909.pick q i) → ∀ a : List ℕ,
      entryTree P x.1 x.2 m (i :: a) = rebirth (i :: a)
        (entryTree P (y (P909.pick q i)).1 (y (P909.pick q i)).2 (childMode n m q (P909.pick q i)) a)

/-- `P1193.FiniteBranch` with the corrected `Splits`. -/
def FiniteBranch : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ m : EntryMode, m.1 = false → 0 < aim n m →
    ∃ Q : Measure ((S08.Filling × Seeds) × Word × (ℕ → S08.Filling × Seeds)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = freshDisk (some n) ∧
      Q.map Prod.snd = (rootLaw n m).bind (fun q =>
        (Measure.infinitePi fun i => freshDisk (some (P909.sizeAt q i))).map (Prod.mk q)) ∧
      ∀ᵐ v ∂Q, Splits n m v.1 v.2.1 v.2.2

theorem aim_lt {n : ℕ} {m : EntryMode} (h : 0 < aim n m) : aim n m < n := by
  unfold aim at h ⊢
  split_ifs at h ⊢ with h1
  · exact (Nat.find_spec h1).2
  · exact absurd h (by simp)

theorem pick_lt {q : Word} {i : ℕ} (h : i < q.2.length) : P909.pick q i < q.2.length := by
  unfold P909.pick
  have hl : i < ((List.range q.2.length).mergeSort fun a b => decide (P909.sizeAt q a ≥ P909.sizeAt q b)).length := by simpa using h
  rw [List.getElem?_eq_getElem hl, Option.getD_some]
  exact List.mem_range.1 ((List.mergeSort_perm _ _).mem_iff.1 (List.getElem_mem hl))

theorem flagNumber_lt {n : ℕ+} (t : ST1.Flag n) : flagNumber t < 4 * n := by
  have := t.1.1.isLt
  unfold flagNumber
  split_ifs <;> omega

theorem sideNumber_lt {n : ℕ+} {M : ST1.Decorated n} (a : S03.TutteSide M) : sideNumber a < 8 * n := by
  cases a with
  | inl t => have := flagNumber_lt t; simp only [sideNumber]; omega
  | inr q =>
    have h : ∃ i, i ∈ {i | ∃ t : ST1.Flag n, flagNumber t = i ∧ S03.triangleOf M t = q} := by
      obtain ⟨t, ht⟩ := Quotient.exists_rep q
      exact ⟨_, t, rfl, ht⟩
    obtain ⟨t, ht, -⟩ := Nat.sInf_mem h
    have := flagNumber_lt t
    simp only [sideNumber]; omega

/-- The additional slot is off every disk. -/
theorem outside_off {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : Off D (8 * n) :=
  fun a => (sideNumber_lt (D.dart a)).ne

end CriticalFK.P1589
