import CriticalFK.P1981Fin
import CriticalFK.P1647Anchor

/-! P1981. A regular sequence of charts: births and cuts keep their order, and the readings at a caller form a class in the sense of
`P1647.Cls`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1981
open I01 S08 P799 P965 P872 P865 P1514 P1893
open P873 (IsCentral child nameDarts)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P1647 (Cls Arcs3)

variable {ch : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n n' : S12.Address}

/-- The hypotheses of `P1893.TransportsSettle`. -/
structure Env (ch : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) : Prop where
  sep : ch.Separable
  firm : Firm ch Q M X
  loose : LooseSharp ch Q M X

/-- The readings at the caller `n`. -/
abbrev KK (ch : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (n : S12.Address) (y : ℕ → ℤ) : Prop := Seen ch Q M X n y

/-- The step number of a time. -/
abbrev stp (ch : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (n : S12.Address) (t : MosaicTime) (j : ℕ) : ℕ :=
  requestStep (X j) (Q j) (requests ch) (M j) n t

theorem Env.draft (E : Env ch Q M X) (j : ℕ) : Draft ch (Q j) (M j) (X j) := (E.firm.draft j).2

theorem cls (E : Env ch Q M X) (hn : n ∈ callers ch) : Cls (KK ch Q M X n) :=
  ⟨fun c => .const n c, fun a b => .sub a b, fun a b => .congr a b, fun a => (E.firm.tame n hn _ a).sharp E.firm.scale⟩

theorem reads_mem (hr : readsTarget ch n) : n ∈ callers ch := P1986.reads_mem hr

/-- Two cuts of one clock keep their order. -/
theorem order (E : Env ch Q M X) (hn : n ∈ callers ch) {t u : MosaicTime} (ht : IsCut ch.key.requests n t) (hu : IsCut ch.key.requests n u) :
    (∀ j, stp ch Q M X n t j < stp ch Q M X n u j) ∨ (∀ j, stp ch Q M X n t j = stp ch Q M X n u j) ∨ ∀ j, stp ch Q M X n u j < stp ch Q M X n t j := by
  have h1 := fun j => (E.firm.alike 0 j).order n hn t u ht hu
  have h2 := fun j => (E.firm.alike 0 j).order n hn u t hu ht
  rcases lt_trichotomy (stp ch Q M X n t 0) (stp ch Q M X n u 0) with h | h | h
  · exact .inl fun j => (h1 j).2 h
  · refine .inr (.inl fun j => ?_)
    have a := mt (h1 j).1 h.not_lt
    have b := mt (h2 j).1 h.symm.not_lt
    exact le_antisymm (not_lt.1 b) (not_lt.1 a)
  · exact .inr (.inr fun j => (h2 j).2 h)

/-- A child leaves its parent at the jump of one and the same request. -/
theorem kid (E : Env ch Q M X) {s : ℕ} (hs : child n s ∈ callers ch) : ∃ i r, ∀ j, Kid ch (Q j) (M j) (X j) n s i r := by
  obtain ⟨h1, h2⟩ := kid_ne n s
  obtain ⟨i, r, B⟩ := P1986.by_ex (E.draft 0) hs h1 h2
  exact ⟨i, r, fun j => kid_by (E.draft j) hs ⟨B.get, B.jump, B.addr, ((E.firm.alike 0 j).child _ hs h1 h2 i (List.getElem?_eq_some_iff.1 B.get).1).2 B.step⟩⟩

theorem birth_eq (E : Env ch Q M X) (hn : n ∈ callers ch) (j : ℕ) : poolBirth (X j) n = poolBirth (X 0) n := (E.firm.alike 0 j).birth n hn

/-! Readings. -/

/-- The length of a side at a cut is a reading. -/
theorem seen_len (hr : readsTarget ch n) {t : MosaicTime} (ht : IsCut ch.key.requests n t) (s : F14.Side) :
    KK ch Q M X n fun j => (sideLen (X j) n (stp ch Q M X n t j) s : ℤ) :=
  (Seen.low s hr ht ht).congr (.of_forall fun j => by dsimp only; rw [low_self])

theorem seen_low (hr : readsTarget ch n) {t u : MosaicTime} (ht : IsCut ch.key.requests n t) (hu : IsCut ch.key.requests n u) (s : F14.Side) :
    KK ch Q M X n fun j => (low (X j) n (stp ch Q M X n t j) (stp ch Q M X n u j) s : ℤ) := .low s hr ht hu

/-- Rim, source and target at a reader. -/
theorem rim_at (E : Env ch Q M X) (hr : readsTarget ch n) (j : ℕ) : ∃ c z, mosaicCaller (X j) n = some c ∧ 0 < (mosaicTrace (X j) n).length ∧
    mosaicState (X j) n (stp ch Q M X n .start j) = some z ∧ P1647.Rim (X j) n c.disk.boundary z ∧ z.disk = c.disk := by
  obtain ⟨c, hc⟩ := caller (E.draft j) (reads_mem hr)
  have h0 := trace_pos (E.draft j) hr
  obtain ⟨z, R, h⟩ := P1647.rim_of hc h0
  exact ⟨c, z, hc, h0, R.state, R, h⟩

theorem seen_target (E : Env ch Q M X) (hr : readsTarget ch n) : KK ch Q M X n fun j => targetAt (X j) n := by
  have C := cls E (reads_mem hr)
  have h1 : KK ch Q M X n fun j => sourceAt (X j) n + sideLen (X j) n 0 .left + 1 :=
    C.addc (C.add (.source hr) (seen_len hr .start .left)) 1
  have h2 : KK ch Q M X n fun j => rimLen (X j) n := .rim n
  rcases C.le h2 h1 with h | h
  · refine C.congr (C.sub h1 h2) (h.mono fun j hj => ?_)
    obtain ⟨c, z, -, -, -, R, -⟩ := rim_at E hr j
    rcases R.tgt with k | k
    · have := R.target.2.1; omega
    · exact k.symm
  · refine C.congr h1 (h.mono fun j hj => ?_)
    obtain ⟨c, z, -, -, -, R, -⟩ := rim_at E hr j
    rcases R.tgt with k | k
    · exact k.symm
    · have := R.target.1; omega

/-- State at a cut of a reader. -/
theorem live (E : Env ch Q M X) (hr : readsTarget ch n) {t : MosaicTime} (ht : IsCut ch.key.requests n t) (j : ℕ) :
    ∃ c z, mosaicCaller (X j) n = some c ∧ 0 < (mosaicTrace (X j) n).length ∧ mosaicState (X j) n (stp ch Q M X n t j) = some z := by
  obtain ⟨c, hc⟩ := caller (E.draft j) (reads_mem hr)
  obtain ⟨z, hz⟩ := state_at (E.draft j) (reads_mem hr) ht
  exact ⟨c, z, hc, trace_pos (E.draft j) hr, hz⟩

end CriticalFK.P1981
