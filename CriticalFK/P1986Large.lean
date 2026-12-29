import CriticalFK.P1986Main

/-! P1986. The least lengths of the sides of a reader and its source go to infinity. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut rimLen sideLen sourceAt targetAt low)

variable {c : FiniteChartCode} {a : S12.Address} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {A : Set ℕ}

/-- A nonnegative sequence which contains a mark with a nonzero factor goes to infinity. -/
theorem mark_top (H : Run c Q M X s) {b : BirthMark} (hb : b ∈ c.key.marks) {y : ℕ → ℤ} {ε : ℤ} (hε : ε ≠ 0)
    (h : Cb c Q M X A {b} fun j => y j - ε * birthMarkValue (X j) b) (h0 : ∀ j, 0 ≤ y j) : Tendsto y atTop atTop := by
  obtain ⟨q, h1, h2, -⟩ := cb_mark (Q := Q) (M := M) (X := X) (E := {b}) hb
  have h3 : Comb (RR c Q M X A) (Eix c {b}) fun j => y j - ε * RR c Q M X A (.inl q) j := Comb.congr h (.of_forall fun j => by rw [h2 A j])
  obtain ⟨κ, h4, h5⟩ := Comb.not_fixed (H.free A) (show (.inl q : Ix c) ∈ Eix c {b} from ⟨q, b, rfl, rfl, h1⟩) hε h3
  exact to_top H.scale h4 h5 (.of_forall h0)

theorem large_all (H : Run c Q M X s) (hr : readsTarget c a) {t u : MosaicTime} (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u)
    (htu : stp c (Q 0) (M 0) (X 0) a t ≤ stp c (Q 0) (M 0) (X 0) a u) (σ : F14.Side) :
    Tendsto (fun j => (low (X j) a (stp c (Q j) (M j) (X j) a t) (stp c (Q j) (M j) (X j) a u) σ : ℤ)) atTop atTop := by
  have hb := (mu_mem (H.draft 0) hr).1
  obtain ⟨k1, k2⟩ := (known_all H _ a rfl hr).sides H hr (E := {mu (X 0) a}) fun k hk _ => hk
  have h := low_cb (E := {mu (X 0) a}) H (reads_mem hr) (outside_ins (P := Q 0) (m := M 0) (X 0) a) σ ht _ u hu htu rfl
  cases σ with
  | left => exact mark_top H hb (ε := 1) one_ne_zero ((h.add k1).congr (.of_forall fun j => by ring)) fun j => by positivity
  | right => exact mark_top H hb (ε := -1) (by norm_num) ((h.add k2).congr (.of_forall fun j => by ring)) fun j => by positivity

theorem source_all (H : Run c Q M X s) (hr : readsTarget c a) (hf : poolBirth (X 0) a = a) :
    Tendsto (fun j => sourceAt (X j) a) atTop atTop ∧ Tendsto (fun j => rimLen (X j) a - sourceAt (X j) a) atTop atTop := by
  have hb := (mu_mem (H.draft 0) hr).2
  rw [hf] at hb
  have h0 : ∀ j, 0 ≤ sourceAt (X j) a ∧ 0 ≤ rimLen (X j) a - sourceAt (X j) a := fun j => by
    obtain ⟨R, T, S, B⟩ := start_at (reads_alive (H.draft j) hr)
    have := B.hS
    rw [B.src_eq, B.rim_eq]; omega
  refine ⟨mark_top (A := ∅) H hb (ε := 1) one_ne_zero ((Comb.const _ _ 0).congr (.of_forall fun j => ?_)) fun j => (h0 j).1,
    mark_top H hb (ε := -1) (by norm_num) ((rim_cb H (reads_mem hr)).1.congr (.of_forall fun j => ?_)) fun j => (h0 j).2⟩
  · rw [source_mark]; ring
  · rw [source_mark]; ring

end CriticalFK.P1986
