import CriticalFK.P2014Low
import CriticalFK.P2014Elig
import CriticalFK.P1893Seq

/-! P2014. Along a row the births of all callers settle: whether the disk cut off by a bridge inherits a list is a comparison of two combinations. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2014
open I01 P1402 P1893 P1986 P1988
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut sideLen low)
open P1649 (Alive Settles IsT)
open P873 (child)
open P1514 (birthStep)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {n : S12.Address} {s : ℕ}
variable {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {σ₀ : ChartScales}

/-- The slot at which a reader aims belongs to its list. -/
theorem target_elig (D : Draft c P m x) (hr : readsTarget c n) : ∃ v, IsT x n 0 v ∧ Elig x n v := by
  obtain ⟨v, ι, ⟨d, hd, h1⟩, -, h2, -⟩ := reader_data D hr
  exact ⟨v, h2, d, hd, (P656.target_spec h1).1⟩

/-- A child leaves its parent at the jump of one request, a bridge of one side or a ring. -/
theorem kid_row (H : Row c Q M X σ₀) (hs : child n s ∈ callers c) : ∃ i r, (∀ j, P1981.Kid c (Q j) (M j) (X j) n s i r) ∧
    ∃ τ, ∀ j, ∃ e, (P1752.pieceOf c (X j) (Q j) (M j) i r).events = [e] ∧ (mosaicTrace (X j) n)[birthStep (X j) n s]? = some e ∧
      (∃ d0, mosaicCaller (X j) n = some d0 ∧ mosaicCaller (X j) (child n s) = some (detachedCaller (X j).2.1 d0 e)) ∧
      if P1923.isUp r then ∃ σ runs, e.step = .face σ runs else ∃ k, e.step = .bridge τ k := by
  obtain ⟨h1, h2⟩ := P1981.kid_ne n s
  obtain ⟨i, r, B⟩ := by_ex (H.draft 0) hs h1 h2
  have B' : ∀ j, By c (Q j) (M j) (X j) (child n s) i r := fun j =>
    ⟨B.get, B.jump, B.addr, ((H.core 0 j).child _ hs h1 h2 i (List.getElem?_eq_some_iff.1 B.get).1).2 B.step⟩
  have K := fun j => P1981.kid_by (H.draft j) hs (B' j)
  have hb := fun j => by_born (H.draft j) hs h1 h2 (B' j)
  choose z e g1 g2 g3 using hb
  refine ⟨i, r, K, (e 0).step.side, fun j => ⟨e j, g2 j, ?_, ?_, ?_⟩⟩
  · have h3 := (g1 j).1.2
    rw [P1596.child_drop] at h3
    rwa [show requestStep (X j) (Q j) (mosaicRequests c.key.requests) (M j) n (.beforeJump i) = birthStep (X j) n s from (K j).step] at h3
  · obtain ⟨-, d, h3, h4⟩ := g1 j
    rw [P1596.child_drop] at h3
    exact ⟨d, h3, h4⟩
  · have h3 := g3 j
    split_ifs at h3 ⊢ with h4
    · exact h3
    · obtain ⟨σ, k, h3⟩ := h3
      have h5 := side_kind (H.core j 0) B.get B.jump (g2 j) (g2 0)
      rw [h3] at h5
      exact ⟨k, by rw [h3, ← h5]; rfl⟩

/-- **What a bridge takes from the list** is a combination. -/
theorem lost_cb (H : Row c Q M X σ₀) {i r} (K : ∀ j, P1981.Kid c (Q j) (M j) (X j) n s i r) (hn : n ∈ callers c) {w : ℕ → F14.Side → ℤ} (τ : F14.Side)
    (hw : ∀ τ, Cb c Q M X ∅ ∅ fun j => w j τ) : Cb c Q M X ∅ ∅ fun j => lost (X j) n (birthStep (X j) n s) τ (w j) := by
  have hcut : IsCut c.key.requests n (.beforeJump i) := .before (K 0).get (K 0).addr (K 0).jump
  have e1 := side_cb (E := ∅) H hn τ _ _ hcut rfl
  have e2 := low_cb (E := ∅) H hn τ .start _ _ hcut (Nat.zero_le _) rfl
  have hst : ∀ j, stp c (Q j) (M j) (X j) n (.beforeJump i) = birthStep (X j) n s := fun j => (K j).step
  have h1 := ((e2.sub e1).min H.free ((e1.add (hw τ)).neg)).neg
  refine h1.congr (.of_forall fun j => ?_)
  rw [hst j]
  unfold lost
  change _ = - min ((low (X j) n 0 (birthStep (X j) n s) τ : ℤ) - sideLen (X j) n 0 τ - (sideLen (X j) n (birthStep (X j) n s) τ - sideLen (X j) n 0 τ)) _
  omega

/-- The size of the bridge is a coordinate. -/
theorem size_cb {i r} (hr : (requests c)[i]? = some r) (hj : r.isJump = true) (hu : P1923.isUp r = false) {k : ℕ → ℕ} {τ : F14.Side}
    (hk : ∀ j, ∃ e, (P1752.pieceOf c (X j) (Q j) (M j) i r).events = [e] ∧ e.step = .bridge τ (k j)) : Cb c Q M X ∅ ∅ fun j => (k j : ℤ) := by
  obtain ⟨n', ε, rfl⟩ := not_up hj hu
  refine (cb_bridge hr).congr (.of_forall fun j => ?_)
  obtain ⟨e, h1, h2⟩ := hk j
  exact (P865.cutAt_eq hr h1 h2).symm

/-- **The lists of the readers.** -/
theorem rest_all (H : Row c Q M X σ₀) : ∀ (L : ℕ) (n : S12.Address), n.length = L → readsTarget c n →
    ∃ w : ℕ → F14.Side → ℤ, (∀ j, Rest (X j) n (w j)) ∧ ∀ τ, Cb c Q M X ∅ ∅ fun j => w j τ := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a hL hr
  have ha := reads_mem hr
  have hal := fun j => reads_alive (H.draft j) hr
  by_cases hf : poolBirth (X 0) a = a
  · exact ⟨fun _ _ => 0, fun j => rest_fresh (H.draft j) ha (((H.core 0 j).birth a hr).trans hf) (hal j), fun τ => Comb.const _ _ 0⟩
  obtain ⟨-, h1, h2⟩ := source_zero (H.draft 0) ha hf
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  set n := a.dropLast with hn
  have hlen : n.length < L := by rw [hn, List.length_dropLast, ← hL]; have := List.length_pos_of_ne_nil h1; omega
  rw [hs] at ha hr hf hal
  have hpr := P1981.kid_reads (H.draft 0) ha
  obtain ⟨w, w1, w2⟩ := ih _ hlen n rfl hpr
  obtain ⟨i, r, K, τ, hk⟩ := kid_row H ha
  have hf' : ∀ j, poolBirth (X j) (child n s) ≠ child n s := fun j => by rw [(H.core 0 j).birth _ hr]; exact hf
  have hu : P1923.isUp r = false := by
    by_contra hu
    obtain ⟨e, -, -, ⟨d0, g1, g2⟩, g3⟩ := hk 0
    rw [ite_eq_left (by simpa using hu)] at g3
    obtain ⟨σ, runs, g3⟩ := g3
    refine hf ((fresh_birth (H.draft 0) ha).1 ?_)
    rw [P1920.freshAt_eq g2]; unfold detachedCaller; rw [g3]; rfl
  simp only [hu, Bool.false_eq_true, ite_false] at hk
  choose e k1 k2 k3 k k4 using hk
  rw [hs]
  refine ⟨fun j => next τ (lost (X j) n (birthStep (X j) n s) τ (w j)), fun j => ?_, fun τ' => ?_⟩
  · obtain ⟨v, t1, t2⟩ := target_elig (H.draft j) hr
    exact rest_child (H.draft j) ha (hf' j) (reads_alive (H.draft j) hpr) (w1 j) (hal j) t1 t2 (k2 j) (k4 j)
  · have h3 := lost_cb H K (reads_mem hpr) τ w2
    unfold next
    by_cases h4 : τ' = τ
    · by_cases h5 : τ = .left
      · simpa only [h4, h5, ite_true] using h3.subc 1
      · simpa only [h4, h5, ite_true, ite_false] using h3
    · simpa only [h4, ite_false] using Comb.const _ _ 0

/-- **Births settle along a row.** -/
theorem birth_settles (H : Row c Q M X σ₀) {a : S12.Address} (ha : a ∈ callers c) : Settles fun j => poolBirth (X j) a ≠ a := by
  have hb := H.draft 0
  by_cases h1 : a = [] ∨ a = [0]
  · exact .of_not (.of_forall fun j hf => by
      obtain ⟨-, g1, g2⟩ := source_zero (H.draft j) ha hf
      exact h1.elim g1 g2)
  push Not at h1
  obtain ⟨s, hs⟩ := P1596.child_of h1.1 h1.2
  rw [hs] at ha ⊢
  set n := a.dropLast
  have hpr := P1981.kid_reads hb ha
  obtain ⟨w, w1, w2⟩ := rest_all H _ n rfl hpr
  obtain ⟨i, r, K, τ, hk⟩ := kid_row H ha
  cases hu : P1923.isUp r with
  | true =>
    refine .of_not (.of_forall fun j hf => ?_)
    obtain ⟨e, -, -, ⟨d0, g1, g2⟩, g3⟩ := hk j
    rw [ite_eq_left hu] at g3
    obtain ⟨σ, runs, g3⟩ := g3
    refine hf ((fresh_birth (H.draft j) ha).1 ?_)
    rw [P1920.freshAt_eq g2]; unfold detachedCaller; rw [g3]; rfl
  | false =>
    simp only [hu, Bool.false_eq_true, ite_false] at hk
    choose e k1 k2 k3 k k4 using hk
    refine (Comb.lt H.free (lost_cb H K (reads_mem hpr) τ w2) (size_cb (K 0).get (K 0).jump hu fun j => ⟨e j, k1 j, k4 j⟩)).congr (.of_forall fun j => ?_)
    exact inherits_iff (H.draft j) ha (reads_alive (H.draft j) hpr) (w1 j) (k2 j) (k4 j)

end CriticalFK.P2014
