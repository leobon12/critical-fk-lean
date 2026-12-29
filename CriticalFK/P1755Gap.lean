import CriticalFK.P1597Main
import CriticalFK.P1374

/-! P1755: a gap in front of a piece of a filled chart. The step before the piece is entered, or the steps between the last
place (start, end of a sweep or of a jump, step after an entered one) and the piece cut off disks without a triangle. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1755
open I01 S03 P873 P872 P865 P1302 P1597

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- A sweep or a jump of the caller `a` contains the step `l`. -/
def Covered (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) (l : ℕ) : Prop :=
  ∃ k r, (mosaicRequests c.key.requests)[k]? = some r ∧ r.address = a ∧ (r.isSweep = true ∨ r.isJump = true) ∧
    (rd c x P m k r).first ≤ l ∧ l < (rd c x P m k r).last

/-- A piece with a positive first step. -/
theorem piece_front (H : finiteMosaicAdmissible x P c.key.requests m) {i r} (hi : (mosaicRequests c.key.requests)[i]? = some r)
    (h0 : 0 < (rd c x P m i r).first) : ¬ IsCentral r ∧ (∀ b, r ≠ .fresh b) ∧ (rd c x P m i r).first ≤ (rd c x P m i r).last ∧
      (rd c x P m i r).first ≤ (mosaicTrace x r.address).length := by
  have A := adm_of H
  have hv := A.valid i r hi
  have hc : ¬ IsCentral r := by rintro ⟨t, u, rfl⟩; exact lt_irrefl _ h0
  have hf : ∀ b, r ≠ .fresh b := by rintro b rfl; exact lt_irrefl _ h0
  obtain ⟨d, hd⟩ := caller_of hv hc
  refine ⟨hc, hf, ?_⟩
  cases r with
  | central t u => exact (hc ⟨t, u, rfl⟩).elim
  | fresh a => exact (hf a rfl).elim
  | sweep a t u => exact ⟨hv.2.2.2.2.2.1.le, P1374.state_length hv.2.1⟩
  | terminal a t => exact ⟨le_rfl, P1374.state_length hv.2.1⟩
  | bridge a ε | face a ε | chunk a ε t u =>
    obtain ⟨e, z, he, -, hl, -⟩ := jump_read hd (by rfl) rfl hv
    exact ⟨by rw [show (rd c x P m i _).last = _ from hl]; exact Nat.le_succ _, (List.getElem?_eq_some_iff.1 he).1.le⟩

/-- The step in front of a piece with a gap is in no piece. -/
theorem front_free (H : finiteMosaicAdmissible x P c.key.requests m) {i r} (hi : (mosaicRequests c.key.requests)[i]? = some r)
    (h0 : 0 < (rd c x P m i r).first)
    (hno : ∀ k r', (mosaicRequests c.key.requests)[k]? = some r' → r'.address = r.address → (r'.isSweep = true ∨ r'.isJump = true) →
      (rd c x P m k r').last ≠ (rd c x P m i r).first) : ¬ Covered c x P m r.address ((rd c x P m i r).first - 1) := by
  rintro ⟨k, r', hk, ha, hs, h1, h2⟩
  have A := adm_of H
  obtain ⟨hc, hf, hl, -⟩ := piece_front H hi h0
  have h3 := hno k r' hk ha hs
  have hik : k ≠ i := by
    rintro rfl
    obtain rfl := Option.some.inj (hk.symm.trans hi)
    omega
  have h4 := A.separate k r' i r hk hi hik
  unfold MosaicPiece.Separate at h4
  rw [request_eq, request_eq] at h4
  have h5 : (rd c x P m k r').last ≤ (rd c x P m i r).first ∨ (rd c x P m i r).last ≤ (rd c x P m k r').first ∨
      (rd c x P m k r').first = (rd c x P m i r).first := by
    cases r' <;> simp only [MosaicRequest.isSweep, MosaicRequest.isJump, Bool.false_eq_true, or_self] at hs <;>
    cases r <;> first
      | exact (hc ⟨_, _, rfl⟩).elim
      | exact (hf _ rfl).elim
      | exact .inl (h4 ha)
      | (rcases h4 ha with h | h | h
         · exact .inl h
         · exact .inr (.inl h)
         · exact .inr (.inr h.2.2.1))
  omega

/-- Steps in front of the end of the exploration which are in no piece and not entered. -/
theorem idle_step (H : finiteMosaicAdmissible x P c.key.requests m) (F : Filled c x P m) {i r}
    (hi : (mosaicRequests c.key.requests)[i]? = some r) (h0 : 0 < (rd c x P m i r).first) {l : ℕ} (hl : l < (rd c x P m i r).first)
    (hc : ¬ Covered c x P m r.address l) (he : l ∉ entered c x r.address) {e} (hev : (mosaicTrace x r.address)[l]? = some e) :
    diskVolume e.child.filling.2 = 0 := by
  have hp := piece_mem (x := x) (P := P) (m := m) hi
  have h1 := address_caller hp
  have h2 := last_le_stop hp
  rw [request_eq] at h1 h2
  refine (F.1 r.address h1 l e hev (hl.trans_le ((piece_front H hi h0).2.2.1.trans h2)) ?_ he).2
  intro q hq ha hs h3
  obtain ⟨k, hk, hqe⟩ := piece_read hq
  refine hc ⟨k, q.request, hk, ha, hs, ?_⟩
  change (readMosaicPiece x P _ m k q.request).first ≤ l ∧ l < (readMosaicPiece x P _ m k q.request).last
  rw [← hqe]; exact h3

/-- Where a run of forgotten steps begins. -/
def Begins (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) (g : ℕ) : Prop :=
  g = 0 ∨ (∃ k r, (mosaicRequests c.key.requests)[k]? = some r ∧ r.address = a ∧ (r.isSweep = true ∨ r.isJump = true) ∧
    g = (rd c x P m k r).last) ∨ ∃ l ∈ entered c x a, g = l + 1

/-- **The shape of a gap.** -/
theorem gap_shape (H : finiteMosaicAdmissible x P c.key.requests m) (F : Filled c x P m) {i r}
    (hi : (mosaicRequests c.key.requests)[i]? = some r) (h0 : 0 < (rd c x P m i r).first)
    (hno : ¬ Covered c x P m r.address ((rd c x P m i r).first - 1)) :
    (rd c x P m i r).first - 1 ∈ entered c x r.address ∨ ∃ g < (rd c x P m i r).first, Begins c x P m r.address g ∧
      ∀ l, g ≤ l → l < (rd c x P m i r).first → ∀ e, (mosaicTrace x r.address)[l]? = some e → diskVolume e.child.filling.2 = 0 := by
  set f := (rd c x P m i r).first with hf
  by_cases h1 : f - 1 ∈ entered c x r.address
  · exact .inl h1
  right
  have key : ∀ k < f, (∀ l, k ≤ l → l < f → ¬ Covered c x P m r.address l ∧ l ∉ entered c x r.address) →
      ∃ g ≤ k, Begins c x P m r.address g ∧ ∀ l, g ≤ l → l < f → ¬ Covered c x P m r.address l ∧ l ∉ entered c x r.address := by
    intro k
    induction k with
    | zero => exact fun _ h => ⟨0, le_rfl, .inl rfl, h⟩
    | succ k ih =>
      intro hk h
      by_cases he : k ∈ entered c x r.address
      · exact ⟨k+1, le_rfl, .inr (.inr ⟨k, he, rfl⟩), h⟩
      by_cases hc : Covered c x P m r.address k
      · obtain ⟨n, r', hn, ha, hs, h3, h4⟩ := hc
        refine ⟨k+1, le_rfl, .inr (.inl ⟨n, r', hn, ha, hs, ?_⟩), h⟩
        by_contra h5
        exact (h (k+1) le_rfl hk).1 ⟨n, r', hn, ha, hs, by omega, by omega⟩
      · obtain ⟨g, h5, h6⟩ := ih (by omega) fun l h7 h8 => by
          rcases Nat.eq_or_lt_of_le h7 with rfl | h9
          · exact ⟨hc, he⟩
          · exact h l h9 h8
        exact ⟨g, by omega, h6⟩
  obtain ⟨g, h2, h3, h4⟩ := key (f - 1) (by omega) fun l h7 h8 => by
    obtain rfl : l = f - 1 := by omega
    exact ⟨hno, h1⟩
  exact ⟨g, by omega, h3, fun l h5 h6 e he => idle_step H F hi h0 h6 (h4 l h5 h6).1 (h4 l h5 h6).2 he⟩

/-- The first step of a jump is the designated step. -/
theorem jump_first {i r} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hj : r.isJump = true)
    (hv : (rd c x P m i r).Valid P (mosaicRequests c.key.requests) m) :
    designatedStep x P (mosaicRequests c.key.requests) m r.address i = some (rd c x P m i r).first ∧
      (rd c x P m i r).last = (rd c x P m i r).first + 1 := by
  cases r with
  | bridge a ε | face a ε | chunk a ε t u =>
    unfold designatedStep
    simp only [hi, MosaicRequest.address, ite_true]
    unfold rd at hv ⊢
    simp only [readMosaicPiece, MosaicRequest.address] at hv ⊢
    split at hv
    · exact absurd hv.2.1 (by simp)
    · rename_i j e h
      obtain ⟨j', h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e', h3, h2⟩ := Option.bind_eq_some_iff.mp h2
      cases Option.some.inj h2
      exact ⟨h1, rfl⟩
  | _ => cases hj

end CriticalFK.P1755
#print axioms CriticalFK.P1755.gap_shape
#print axioms CriticalFK.P1755.front_free
#print axioms CriticalFK.P1755.jump_first
