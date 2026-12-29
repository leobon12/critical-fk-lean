import CriticalFK.P1312Sweep
import CriticalFK.P1312Jump
import CriticalFK.P1312Other
import CriticalFK.P874Full
import CriticalFK.P564KeyCongr

/-! P1312: every label of an interface of a mosaic piece is the label of an edge in the cell
of this piece. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1312
open I01 S03 ST1 P872

variable {x : PalmSample}

/-- **Interfaces lie in the cells.** -/
theorem read_labels {P : ℝ} {qs : MosaicRequests} {m : MosaicMarks} {i : ℕ} {q : MosaicRequest}
    (hv : (readMosaicPiece x P qs m i q).Valid P qs m)
    (hp : ∀ n t, q = .terminal n t → ∃ z, (readMosaicPiece x P qs m i q).after = some z ∧
      0 < z.disk.filling.1)
    {L} (hL : L ∈ (readMosaicPiece x P qs m i q).outputs ∨ L ∈ (readMosaicPiece x P qs m i q).inputs)
    {a} (haL : a ∈ L) : Lies _ (readMosaicPiece x P qs m i q).cell a.1 := by
  obtain ⟨-, hb, ha, hr⟩ := hv
  cases q with
  | fresh n =>
    rcases hL with h | h
    · exact absurd h (List.not_mem_nil)
    · exact absurd h (List.not_mem_nil)
  | sweep n t u => exact sweep_piece rfl rfl rfl rfl hr.2.2.1 hr.2.2.2 hb ha hL haL
  | terminal n t =>
    obtain ⟨z, h1, h2⟩ := hp n t rfl
    exact terminal_piece rfl h1 h1 h2 hL haL
  | central t u => exact central_piece rfl hL haL
  | bridge n ε =>
    cases hj : mosaicJump x n P ε false (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj] at hb
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨he, -⟩ := jump_get hj
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hb
      have hz' := hz
      simp only [readMosaicPiece, MosaicRequest.address, hj] at hL hz' ⊢
      exact jump_piece (Or.inl rfl) hz' rfl rfl hz' he hL haL
  | face n ε =>
    cases hj : mosaicJump x n P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj] at hb
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨he, hf⟩ := jump_get hj
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hb
      have hz' := hz
      simp only [readMosaicPiece, MosaicRequest.address, hj] at hL hz' ⊢
      exact jump_piece (Or.inr (Or.inl ⟨rfl, hf rfl⟩)) hz' rfl rfl hz' he hL haL
  | chunk n ε t u =>
    cases hj : mosaicJump x n P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj] at hb
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨he, -⟩ := jump_get hj
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hb
      have hz' := hz
      simp only [readMosaicPiece, MosaicRequest.address, hj] at hL hz' ⊢
      exact jump_piece (Or.inr (Or.inr ⟨t, u, rfl⟩)) hz' rfl rfl hz' he hL haL

/-- Every label of an interface of a chart is the label of an edge in the cell of its piece. -/
theorem interface_labels {P : ℝ} {h : ℕ} {m : MosaicMarks} (ha : finiteMosaicAdmissible x P h m)
    {s : BoundaryPort} {a} (has : a ∈ chartInterface x P h m s) :
    ∃ p, (finiteMosaicPieces x P h m)[s.1]? = some p ∧ Lies _ p.cell a.1 := by
  unfold chartInterface at has
  cases hp : (finiteMosaicPieces x P h m)[s.1]? with
  | none => simp [hp] at has
  | some p =>
    refine ⟨p, rfl, ?_⟩
    simp only [hp] at has
    have hmem := List.mem_of_getElem? hp
    obtain ⟨L, hL, haL⟩ : ∃ L, (L ∈ p.outputs ∨ L ∈ p.inputs) ∧ a ∈ L := by
      cases hg : (if s.2.1 then p.outputs else p.inputs)[s.2.2]? with
      | none => simp [hg] at has
      | some L =>
        refine ⟨L, ?_, by simpa [hg] using has⟩
        have := List.mem_of_getElem? hg
        split_ifs at this
        · exact Or.inl this
        · exact Or.inr this
    have hv := ha.2.1 p hmem
    have ht := ha.2.2.2.2.2.2.2.2.1.2.1 p hmem
    rw [P874.pieces_get] at hp
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact read_labels hv (fun n t hq => ht n t (by rw [P564.readMosaicPiece_request, hq])) hL haL

end CriticalFK.P1312
