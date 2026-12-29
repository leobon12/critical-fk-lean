import CriticalFK.S41DefsWeld
import MoT.S13R3D

/-! P437, part 2: records of ordered chains (`MoT.S05M5.recd`) for any objects with a length and a normal form. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S05M5
open scoped NNReal ENNReal Real Classical

namespace CriticalFK.P437

variable {X Y Z : Type}

/-- A change of the objects respects the ordered collection. -/
theorem sameChain_map (f : X → Y) {r s : RawChain X} (h : SameChain r s) : SameChain (r.map f) (s.map f) := by
  obtain ⟨e, h1, h2⟩ := exists_iso h
  refine sameChain_of_iso ((occMap f r).symm.trans (e.trans (occMap f s))) (fun j => ?_) fun i j => ?_
  · obtain ⟨j, rfl⟩ := (occMap f r).surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [ob_map, ob_map, h1]
  · obtain ⟨i, rfl⟩ := (occMap f r).surjective i
    obtain ⟨j, rfl⟩ := (occMap f r).surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    have hl : ∀ (u : RawChain X) (i : Occ u), lab (u.map f) (occMap f u i) = lab u i := fun u i => lab_map f u i
    rw [hl, hl, hl, hl]; exact h2 i j

/-- The code of a chain. -/
def codeOf (L : X → ℝ≥0∞) (N : X → Z) : Chain X → RawChain Z := Quotient.lift (recd L N) fun _ _ h => recd_congr h

theorem measurable_codeOf [MeasurableSpace X] [MeasurableSpace Z] {L : X → ℝ≥0∞} {N : X → Z} (hL : Measurable L) (hN : Measurable N) :
    Measurable (codeOf L N) := fun _ hs => measurable_recd hL hN hs

/-- **A tidy chain is a function of its code**, if `B` gives back the objects from their normal forms. -/
theorem codeOf_spec {L : X → ℝ≥0∞} {N : X → Z} {B : Z → X} {r : RawChain X} (H : Tidy L r) (hB : ∀ i : Occ r, B (N (ob r i)) = ob r i) :
    Chain.mk ((codeOf L N (Chain.mk r)).map B) = Chain.mk r := by
  show Chain.mk ((recd L N r).map B) = Chain.mk r
  set u := recd L N r
  obtain ⟨e, he⟩ : ∃ e : Occ r ≃ Occ u, ∀ i : Occ r, ob u (e i) = N (ob r i) ∧ lab u (e i) = (pre L r i).toReal ∧
      First L r (e i) i := exists_recd_iso H
  have hlt : ∀ i j : Occ r, lab r i < lab r j ↔ lab u (e i) < lab u (e j) := fun i j => by
    rw [(he i).2.1, (he j).2.1, ENNReal.toReal_lt_toReal (H.fin i).ne (H.fin j).ne, pre_lt_iff H]
  refine Quotient.sound (SameChain.symm (sameChain_of_iso (e.trans (occMap _ u)) (fun i => ?_) fun i j => ?_))
  · rw [Equiv.trans_apply, ob_map, (he i).1, hB i]
  · rw [hlt i j, Equiv.trans_apply, Equiv.trans_apply]
    exact (lab_map B u (e i)).symm ▸ (lab_map B u (e j)).symm ▸ Iff.rfl

/-- Prefix sums are at most the total sum. -/
theorem pre_le (L : X → ℝ≥0∞) (r : RawChain X) (i : ℕ) : pre L r i ≤ ∑' j, len L r j :=
  ENNReal.tsum_le_tsum fun j => by split_ifs; exacts [le_rfl, bot_le]

/-- A measurable change of the objects with a parameter. -/
theorem measurable_map_param {P : Type} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y] {f : P → X → Y}
    (hf : Measurable fun q : P × X => f q.1 q.2) : Measurable fun q : P × RawChain X => q.2.map (f q.1) := by
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : Measurable fun q : P × RawChain X => q.2 n := (measurable_pi_apply n).comp measurable_snd
  show Measurable fun q : P × RawChain X => (q.2 n).map fun p => (p.1, f q.1 p.2)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have h2 : (fun q : P × RawChain X => (q.2 n).map fun p => (p.1, f q.1 p.2)) = fun _ => none := by
      funext q
      cases h : q.2 n with
      | none => rfl
      | some p => exact (hX.false p.2).elim
    rw [h2]; exact measurable_const
  have h3 : Measurable fun q : P × RawChain X => (q.2 n).elim ((0 : ℝ), x₀) id := (S04J0.measurable_elim _ measurable_id).comp h1
  have h4 : Measurable fun q : P × RawChain X => if (q.2 n).isSome then
      some (((q.2 n).elim ((0 : ℝ), x₀) id).1, f q.1 ((q.2 n).elim ((0 : ℝ), x₀) id).2) else none := by
    refine Measurable.ite (measurable_snd (measurableSet_occ n)) (measurable_some.comp ?_) measurable_const
    exact h3.fst.prodMk (hf.comp (measurable_fst.prodMk h3.snd))
  convert h4 using 2 with q
  cases q.2 n <;> simp

end CriticalFK.P437
