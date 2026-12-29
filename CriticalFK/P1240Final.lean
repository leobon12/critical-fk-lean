import CriticalFK.P1240Law
import CriticalFK.P1166Plan

/-! The signs of the nested disk loops are fair given the whole unsigned tree. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1240
open S10 P38 P203

theorem diskSignFactorization (hF : S43.U6_1a) (hS : S43.U6_1a_signs) :
    DiskSignFactorization := by
  intro U hU c n i hi B hB hocc ε
  by_cases hne : ∃ h : Fld U, unsignedTree (signedDiskSystem U c h) ∈ B
  · obtain ⟨h₀, hh₀⟩ := hne
    have hslot : ∀ k, ∃ s : List ℕ, Encodable.encode s = i k ∧ s ≠ [] := by
      intro k
      obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 (hocc h₀ hh₀ k)
      obtain ⟨s, hs, hn, _⟩ := (signedDiskSystem_slot U c h₀ _ _).1 hW
      exact ⟨s, hs, hn⟩
    choose s hs hn using hslot
    have hsi : Function.Injective s := fun a b hab =>
      hi ((hs a).symm.trans ((congrArg Encodable.encode hab).trans (hs b)))
    have hm := measurable_directed hF hU c
    have hact : ∀ᵐ S ∂(gffLaw U (fun _ => c)).map (directedDiskSystem U c),
        unsignedTree S ∈ B → ∀ k, (S (Encodable.encode (s k))).isSome := by
      have hmeas : MeasurableSet {S : WallSystem |
          unsignedTree S ∈ B → ∀ k, (S (Encodable.encode (s k))).isSome} := by
        refine (measurable_unsignedTree hB).imp ?_
        have he : {S : WallSystem | ∀ k, (S (Encodable.encode (s k))).isSome} =
            ⋂ k, {S : WallSystem | S (Encodable.encode (s k)) ≠ none} := by
          ext S
          simp [Option.isSome_iff_ne_none]
        change MeasurableSet {S : WallSystem | ∀ k, (S (Encodable.encode (s k))).isSome}
        rw [he]
        exact MeasurableSet.iInter fun k =>
          (show Measurable (fun S : WallSystem => S (Encodable.encode (s k))) from
            measurable_pi_apply _) (Lib.N34_2.measurableSet_option_ne_none S10.Wall)
      apply (ae_map_iff hm.aemeasurable hmeas).2
      refine ae_of_all _ fun h hb k => ?_
      rw [directedDiskSystem, unsignedTree_eraseLevels] at hb
      rw [directedDiskSystem, isSome_eraseLevels, hs k]
      exact hocc h hb k
    have hfair := fair_of_flip s hsi (fun k => flipInvariant hF hS (hn k) U hU c) hB hact ε
    have hE : MeasurableSet {S : WallSystem | unsignedTree S ∈ B ∧
        ∀ k, slotSign S (Encodable.encode (s k)) = ε k} := by
      have he : {S : WallSystem | unsignedTree S ∈ B ∧
          ∀ k, slotSign S (Encodable.encode (s k)) = ε k} =
          unsignedTree ⁻¹' B ∩ ⋂ k, {S | slotSign S (Encodable.encode (s k)) = ε k} := by
        ext S; simp
      rw [he]
      exact (measurable_unsignedTree hB).inter (MeasurableSet.iInter fun k =>
        measurable_slotSign _ (measurableSet_singleton (ε k)))
    have hE' : MeasurableSet {S : WallSystem | unsignedTree S ∈ B} := measurable_unsignedTree hB
    rw [Measure.map_apply hm hE, Measure.map_apply hm hE'] at hfair
    have hB' : ∀ h, unsignedTree (directedDiskSystem U c h) =
        unsignedTree (signedDiskSystem U c h) := fun h => unsignedTree_eraseLevels _
    convert hfair using 2
    · ext h
      change (unsignedTree (signedDiskSystem U c h) ∈ B ∧ _) ↔
        (unsignedTree (directedDiskSystem U c h) ∈ B ∧ _)
      rw [hB' h]
      refine and_congr_right fun hb => forall_congr' fun k => ?_
      rw [hs k, directedDiskSystem, slotSign_eraseLevels (hocc h hb k)]
    · congr 1
      ext h
      change unsignedTree (signedDiskSystem U c h) ∈ B ↔
        unsignedTree (directedDiskSystem U c h) ∈ B
      rw [hB' h]
  · have h1 : {h : Fld U | unsignedTree (signedDiskSystem U c h) ∈ B} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hne ⟨h, hh⟩
    have h2 : {h : Fld U | unsignedTree (signedDiskSystem U c h) ∈ B ∧
        ∀ k, slotSign (signedDiskSystem U c h) (i k) = ε k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hne ⟨h, hh.1⟩
    rw [h1, h2, measure_empty, mul_zero]

theorem Gap1_of : CriticalFK.P1166.Gap1 := diskSignFactorization

/-- The same statement in the plan of P203. -/
theorem P203_Gap1_of : CriticalFK.P203.Gap1 := diskSignFactorization

end CriticalFK.P1240
