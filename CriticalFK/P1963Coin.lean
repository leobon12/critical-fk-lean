import CriticalFK.P1963Side

/-! P1963, part 10a: **coin and fields of a counted wall** (`side_law`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S08 S10 S48 P1942
open ST3 (Loop)

variable (hs : S43.U6_1a_signs) (hC : S02.CLE4SphereLaw) (h6 : P6_1)
include hs hC h6

omit hs hC h6 in
theorem cen_of {Lm : PalmSample → PlaneField} (mL : Measurable Lm) : Measurable fun x : PalmSample => cen x.2 (Lm x) := by
  have m : Measurable fun x : PalmSample => (x.2,Lm x) := Measurable.prodMk measurable_snd mL
  exact Measurable.comp (g := fun p : S10.Wall × PlaneField => cen p.1 p.2) (f := fun x : PalmSample => (x.2,Lm x)) cen_measurable m

omit hs in
/-- Loop, flag, coin and fields. -/
theorem coin_law {Lm : PalmSample → PlaneField} (mL : Measurable Lm) {η : Kernel Loop (Bool → Parts)} [IsMarkovKernel η]
    (h2 : camp.map (fun x => ((x.2.loop,bitOf x.2),cen x.2 (Lm x))) = camp.map (fun x => (x.2.loop,bitOf x.2)) ⊗ₘ η.comap Prod.fst measurable_fst)
    {R : Kernel (Loop × Bool) (Bool × (Bool → Parts))} [IsMarkovKernel R] (eR : ∀ z, R z = fairBit.prod ((η z.1).map fun y b => y (xor z.2 b))) :
    (camp.prod fairBit).map (fun q => ((q.1.2.loop,q.2),(!(xor (bitOf q.1.2) q.2),fun b => cen q.1.2 (Lm q.1) (xor q.2 b)))) =
      ((camp.map fun x => x.2.loop).prod fairBit) ⊗ₘ R := by
  have : IsProbabilityMeasure (preliminaryLaw false) := (h6.1 false).1.1
  have : PolishSpace Loop := ST3.loop_polish
  have ml : Measurable fun x : PalmSample => x.2.loop := P209.measurable_loop.comp measurable_snd
  have mb : Measurable fun x : PalmSample => bitOf x.2 := bit_measurable.comp measurable_snd
  have mc := cen_of mL
  exact flag_split (l := fun x : PalmSample => x.2.loop) (bt := fun x => bitOf x.2) (m := fun x => cen x.2 (Lm x)) ml mb mc h2 (bit_fair hC h6) eR

/-- **Coin and fields, given loop and flag.** -/
theorem side_law (hσ : SigmaFinite (camp.map fun x => x.2.loop)) :
    ∃ (Lm : PalmSample → PlaneField) (R : Kernel (Loop × Bool) (Bool × (Bool → Parts))) (_ : IsMarkovKernel R), Measurable Lm ∧
      (∀ᵐ x ∂camp, Lm x = liftAtWall x.1.1 x.2) ∧
      (∀ᵐ l ∂(camp.map fun x => x.2.loop).prod fairSide, (l.1.IsSimple ∧ pole ∉ l.1.trace) ∧
        R l = fairBit.prod (Measure.pi fun b => partLaw (l.1,xor l.2 b))) ∧
      (camp.prod fairBit).map (fun q => ((q.1.2.loop,q.2),(!(xor (bitOf q.1.2) q.2),fun b => cen q.1.2 (Lm q.1) (xor q.2 b)))) =
        ((camp.map fun x => x.2.loop).prod fairBit) ⊗ₘ R := by
  obtain ⟨Lm, η, iη, mL, he, h1, h2⟩ := fields_given hs hC h6 hσ
  obtain ⟨R, iR, eR⟩ := exists_swap η
  have a1 := side_law' hC h6 hσ h1
  have a2 : ∀ᵐ l ∂(camp.map fun x => x.2.loop).prod fairSide, (l.1.IsSimple ∧ pole ∉ l.1.trace) ∧
      R l = fairBit.prod (Measure.pi fun b => partLaw (l.1,xor l.2 b)) := a1.mono fun l hl => ⟨hl.1, (eR l).trans (congrArg _ hl.2)⟩
  exact ⟨Lm, R, iR, mL, he, a2, coin_law hC h6 mL h2 eR⟩

end CriticalFK.P1963
