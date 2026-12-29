import CriticalFK.P1963Camp
import CriticalFK.P1963Bit
import CriticalFK.P1963Flag

/-! P1963, part 10: **coin and fields of a counted wall** (`side_law`): given the loop and the flag, the coin is fair and independent of the two centred fields,
which are free and independent. -/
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

/-- **The two centred fields, given the loop.** -/
theorem fields_given (hσ : SigmaFinite (camp.map fun x => x.2.loop)) :
    ∃ (Lm : PalmSample → PlaneField) (η : Kernel Loop (Bool → Parts)) (_ : IsMarkovKernel η), Measurable Lm ∧ (∀ᵐ x ∂camp, Lm x = liftAtWall x.1.1 x.2) ∧
      (∀ᵐ L ∂camp.map (fun x => x.2.loop), η L = Measure.pi fun c => partLaw (L,c)) ∧
      camp.map (fun x => ((x.2.loop,bitOf x.2),cen x.2 (Lm x))) = camp.map (fun x => (x.2.loop,bitOf x.2)) ⊗ₘ η.comap Prod.fst measurable_fst := by
  have H := P1964.inputs hs hC h6
  have hb := (h6.1 false).1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  obtain ⟨hH, Lm, mL, he, hT, -⟩ := P1761.gibbs H false _ hb
  let := P206.palm_standardBorel
  have : StandardBorelSpace S10.Wall := P206.wall_standardBorel
  have : PolishSpace Loop := ST3.loop_polish
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  have : Nonempty S10.Wall := ⟨defaultWall⟩
  have iσ : SigmaFinite ((wallCampbell (preliminaryLaw false)).map Prod.snd) := hb.2.2.2.2.2.2.2.2.2
  obtain ⟨K, hK, hj⟩ := P206.exists_record_kernel (wallCampbell (preliminaryLaw false)) Prod.snd id measurable_snd aemeasurable_id
  have hg := P1170.ae_goodWall mL (P1170.jointSideLaws P201.U6_1a_new hb hH mL he) K hj
  have iKL : IsMarkovKernel (K.map Lm) := Kernel.IsMarkovKernel.map K mL
  have hj' : camp.map (fun x => (x.2,Lm x)) = camp.map Prod.snd ⊗ₘ K.map Lm :=
    P206.record_kernel_map (wallCampbell (preliminaryLaw false)) Prod.snd id measurable_snd aemeasurable_id K hj mL
  obtain ⟨η, iη, h1, h2⟩ := fibre_fields (ν := camp) (w := Prod.snd) measurable_snd mL hj' P209.measurable_loop bit_measurable cen_measurable
    (G := fun L => Measure.pi fun c => partLaw (L,c)) (hg.mono fun W hW => by rw [Kernel.map_apply _ mL]; exact cen_law hW) hσ
  exact ⟨Lm, η, iη, mL, he, h1, h2⟩

omit hs in
/-- **The bit of a counted wall is fair, given its loop.** -/
theorem bit_fair : (camp.map fun x => (x.2.loop,bitOf x.2)).map (fun p => (p.1,!p.2)) = camp.map fun x => (x.2.loop,bitOf x.2) := by
  have hq : PreliminaryCoupling false (preliminaryLaw false) ∧ FairWalls (preliminaryLaw false) :=
    Classical.epsilon_spec (P644.Fair.exists_fair hC (h6.1 false).1)
  obtain ⟨-, -, h⟩ := hq.2
  have mlb : Measurable fun x : PalmSample => (x.2.loop,bitOf x.2) := (P209.measurable_loop.comp measurable_snd).prodMk (bit_measurable.comp measurable_snd)
  have mw : Measurable fun x : PalmSample => wallCode x.2 := P644.Fair.measurable_code.comp measurable_snd
  have mbb := P644.Fair.measurable_bb
  have mπ : Measurable fun c : P644.Fair.Code => (c.1,c.2.1) := by fun_prop
  have mn : Measurable fun p : Loop × Bool => (p.1,!p.2) := measurable_fst.prodMk ((measurable_of_countable _).comp measurable_snd)
  have h' := congrArg (Measure.map fun c : P644.Fair.Code => (c.1,c.2.1)) h
  change (((wallCampbell (preliminaryLaw false)).map fun x => wallCode x.2).map P644.Fair.bb).map _ = _ at h'
  rw [Measure.map_map mbb mw, Measure.map_map mπ (mbb.comp mw), Measure.map_map mπ mw] at h'
  rw [Measure.map_map mn mlb]
  exact h'

omit hs in
/-- **Coin and fields, given loop and flag.** -/
theorem side_law' (hσ : SigmaFinite (camp.map fun x => x.2.loop)) {η : Kernel Loop (Bool → Parts)} [IsMarkovKernel η] (h1 : ∀ᵐ L ∂camp.map (fun x => x.2.loop), η L = Measure.pi fun c => partLaw (L,c)) :
    ∀ᵐ l ∂(camp.map fun x => x.2.loop).prod fairSide, (l.1.IsSimple ∧ pole ∉ l.1.trace) ∧
      (η l.1).map (fun y b => y (xor l.2 b)) = Measure.pi fun b => partLaw (l.1,xor l.2 b) := by
  have hb := (h6.1 false).1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have : PolishSpace Loop := ST3.loop_polish
  have ml : Measurable fun x : PalmSample => x.2.loop := P209.measurable_loop.comp measurable_snd
  have a1 : ∀ᵐ l ∂(camp.map fun x => x.2.loop).prod fairSide, η l.1 = Measure.pi fun c => partLaw (l.1,c) := Measure.quasiMeasurePreserving_fst.ae h1
  have a2 : ∀ᵐ L ∂camp.map (fun x => x.2.loop), L.IsSimple ∧ pole ∉ L.trace := by
    let := P206.palm_standardBorel
    let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
    refine ae_down ml hσ (P := fun L => L.IsSimple ∧ pole ∉ L.trace) ?_
    filter_upwards [P644.Fair.ae_off_pole hC hb, P1013.ae_counted_valid hb] with x b1 b2
    exact ⟨b2.1, b1⟩
  filter_upwards [a1, Measure.quasiMeasurePreserving_fst.ae a2] with l b1 b2
  have i := fun c => partLaw_prob b2.1 b2.2 c
  refine ⟨b2, ?_⟩
  rw [b1, pi_swap]

end CriticalFK.P1963
