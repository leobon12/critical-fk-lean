import CriticalFK.P1969Draw

/-! P1969: **`P1942.Gap7`**, the fans over the casts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1969
open ST3 S08 S48 P495 I01 P1637 P1699 P1816 P1942
open S10 (AuxiliaryField)

section
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → P1854.Seed}
  {J : Measure CutRecord} {F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)}
  {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ]

omit [StandardBorelSpace Z] in
theorem swap_measurable : Measurable fun o : Cast × Core Z => (o.2,o.1.1) := measurable_snd.prodMk measurable_fst.fst

omit [StandardBorelSpace Z] in
/-- The embedded part on the sample space. -/
theorem part_measurable (h : IsFan Φ) : Measurable fun o : Cast × Core Z => partOf Φ o.2 o.1.1 :=
  Measurable.comp (g := fun w : Core Z × Pre => partOf Φ w.1 w.2) (f := fun o : Cast × Core Z => (o.2,o.1.1)) (partOf_measurable h) swap_measurable

/-- **Core and embedded part.** -/
theorem drawing_embed (w : P1854.IsWorld Φ ζ) (hJ : IsRec J) (hc : CastFacts J F)
    (hκ : twoDisks ⊗ₘ κ = (P1942.rho J).map (fun x => (diskPair x,x))) {γ : Kernel (Sized × Signs) (Core Z)}
    (W : Drawing (coreLaw Φ) (sizedOf ζ) (signsOf ζ) (castLaw J) (fun y => (shows y.1).1) (signsAt F) γ) :
    (Drawing.joint (castLaw J) γ W.mδ W.mV).map (fun o => (o.2,partOf Φ o.2 o.1.1)) = coreLaw Φ ⊗ₘ embedK κ w.fan w.start := by
  have m2 : Measurable fun v : Core Z × Pre => (v.1,partOf Φ v.1 v.2) := measurable_fst.prodMk (partOf_measurable w.fan)
  have k := Measure.map_map (μ := Drawing.joint (castLaw J) γ W.mδ W.mV) m2 (swap_measurable (Z := Z))
  rw [drawing_law w hJ hc hκ W, part_law w.fan w.start (loops_known w) (roots_seed w)] at k
  exact k.symm

/-- **Casts and tapes.** -/
theorem drawing_tapes (w : P1854.IsWorld Φ ζ) {γ : Kernel (Sized × Signs) (Core Z)}
    (W : Drawing (coreLaw Φ) (sizedOf ζ) (signsOf ζ) (castLaw J) (fun y => (shows y.1).1) (signsAt F) γ) :
    (Drawing.joint (castLaw J) γ W.mδ W.mV).map (fun o => (o.1,P1854.tapesOf ζ o.2)) = (castLaw J).prod P1854.tapesLaw := by
  refine W.joint_free (tapesOf_measurable w.seed) ?_
  rw [core_two w]
  exact core_parts w

theorem space_standard : StandardBorelSpace (Cast × Core Z) := by
  have := pre_standard
  have : StandardBorelSpace Cast := inferInstance
  have : StandardBorelSpace (Core Z) := inferInstance
  infer_instance
end

/-- **`P1942.Gap7`.** -/
theorem Gap7_of : CriticalFK.P1942.Gap7 := by
  intro Ω Z i1 i2 i3 i4 T Φ ζ w J F hJ hF hc κ iκ hκ
  obtain ⟨γ,W⟩ := exists_drawing w hJ hF.meas hc hκ
  exact ⟨Cast × Core Z,Prod.instMeasurableSpace,space_standard,Drawing.joint (castLaw J) γ W.mδ W.mV,Prod.snd,fun o => partOf Φ o.2 o.1.1,Prod.fst,
    measurable_snd,part_measurable w.fan,measurable_fst,W.joint_fst,drawing_embed w hJ hc hκ W,drawing_tapes w W,drawing_reads w hJ hc W⟩

end CriticalFK.P1969
#print axioms CriticalFK.P1969.Gap7_of
