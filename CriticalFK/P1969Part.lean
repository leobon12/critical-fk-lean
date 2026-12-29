import CriticalFK.P1969Read

/-! P1969: the law of the embedded part of a cast is that of `embedK`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1969
open ST3 S08 S48 P495 I01 P1637 P1699 P1816 P1942

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem body_measurable_at (h : IsFan Φ) (q : Core Z) : Measurable fun v : Draw × P1699.Marks => body Φ q v.1 v.2 :=
  Measurable.comp (g := fun w : Core Z × Draw × P1699.Marks => body Φ w.1 w.2.1 w.2.2) (f := Prod.mk q) (body_measurable h) measurable_prodMk_left
theorem partOf_measurable_at (h : IsFan Φ) (q : Core Z) : Measurable fun v : Pre => partOf Φ q v :=
  Measurable.comp (g := fun w : Core Z × Pre => partOf Φ w.1 w.2) (f := Prod.mk q) (partOf_measurable h) measurable_prodMk_left

section
variable {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ]

/-- One pair of fans, the kernel of the plan. -/
theorem fibre_embed (h : IsFan Φ) (h0 : Φ.start = none) (q : Core Z) {f : EmbeddedPart → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ E, f E ∂embedK κ h h0 q = ∫⁻ x, ∫⁻ p, ∫⁻ m, f (body Φ q (x,p) m) ∂P782.palmMarks (recordOf (x,p)).1 ∂redMarks x.1.1 ∂κ (rootsOf Φ q) := by
  rw [embedK_lintegral κ h h0 q hf]
  have n2 : Measurable fun v : Draw × P1699.Marks => f (body Φ q v.1 v.2) := hf.comp (body_measurable_at h q)
  have n3 : Measurable fun a : Draw => ∫⁻ m, f (body Φ q a m) ∂P782.palmMarks (recordOf a).1 := n2.lintegral_kernel_prod_right' (κ := lastMarks)
  exact drawK_lintegral κ _ n3

/-- One pair of fans, the marks n in the frame p. -/
theorem fibre_part (h : IsFan Φ) (h0 : Φ.start = none) (q : Core Z) {c : Sized × (Bool → LoopCollection)} (hc : rootsOf Φ q = paired c)
    {f : EmbeddedPart → ℝ≥0∞} (hf : Measurable f) : ∫⁻ v, f (partOf Φ q v) ∂castK κ c = ∫⁻ E, f E ∂embedK κ h h0 q := by
  have n0 : Measurable fun v : Pre => f (partOf Φ q v) := hf.comp (partOf_measurable_at h q)
  rw [fibre_embed h h0 q hf, castK_lintegral κ c n0, hc]
  refine lintegral_congr fun x => lintegral_congr fun p => ?_
  have mr : Measurable (P1637.readIn p) :=
    measurable_pi_iff.2 fun i => (ST2.normalizingMap p).symm.continuous.measurable.comp (measurable_pi_apply i)
  have n4 : Measurable fun m : P1699.Marks => f (body Φ q (x,p) m) := (hf.comp (body_measurable_at h q)).comp measurable_prodMk_left
  rw [marks_moved (x,p)]
  exact (lintegral_map n4 mr).symm

/-- **The law of the embedded part.** -/
theorem part_law {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ] (h : IsFan Φ) (h0 : Φ.start = none)
    {e : Core Z → Sized × (Bool → LoopCollection)} (me : Measurable e) (he : ∀ᵐ q ∂coreLaw Φ, rootsOf Φ q = paired (e q)) :
    (coreLaw Φ ⊗ₘ (castK κ).comap e me).map (fun v => (v.1,partOf Φ v.1 v.2)) = coreLaw Φ ⊗ₘ embedK κ h h0 := by
  have hp := coreLaw_prob h
  have m0 : Measurable fun v : Core Z × Pre => (v.1,partOf Φ v.1 v.2) := measurable_fst.prodMk (partOf_measurable h)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m1 : Measurable fun v : Core Z × Pre => f (v.1,partOf Φ v.1 v.2) := hf.comp m0
  rw [lintegral_map hf m0, Measure.lintegral_compProd m1, Measure.lintegral_compProd hf]
  refine lintegral_congr_ae (he.mono fun q hq => ?_)
  exact fibre_part h h0 q hq (f := fun E => f (q,E)) (hf.comp measurable_prodMk_left)
end

end CriticalFK.P1969
#print axioms CriticalFK.P1969.part_law
