import CriticalFK.P1041Defs
import CriticalFK.P1041Edge

/-! P1041: the assembler is measurable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped Classical ENNReal

namespace CriticalFK.P1041
open ST3 (Loop LoopCollection Occurrence occurrenceLoop Sphere)
open P990 (K Chart DiskCode DiskFamily)
open P609 (Lc L)
open S49 (withEdge)

local instance : PolishSpace Loop := ST3.loop_polish
local instance : PolishSpace LoopCollection := ST3.collection_polish

theorem im_meas : Measurable fun q : (Chart × LoopCollection) × Loop => im (ext q.1.1) q.2 := by
  have h1 : Continuous fun q : Chart × Loop => im (ext q.1) q.2 :=
    im_cont.comp ((ext_cont.comp continuous_fst).prodMk continuous_snd)
  exact h1.measurable.comp (measurable_fst.fst.prodMk measurable_snd)

theorem tr_meas : Measurable fun q : Chart × LoopCollection => tr q.1 q.2 := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hB := im_meas hE
  have h1 := Kernel.measurable_kernel_prodMk_left (κ := P170.countingKernel.comap Prod.snd measurable_snd) hB
  convert h1 using 1
  funext q
  change (Measure.sum fun i : Occurrence q.2 => Measure.dirac (im (ext q.1) (occurrenceLoop i))) E =
    (Measure.sum fun i : Occurrence q.2 => Measure.dirac (occurrenceLoop i)) _
  have hs := measurable_prodMk_left (x := q) hB
  rw [Measure.sum_apply _ hE, Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  rw [Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hs]
  rfl

theorem elim_meas {X : Type} [MeasurableSpace X] {f : X → Measure Loop} (hf : Measurable f) (τ : List ℕ) :
    Measurable fun d : List ℕ → Option X => (d τ).elim (0 : Measure Loop) f :=
  (S04J0.measurable_elim (Y := X) (Z := Measure Loop) (0 : Measure Loop) hf).comp
    (measurable_pi_apply (X := fun _ : List ℕ => Option X) τ)

/-- Stated for an abstract space of charts: with the concrete one the unification is too expensive. -/
theorem code_gen {X : Type} [MeasurableSpace X] {T : X → LoopCollection → Measure Loop}
    (hT : Measurable fun q : X × LoopCollection => T q.1 q.2) {l : HField → LoopCollection} (hl : Measurable l) :
    Measurable fun p : X × S44.Duo => T p.1 (l p.2.2) :=
  hT.comp (measurable_fst.prodMk (hl.comp measurable_snd.snd))

theorem code_meas (h : S43.U6_1a) (s : Side) (e : Bool) : Measurable fun p : DiskCode => tr p.1 (Lc s e p.2.2) :=
  code_gen (X := Chart) (T := tr) (l := Lc s e) tr_meas (Lc_meas h s e)

theorem term_meas (h : S43.U6_1a) (s : Side) (e : Bool) (τ : List ℕ) : Measurable (term s e τ) :=
  elim_meas (X := DiskCode) (f := fun p => tr p.1 (Lc s e p.2.2)) (code_meas h s e) τ

theorem asm_meas (h : S43.U6_1a) (s : Side) (n : ℕ) : Measurable (asm s n) := by
  have h1 : Measurable (total s n) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have e1 : (fun d => total s n d E) = fun d => ∑' τ : List ℕ, term s (decide (Even (τ.length + n))) τ d E :=
      funext fun d => Measure.sum_apply _ hE
    rw [e1]
    exact Measurable.tsum fun τ => (Measure.measurable_coe hE).comp (term_meas h s _ τ)
  exact P13.recoverCollection_measurable.comp h1

end CriticalFK.P1041
