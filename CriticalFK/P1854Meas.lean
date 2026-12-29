import CriticalFK.P1854Cells
import CriticalFK.P1853Disk
import CriticalFK.P1858Meas

/-! P1854: measurability of the data read from scene, tapes and numbers. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open K13 (depth)
open S04 (boundaryLabel boundaryCircle)

theorem chart_meas {X : Type} [MeasurableSpace X] {d : X → S04.DiskState} {f : X → SideMap} (hd : Measurable d) (hf : Measurable f) :
    Measurable fun x => (⟨d x,f x⟩ : S11.QuantumChart) := measurable_comap_iff.2 (hd.prodMk hf)

theorem real_meas : Measurable Scene.real := by
  unfold Scene.real K13.realField
  have h1 : Measurable fun S : Scene => ((fun _ => .inl (),(S.face,fun _ _ => false)) : K13.Input) := measurable_const.prodMk (measurable_fst.fst.prodMk measurable_const)
  have h2 := P1858.framed_measurable.comp h1
  exact Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp ((continuous_fst.measurable (α := ST2.State)).comp h2.fst)).prodMk h1.snd.fst.snd)

/-- Evaluation of the map of a side. -/
theorem side_meas (b : Bool) : Measurable fun p : Scene × ℂ => p.1.side b (S11.closedRetraction p.2) := by
  have h1 : Measurable fun p : Scene × ℂ => ((⟨(0,0,0),p.1.side b⟩ : S11.QuantumChart),p.2) :=
    (chart_meas measurable_const ((measurable_pi_apply b).comp measurable_fst.snd.snd.snd)).prodMk measurable_snd
  exact P227.measurable_chart_embed.comp h1

theorem mark_meas (b : Bool) (c : ℝ) : Measurable fun p : Scene × ℝ => boundaryLabel (p.1.germ b).1.1.2.2 (p.1.germ b).1.2 (c * p.2) := by
  have h1 : Measurable fun p : Scene × ℝ => (p.1.germ b).1 := ((measurable_pi_apply b).comp measurable_fst.snd.snd.fst).fst
  exact P91.measurable_label.comp (h1.fst.snd.snd.prodMk (h1.snd.prodMk (measurable_snd.const_mul c)))

theorem rootAt_meas : Measurable fun p : Scene × ℝ => rootAt p.1 p.2 := by
  have h1 := (side_meas false).comp (measurable_fst.prodMk (mark_meas false (-1)))
  have e : (fun p : Scene × ℝ => rootAt p.1 p.2) = (fun p : Scene × ℂ => p.1.side false (S11.closedRetraction p.2)) ∘
      fun p : Scene × ℝ => (p.1,boundaryLabel (p.1.germ false).1.1.2.2 (p.1.germ false).1.2 (-1 * p.2)) := by
    funext p
    show rootAt p.1 p.2 = p.1.side false (S11.closedRetraction (boundaryLabel (p.1.germ false).1.1.2.2 (p.1.germ false).1.2 (-1 * p.2)))
    rw [neg_one_mul]; rfl
  rw [e]; exact h1

theorem turn_meas : Measurable fun p : Scene × ℝ => (p.1.turn p.2,p.2) := by
  refine Measurable.prodMk ?_ measurable_snd
  have h1 : ∀ b : Bool, Measurable fun p : Scene × ℝ => (birthDisk (p.1.germ b).1 (if b then -p.2 else p.2),(p.1.germ b).2) := by
    intro b
    have h2 : Measurable fun p : Scene × ℝ => p.1.germ b := (measurable_pi_apply b).comp measurable_fst.snd.snd.fst
    cases b with
    | false =>
      have h3 := mark_meas false 1
      simp only [one_mul] at h3
      exact (h2.fst.fst.prodMk h3).prodMk h2.snd
    | true =>
      have h3 := mark_meas true (-1)
      simp only [neg_one_mul] at h3
      exact (h2.fst.fst.prodMk h3).prodMk h2.snd
  exact measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk ((measurable_pi_iff.2 h1).prodMk measurable_fst.snd.snd.snd))

theorem ends_meas : Measurable fun p : FiniteMeasure ℂ × (ℕ → ℝ) => endsOf (p.1 : Measure ℂ) p.2 := by
  have hs : MeasurableSet {p : FiniteMeasure ℂ × (ℕ → ℝ) | P1853.GoodRim (p.1 : Measure ℂ)} := measurable_fst P1853.goodRim_measurable
  have hl : ∀ i, Measurable fun p : FiniteMeasure ℂ × (ℕ → ℝ) => boundaryLabel (p.1 : Measure ℂ) 1 (p.2 i) := fun i =>
    P91.measurable_label.comp (measurable_fst.prodMk (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  exact Measurable.ite hs ((hl 0).prodMk (measurable_pi_iff.2 fun j => hl (j+1))) measurable_const

variable {Λ : Measure Scene}

theorem base_meas (hC : ChartLaws Λ) : AEMeasurable (fun p : Scene × Tapes => baseOf p.1 p.2) (Λ.prod tapesLaw) := by
  have h1 : AEMeasurable (fun p : Scene × Tapes => fun n => pick p.1 p.2 n) (Λ.prod tapesLaw) := aemeasurable_pi_iff.2 hC.picks
  have h2 : Measurable fun p : Scene × Tapes => p.1 := measurable_fst
  exact (h2.fst.snd.fst.aemeasurable).prodMk ((real_meas.comp h2).aemeasurable.prodMk (h2.fst.snd.snd.aemeasurable.prodMk h1))

/-- ((scene, tapes), turn), numbers. -/
abbrev Tur := ((Scene × Tapes) × ℝ) × Numbers
def turLaw (Λ : Measure Scene) : Measure Tur := ((Λ.prod tapesLaw).prod unif).prod numbersLaw
/-- The exploration data. -/
def turData (q : Tur) : K13.Data := dataOf q.1.1.1 q.1.1.2 q.2 (rootAt q.1.1.1 q.1.2)

instance tur_prob [IsProbabilityMeasure Λ] : IsProbabilityMeasure (turLaw Λ) := by unfold turLaw; infer_instance

theorem tur_fst (Λ : Measure Scene) : Measure.QuasiMeasurePreserving (fun q : Tur => q.1.1) (turLaw Λ) (Λ.prod tapesLaw) :=
  Measure.QuasiMeasurePreserving.comp (g := Prod.fst) (f := Prod.fst) Measure.quasiMeasurePreserving_fst Measure.quasiMeasurePreserving_fst

theorem data_meas (hC : ChartLaws Λ) : AEMeasurable turData (turLaw Λ) := by
  have h1 : AEMeasurable (fun q : Tur => baseOf q.1.1.1 q.1.1.2) (turLaw Λ) := (base_meas hC).comp_quasiMeasurePreserving (tur_fst Λ)
  have h2 : ∀ n, AEMeasurable (fun q : Tur => endsOf (pick q.1.1.1 q.1.1.2 n).disk.2.2 (q.2 n)) (turLaw Λ) := fun n => by
    have h3 : AEMeasurable (fun q : Tur => (pick q.1.1.1 q.1.1.2 n).disk.2.2) (turLaw Λ) :=
      (P231.measurable_disk.snd.snd.comp_aemeasurable (hC.picks n)).comp_quasiMeasurePreserving (tur_fst Λ)
    exact ends_meas.comp_aemeasurable (h3.prodMk ((measurable_pi_apply n).comp measurable_snd).aemeasurable)
  have h4 : Measurable fun q : Tur => rootAt q.1.1.1 q.1.2 := rootAt_meas.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)
  exact (h1.prodMk (aemeasurable_pi_iff.2 h2)).prodMk h4.aemeasurable

end CriticalFK.P1854
