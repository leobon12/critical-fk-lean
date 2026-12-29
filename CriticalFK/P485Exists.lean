import CriticalFK.S48StatementsStep
import CriticalFK.P485Noise
import CriticalFK.P191Couple
import CriticalFK.P191Standard
import CriticalFK.P189Borel
import CriticalFK.P165Path

/-! P485: `S48.TreeExists` from `S48.StepExists`: the step at each address is drawn from its disk and an independent uniform. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P485
open S48

lemma standard_loopDisk : StandardBorelSpace LoopDisk := by
  have := P189.finite_standard (X := ℂ)
  have : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn _
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  exact inferInstanceAs (StandardBorelSpace (((S04.StripField × FiniteMeasure ℂ × FiniteMeasure ℂ) × ℂ) × ST3.LoopCollection))

lemma eq_loopDisk : MeasurableEq LoopDisk := by
  have := standard_loopDisk
  let := upgradeStandardBorel LoopDisk
  infer_instance

lemma step_eta (s : StepData) {d : LoopDisk} (h : s.disk = d) : (⟨d, s.branch, s.shut, s.kids⟩ : StepData) = s := by
  subst h; rfl

/-- The tree over a family of steps: a sample is the disk of the root and one uniform for each address. -/
def grow {Ω₁ : Type} (S : Ω₁ → StepData) (f : LoopDisk → I → Ω₁) (l : Measure (LoopDisk × (List ℕ → I))) :
    TreeSpace (LoopDisk × (List ℕ → I)) where
  law := l
  disk := Prod.fst
  branch z := (S (f z.1 (z.2 []))).branch
  shut z := (S (f z.1 (z.2 []))).shut
  shift n z := ((S (f z.1 (z.2 []))).kids n, fun a => z.2 (n :: a))

theorem TreeExists_of (h : CriticalFK.S48.StepExists) : CriticalFK.S48.TreeExists := by
  obtain ⟨Ω₁, _, _, μ, S, hμ, md, mp, mk, ms, hd, hl, hg, ht⟩ := h
  have sL := standard_loopDisk
  have eL := eq_loopDisk
  have pU : IsProbabilityMeasure unitLaw := by
    rw [← hd]; exact (Measure.isProbabilityMeasure_map_iff md.aemeasurable).2 hμ
  have mkk : Measurable fun w => (S w).kids := Measurable.of_eval mk
  have mpk : Measurable fun w => ((S w).path, (S w).kids) := mp.prodMk mkk
  have mwd : Measurable fun w => (w, (S w).disk) := measurable_id.prodMk md
  have pQ : IsProbabilityMeasure (μ.map fun w => (w, (S w).disk)) :=
    (Measure.isProbabilityMeasure_map_iff mwd.aemeasurable).2 hμ
  obtain ⟨f, mf, hf⟩ := P191.noise (Q := μ.map fun w => (w, (S w).disk))
  have e1 : (μ.map fun w => (w, (S w).disk)).map Prod.snd = unitLaw := by
    rw [Measure.map_map measurable_snd mwd]; exact hd
  rw [e1] at hf
  have mff : Measurable fun z : LoopDisk × I => f z.1 z.2 := mf
  set Λ : Measure (List ℕ → I) := Measure.infinitePi fun _ => volume with hΛ
  have mpt : Measurable fun z : LoopDisk × (List ℕ → I) => (z.1, z.2 []) :=
    measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)
  have mpf : Measurable fun z : LoopDisk × (List ℕ → I) => f z.1 (z.2 []) := mff.comp mpt
  -- the sample at the root has the law `μ`
  have q1 : MeasurePreserving (fun z : LoopDisk × I => f z.1 z.2) (unitLaw.prod volume) μ := by
    refine ⟨mff, ?_⟩
    have := congrArg (Measure.map Prod.fst) hf
    rw [Measure.map_map measurable_fst (mff.prodMk measurable_fst), Measure.map_map measurable_fst mwd] at this
    exact this.trans Measure.map_id
  have q0 : MeasurePreserving (fun z : LoopDisk × (List ℕ → I) => (z.1, z.2 [])) (unitLaw.prod Λ) (unitLaw.prod volume) :=
    (MeasurePreserving.id unitLaw).prod (measurePreserving_eval_infinitePi (fun _ : List ℕ => (volume : Measure I)) [])
  refine ⟨LoopDisk × (List ℕ → I), inferInstance, inferInstance, grow S f (unitLaw.prod Λ), ?_, ?_⟩
  rotate_left
  · have hE : MeasurableSet {q : Ω₁ × LoopDisk | (S q.1).disk = q.2} :=
      measurableSet_eq_fun (md.comp measurable_fst) measurable_snd
    have c1 : ∀ᵐ q ∂μ.map (fun w => (w, (S w).disk)), (S q.1).disk = q.2 :=
      (ae_map_iff mwd.aemeasurable hE).2 (Eventually.of_forall fun _ => rfl)
    rw [← hf] at c1
    have b2 : ∀ᵐ z ∂unitLaw.prod Λ, (S (f z.1 (z.2 []))).disk = z.1 :=
      q0.quasiMeasurePreserving.ae (ae_of_ae_map (mff.prodMk measurable_fst).aemeasurable c1)
    have mt : AEMeasurable (fun ω => ((S ω).disk, S07.sidePath (S ω).path .left 0)) μ :=
      (md.prodMk ((P165.measurable_sidePath .left).comp (mp.prodMk measurable_const))).aemeasurable
    have q := q1.comp q0
    refine Eq.trans ?_ ht
    have e : (unitLaw.prod Λ).map ((fun ω => ((S ω).disk, S07.sidePath (S ω).path .left 0)) ∘
        ((fun z : LoopDisk × I => f z.1 z.2) ∘ fun z : LoopDisk × (List ℕ → I) => (z.1, z.2 []))) =
        μ.map fun ω => ((S ω).disk, S07.sidePath (S ω).path .left 0) := by
      rw [← AEMeasurable.map_map_of_aemeasurable (by rw [q.map_eq]; exact mt) q.measurable.aemeasurable, q.map_eq]
    refine Eq.trans (Measure.map_congr ?_) e
    filter_upwards [b2] with z hz
    exact Prod.ext hz.symm rfl
  refine ⟨inferInstanceAs (IsProbabilityMeasure (unitLaw.prod Λ)), measurable_fst, mp.comp mpf, fun n => ?_, fun n z => (ms n z).comp mpf, ?_, ?_, ?_⟩
  · exact ((mk n).comp mpf).prodMk (Measurable.of_eval fun a => (measurable_pi_apply _).comp measurable_snd)
  · change (unitLaw.prod Λ).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · -- path and shifts
    set V : Measure (ℕ → List ℕ → I) := Measure.infinitePi fun _ => Λ with hV
    have pS : IsProbabilityMeasure (S07.uniformSplitLaw 1) := by
      have hs : IsProbabilityMeasure ((S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => unitLaw)) := by
        rw [← hl]; exact (Measure.isProbabilityMeasure_map_iff mpk.aemeasurable).2 hμ
      refine ⟨?_⟩
      have h := hs.measure_univ
      rwa [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := Measure.infinitePi fun _ : ℕ => unitLaw), mul_one] at h
    have a1 : MeasurePreserving (Prod.map id graft : LoopDisk × (I × (ℕ → List ℕ → I)) → _)
        (unitLaw.prod (volume.prod V)) (unitLaw.prod Λ) := (MeasurePreserving.id unitLaw).prod (graft_law volume)
    have a2 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : LoopDisk × (I × (ℕ → List ℕ → I)) → _)
        (unitLaw.prod (volume.prod V)) ((unitLaw.prod volume).prod V) :=
      (measurePreserving_prodAssoc unitLaw volume V).symm
    have a3 : MeasurePreserving (Prod.map (fun z : LoopDisk × I => ((S (f z.1 z.2)).path, (S (f z.1 z.2)).kids)) id)
        ((unitLaw.prod volume).prod V) (((S07.uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => unitLaw)).prod V) :=
      ((MeasurePreserving.mk mpk hl).comp q1).prod (MeasurePreserving.id V)
    have a4 := measurePreserving_prodAssoc (S07.uniformSplitLaw 1) (Measure.infinitePi fun _ : ℕ => unitLaw) V
    have a5 := (MeasurePreserving.id (S07.uniformSplitLaw 1)).prod (zip_law unitLaw Λ)
    have a6 := a5.comp (a4.comp (a3.comp a2))
    have mR : Measurable fun z : LoopDisk × (List ℕ → I) =>
        ((S (f z.1 (z.2 []))).path, fun n => ((S (f z.1 (z.2 []))).kids n, fun a => z.2 (n :: a))) :=
      (mp.comp mpf).prodMk (Measurable.of_eval fun n => ((mk n).comp mpf).prodMk
        (Measurable.of_eval fun a => (measurable_pi_apply _).comp measurable_snd))
    change (unitLaw.prod Λ).map (fun z : LoopDisk × (List ℕ → I) =>
        ((S (f z.1 (z.2 []))).path, fun n => ((S (f z.1 (z.2 []))).kids n, fun a => z.2 (n :: a)))) = _
    refine (congrArg (Measure.map _) a1.map_eq.symm).trans ?_
    rw [Measure.map_map mR a1.measurable]
    exact a6.map_eq
  · -- regular steps
    have b1 : ∀ᵐ z ∂unitLaw.prod Λ, StepGeometry (S (f z.1 (z.2 []))) := (q1.comp q0).quasiMeasurePreserving.ae hg
    have b2 : ∀ᵐ z ∂unitLaw.prod Λ, (S (f z.1 (z.2 []))).disk = z.1 := by
      have hE : MeasurableSet {q : Ω₁ × LoopDisk | (S q.1).disk = q.2} :=
        measurableSet_eq_fun (md.comp measurable_fst) measurable_snd
      have c1 : ∀ᵐ q ∂μ.map (fun w => (w, (S w).disk)), (S q.1).disk = q.2 :=
        (ae_map_iff mwd.aemeasurable hE).2 (Eventually.of_forall fun _ => rfl)
      rw [← hf] at c1
      exact q0.quasiMeasurePreserving.ae (ae_of_ae_map (mff.prodMk measurable_fst).aemeasurable c1)
    filter_upwards [b1, b2] with z c1 c2
    have e : (grow S f (unitLaw.prod Λ)).step z = S (f z.1 (z.2 [])) := step_eta _ c2
    rw [e]; exact c1

end CriticalFK.P485

#print axioms CriticalFK.P485.TreeExists_of
