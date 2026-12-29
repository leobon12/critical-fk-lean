import CriticalFK.P229Code
import CriticalFK.P229Slot
import CriticalFK.P229Mix
import CriticalFK.P39Trace
import CriticalFK.P131Finite
import CriticalFK.P200Field
import CriticalFK.P156Readout
import CriticalFK.S07StatementsContinuations

/-! P229: one event of full measure for the disk of perimeter one with a sampled source, a
uniform split and an independent branch. From P5.7, node [] of the tree law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S07

/-- What is transferred to the callers; `Φ` is any property of the length path. -/
structure Fine (Φ : CornerPath → Prop) (p : CutSample) : Prop where
  good : P230.Good p.1 p.2
  path : Φ (branchPath (cutReadout 2 p))
  matched : MatchedJumps (cutReadout 2 p)

abbrev TreeSample := RecursiveInput × ST3.LoopCollection

/-- The cut sample at the root of the tree. -/
def rootSample (w : TreeSample) : CutSample :=
  (freshMarked w.1.1 (w.1.2.2 []),
    (signedExploration 0 w.1.1.2 (freshMarked w.1.1 (w.1.2.2 [])).2 w.1.2.1).geometry)

theorem jumpBranch_root (w : TreeSample) : jumpBranch 0 w [] = cutReadout 2 (rootSample w) := rfl

theorem measurable_fresh : Measurable fun q : S05.D × ℝ => freshMarked q.1 q.2 :=
  measurable_fst.prodMk (P91.measurable_label.comp
    (measurable_fst.fst.snd.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)))

theorem measurable_fibre : Measurable fun q : S05.MarkedD × Fld dWin =>
    (signedExploration 0 q.1.1.2 q.1.2 q.2).geometry :=
  measurable_geometry.comp (measurable_family.comp (measurable_const.prodMk
    (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))))

theorem measurable_rootMarks : Measurable fun w : TreeSample => freshMarked w.1.1 (w.1.2.2 []) :=
  measurable_fresh.comp (measurable_fst.fst.prodMk
    ((measurable_pi_apply []).comp measurable_fst.snd.snd))

theorem measurable_rootSample : Measurable rootSample :=
  measurable_rootMarks.prodMk (measurable_fibre.comp
    (measurable_rootMarks.prodMk measurable_fst.snd.fst))

/-- Independent fibres. -/
theorem map_fibre {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {σ : Measure α} {μ : Measure β} {ν : Measure γ} [SFinite σ] [SFinite μ] [SFinite ν]
    {F : α × β → γ} (hF : Measurable F) (h : ∀ᵐ a ∂σ, μ.map (fun b => F (a, b)) = ν) :
    (σ.prod μ).map (fun q => (q.1, F q)) = σ.prod ν := by
  have hm : Measurable fun q : α × β => (q.1, F q) := measurable_fst.prodMk hF
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), Measure.prod_apply hS]
  refine lintegral_congr_ae (h.mono fun a ha => ?_)
  show μ _ = ν _
  rw [← ha]
  exact (Measure.map_apply (hF.comp measurable_prodMk_left) (measurable_prodMk_left hS)).symm

/-- The marked parent with a uniform split. -/
def splitParent : Measure S05.MarkedD :=
  ((S05.K 2 1).prod (volume.restrict (Ioo (0 : ℝ) 1))).map fun q => freshMarked q.1 q.2

theorem K_one (h : S04.L4_4_limit) : IsProbabilityMeasure (S05.K 2 1) :=
  P101.K_prob h (Or.inr rfl) one_pos

instance unit_prob : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩

theorem splitParent_marks (h : S04.L4_4_limit) : ∀ᵐ d ∂splitParent, P112.Marks d := by
  have := K_one h
  have hS : MeasurableSet {d : S05.MarkedD | P112.Marks d} :=
    (P91.measurableSet_circle.preimage measurable_fst.snd).inter
      ((P91.measurableSet_circle.preimage measurable_snd).inter
        (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl)
  refine (ae_map_iff measurable_fresh.aemeasurable hS).2 ?_
  refine (Measure.ae_prod_iff_ae_ae (measurable_fresh hS)).2 ?_
  refine (Measure.ae_ae_comm (p := fun d t => P112.Marks (freshMarked d t)) (measurable_fresh hS)).2 ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
  have hz : ((1 * t, 1 * (1 - t)) : ℝ × ℝ) ∈ F04.positiveQuadrant :=
    ⟨by simpa using ht.1, by simpa using ht.2⟩
  have h1 := P228.ae_parent h hz
  have e : S05.J 2 (1 * t, 1 * (1 - t)) = (S05.K 2 1).map (fun d => freshMarked d t) := by
    have h3 : S05.total (1 * t, 1 * (1 - t)) = 1 := by unfold S05.total; ring
    show S04.prescribedTargetLaw 2 (S05.total (1 * t, 1 * (1 - t)))
      (1 * t / S05.total (1 * t, 1 * (1 - t))) = _
    rw [h3, div_one, one_mul]
    rfl
  rw [e] at h1
  exact (ae_of_ae_map (measurable_fresh.comp
    (measurable_id.prodMk measurable_const)).aemeasurable h1).mono fun d hd => hd.marks

/-- **The law of the root sample.** -/
theorem root_law (h44 : S04.L4_4_limit) (hE : GeometryLaw)
    {Q : Measure TreeSample} (hQ : Q.map Prod.fst = recursiveInputLaw 1 0) :
    Q.map rootSample = splitParent.prod (S44.critLaw) := by
  have := K_one h44
  have hg := P231.gff_prob 0
  have := P230.branchLaw_sfinite
  have hT : IsProbabilityMeasure freshTreeUniforms := by unfold freshTreeUniforms; infer_instance
  have hs : IsProbabilityMeasure splitParent :=
    (Measure.isProbabilityMeasure_map_iff measurable_fresh.aemeasurable).2 inferInstance
  let F : S05.MarkedD × Fld dWin → S05.Geometry := fun q =>
    (signedExploration 0 q.1.1.2 q.1.2 q.2).geometry
  let A : RecursiveInput → S05.MarkedD × Fld dWin := fun x => (freshMarked x.1 (x.2.2 []), x.2.1)
  have hA : Measurable A := (measurable_fresh.comp (measurable_fst.prodMk
    ((measurable_pi_apply []).comp measurable_snd.snd))).prodMk measurable_snd.fst
  have e1 : (recursiveInputLaw 1 0).map A = splitParent.prod (gffLaw dWin (fun _ => 0)) := by
    have hev : freshTreeUniforms.map (fun u => u []) = volume.restrict (Ioo (0 : ℝ) 1) :=
      Measure.infinitePi_map_eval _ _
    -- (disk, field, split) ↦ ((disk, split), field)
    let e : S05.D × (Fld dWin × ℝ) → (S05.D × ℝ) × Fld dWin := fun x => ((x.1, x.2.2), x.2.1)
    have he : Measurable e :=
      (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
    have h1 : ((S05.K 2 1).prod ((gffLaw dWin (fun _ => 0)).prod
        (volume.restrict (Ioo (0 : ℝ) 1)))).map e =
        ((S05.K 2 1).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod (gffLaw dWin (fun _ => 0)) := by
      symm
      refine Measure.prod_eq_generateFrom generateFrom_prod
        MeasurableSpace.generateFrom_measurableSet isPiSystem_prod
        MeasurableSpace.isPiSystem_measurableSet
        ⟨fun _ => univ, fun _ => ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, univ_prod_univ⟩,
          fun _ => measure_lt_top _ _, iUnion_const _⟩
        ⟨fun _ => univ, fun _ => MeasurableSet.univ, fun _ => measure_lt_top _ _, iUnion_const _⟩ ?_
      rintro _ ⟨B, hB, C, hC, rfl⟩ D hD
      have hB' : MeasurableSet B := hB
      have hC' : MeasurableSet C := hC
      have hD' : MeasurableSet D := hD
      rw [Measure.map_apply he ((hB'.prod hC').prod hD')]
      have : e ⁻¹' ((B ×ˢ C) ×ˢ D) = B ×ˢ (D ×ˢ C) := by
        ext x; simp only [e, mem_preimage, mem_prod]; tauto
      rw [this, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      ring
    have h2 : (recursiveInputLaw 1 0).map (fun x => (x.1, (x.2.1, x.2.2 []))) =
        (S05.K 2 1).prod ((gffLaw dWin (fun _ => 0)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      have h3 := Measure.map_prod_map (gffLaw dWin (fun _ => 0)) freshTreeUniforms measurable_id
        (measurable_pi_apply ([] : Node))
      have h4 := Measure.map_prod_map (S05.K 2 1)
        ((gffLaw dWin (fun _ => 0)).prod freshTreeUniforms) measurable_id
        (measurable_id.prodMap (measurable_pi_apply ([] : Node)))
      rw [Measure.map_id, hev] at h3
      rw [Measure.map_id, ← h3] at h4
      exact h4.symm
    have h5 := Measure.map_prod_map ((S05.K 2 1).prod (volume.restrict (Ioo (0 : ℝ) 1)))
      (gffLaw dWin (fun _ => 0)) measurable_fresh measurable_id
    rw [Measure.map_id] at h5
    unfold splitParent
    rw [h5, ← h1, ← h2, Measure.map_map he (measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((measurable_pi_apply []).comp measurable_snd.snd))),
      Measure.map_map (measurable_fresh.prodMap measurable_id) (he.comp
        (measurable_fst.prodMk (measurable_snd.fst.prodMk
          ((measurable_pi_apply []).comp measurable_snd.snd))))]
    rfl
  have e2 := map_fibre (σ := splitParent) (μ := gffLaw dWin (fun _ => 0)) (ν := S44.critLaw)
    (F := F) measurable_fibre ((splitParent_marks h44).mono fun d hd => hE 0 _ _ hd.1 hd.2.1 hd.2.2)
  rw [← e2, ← e1, ← hQ, Measure.map_map hA measurable_fst,
    Measure.map_map (measurable_fst.prodMk measurable_fibre) (hA.comp measurable_fst)]
  rfl

end CriticalFK.P229
