import CriticalFK.P593Sight
import CriticalFK.I01TopActual7

/-! P593: Theorem 7.17 with normalised labels for the maps of random size. The record of `S13` is taken with the
normalised modes as entries and with the map h b as projection of block b; the raw continuations are restored from the raw modes. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P593
open I01

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {R : ChartReaders}
  {c : FiniteChartCode} {h : Fin c.blocks → Sight → TreeArray}

omit [MeasurableSpace Ω] in
theorem entry_record' (s : ChartCut c) (b : Fin c.blocks) : (outsideOf c s).2.1 b = s.2.1 (some b) := by simp [outsideOf]

/-- The raw trees of one block are recovered from the raw modes and the normalised trees. -/
def Restores (p : PrimaryData Ω) (L : BlockLimits Ω) (c : FiniteChartCode) (k : Fin c.blocks → ModeArray × TreeArray → TreeArray) : Prop :=
  (∀ b, Measurable (k b)) ∧ ∀ b, ∀ᵐ z ∂allChartMeasure p c,
    k b ((L.cut c z).2.1 (some b),normalTrees ((L.cut c z).2.1 (some b)) ((L.cut c z).2.2 (some b))) = (L.cut c z).2.2 (some b)

def normalExperiment (p : PrimaryData Ω) (L : BlockLimits Ω) (R : ChartReaders) (c : FiniteChartCode) (h : Fin c.blocks → Sight → TreeArray)
    (k : Fin c.blocks → ModeArray × TreeArray → TreeArray) (bound : ℕ) :
    S13.ChartExperiment c.blocks OutsideData ChartInput BlockParameter BlockPayload ModeArray TreeArray where
  reference := L.reference c
  actual := chartActual p L c bound
  parameter b x := scaleParameter c b x.1
  entry b x := normalModes (x.2.1 b)
  project := h
  treeChart z := R.reconstruct c (z.1,fun b => k b (z.1.2.1 b,h b (z.2 b,normalModes (z.1.2.1 b))))
  reconstruct z := R.reconstruct c (z.1,fun b => k b (z.1.2.1 b,z.2 b))
  read y := ((R.read c y).1,fun b => normalTrees ((R.read c y).1.2.1 b) ((R.read c y).2 b))

variable {k : Fin c.blocks → ModeArray × TreeArray → TreeArray} {bound : ℕ}

theorem normal_data (hx : IsBlockExtraction p F L) (hR : IsChartReaders p L R) (hc : c.Separable) (hh : ∀ b, Measurable (h b))
    (hk : ∀ b, Measurable (k b)) : S13.U7_4_data (normalExperiment p L R c h k bound) := by
  obtain ⟨h1, -, h3, h4, -⟩ := hR c hc
  have e0 : ∀ b : ℕ, Measurable fun x : OutsideData => x.2.1 b := fun b => (measurable_pi_apply b).comp measurable_snd.fst
  have he : ∀ b, Measurable ((normalExperiment p L R c h k bound).entry b) := fun b => normalModes_measurable.comp (e0 b.val)
  refine ⟨⟨fun b => ?_, fun b => (h1 b).comp measurable_fst, he, hh, ?_⟩, ?_, ?_⟩
  · have := (hx.2.2.1 c b).1
    exact (inferInstance : IsFiniteMeasure (L.reference c b))
  · refine h4.fst.prodMk (measurable_pi_iff.2 fun b => ?_)
    exact normalTrees_measurable.comp (((e0 b.val).comp h4.fst).prodMk ((measurable_pi_apply b).comp h4.snd))
  · refine h3.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun b => (hk b).comp (((e0 b.val).comp measurable_fst).prodMk ?_)))
    exact (hh b).comp (((measurable_pi_apply b).comp measurable_snd).prodMk ((he b).comp measurable_fst))
  · exact h3.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun b =>
      (hk b).comp (((e0 b.val).comp measurable_fst).prodMk ((measurable_pi_apply b).comp measurable_snd))))

/-- On the actual charts the record reads the actual tree and the normalised parts. -/
theorem normal_record (hR : IsChartReaders p L R) (hc : c.Separable) (hk : Restores p L c k)
    (hf : ∀ b : Fin c.blocks, ∀ᵐ z ∂allChartMeasure p c,
      h b ((L.actual c b z).2,normalModes ((L.cut c z).2.1 (some b))) = normalTrees ((L.cut c z).2.1 (some b)) ((L.cut c z).2.2 (some b))) :
    ∀ᵐ z ∂limitChartMeasure p c bound,
      (normalExperiment p L R c h k bound).treeChart (chartRecord L c z) = ((p.limit z.1).tree,(L.cut c z).1) ∧
      (normalExperiment p L R c h k bound).read ((p.limit z.1).tree,(L.cut c z).1) =
        (normalExperiment p L R c h k bound).observable (chartRecord L c z) := by
  have h1 := (ae_allCharts p c _).1 (ae_all_iff.2 hk.2) bound
  have h2 := (ae_allCharts p c _).1 (ae_all_iff.2 hf) bound
  filter_upwards [(hR c hc).2.2.2.2 bound, h1, h2] with z hz k1 k2
  obtain ⟨-, -, z3, z4⟩ := hz
  have e : (fun b : Fin c.blocks => h b ((L.actual c b z).2,normalModes ((outsideOf c (L.cut c z)).2.1 b))) =
      fun b => normalTrees ((L.cut c z).2.1 (some b)) ((L.cut c z).2.2 (some b)) := by
    funext b
    rw [entry_record]
    exact k2 b
  constructor
  · change R.reconstruct c (outsideOf c (L.cut c z),fun b => k b ((outsideOf c (L.cut c z)).2.1 b,
      h b ((L.actual c b z).2,normalModes ((outsideOf c (L.cut c z)).2.1 b)))) = _
    have e' : (fun b : Fin c.blocks => k b ((outsideOf c (L.cut c z)).2.1 b,
        h b ((L.actual c b z).2,normalModes ((outsideOf c (L.cut c z)).2.1 b)))) = fun b => (L.cut c z).2.2 (some b) := by
      funext b
      rw [congrFun e b, entry_record]
      exact k1 b
    rw [e']
    exact z3
  · change ((R.read c ((p.limit z.1).tree,(L.cut c z).1)).1,fun b : Fin c.blocks =>
      normalTrees ((R.read c ((p.limit z.1).tree,(L.cut c z).1)).1.2.1 b) ((R.read c ((p.limit z.1).tree,(L.cut c z).1)).2 b)) =
      (outsideOf c (L.cut c z),fun b : Fin c.blocks => h b ((L.actual c b z).2,normalModes ((outsideOf c (L.cut c z)).2.1 b)))
    rw [e, z4]
    refine Prod.ext rfl (funext fun b => ?_)
    change normalTrees ((outsideOf c (L.cut c z)).2.1 b) _ = _
    rw [entry_record]

theorem same_prior (D D' : S13.ChartExperiment c.blocks OutsideData ChartInput BlockParameter BlockPayload ModeArray TreeArray)
    (h1 : D.reference = D'.reference) (h2 : D.parameter = D'.parameter) (hb : D.BorelData) (hb' : D'.BorelData) : D.prior = D'.prior := by
  obtain ⟨r, a, q, e, g, t, w, v⟩ := D
  obtain ⟨r', a', q', e', g', t', w', v'⟩ := D'
  obtain rfl : r = r' := h1
  obtain rfl : q = q' := h2
  unfold S13.ChartExperiment.prior
  rw [dite_eq_left hb, dite_eq_left hb']

/-- **Theorem 7.17 with normalised labels.** -/
theorem normal_rule (hx : IsBlockExtraction p F L) (hR : IsChartReaders p L R) (hc : c.Separable) (hh : ∀ b, Measurable (h b))
    (hk : Restores p L c k) (hff : I01.U7_4_factorization_actual)
    (hf : ∀ b : Fin c.blocks, ∀ᵐ z ∂allChartMeasure p c,
      h b ((L.actual c b z).2,normalModes ((L.cut c z).2.1 (some b))) = normalTrees ((L.cut c z).2.1 (some b)) ((L.cut c z).2.2 (some b))) :
    treeChartLaw p L c bound = (treeChartLaw p L c bound).fst ⊗ₘ (normalExperiment p L R c h k bound).productKernel := by
  have hd : S13.U7_4_data (normalExperiment p L R c h k bound) := normal_data hx hR hc hh hk.1
  have hrec := normal_record (bound := bound) hR hc hk hf
  have hobs : Measurable (normalExperiment p L R c h k bound).observable :=
    measurable_fst.prodMk (F08.measurable_readings _ hd.1.2.2.2.1 _ hd.1.2.2.1)
  have key : ∀ᵐ z ∂(normalExperiment p L R c h k bound).actual, (normalExperiment p L R c h k bound).read
      ((normalExperiment p L R c h k bound).treeChart z) = (normalExperiment p L R c h k bound).observable z := by
    refine (ae_map_iff (measurable_chartRecord hx).aemeasurable (measurableSet_eq_fun (hd.1.2.2.2.2.comp hd.2.1) hobs)).2 ?_
    filter_upwards [hrec] with z hz
    change (normalExperiment p L R c h k bound).read ((normalExperiment p L R c h k bound).treeChart (chartRecord L c z)) =
      (normalExperiment p L R c h k bound).observable (chartRecord L c z)
    rw [hz.1, hz.2]
  have hfin : IsFiniteMeasure (normalExperiment p L R c h k bound).actual := finite_chartActual (R := R) (c := c) hx bound
  have hrt : ∀ᵐ z ∂(normalExperiment p L R c h k bound).actual, (normalExperiment p L R c h k bound).treeChart z =
      (normalExperiment p L R c h k bound).reconstruct ((normalExperiment p L R c h k bound).observable z) := .of_forall fun _ => rfl
  have hfac : S13.U7_4_factorization (normalExperiment p L R c h k bound) := by
    have h1 := hff Ω p F L hx R hR c hc bound
    have h2 := same_prior (chartExperiment p L R c bound) (normalExperiment p L R c h k bound) rfl rfl (data_of hx hR hc bound).1 hd.1
    unfold S13.U7_4_factorization at h1 ⊢
    rw [← h2]
    exact h1
  have h717 := S13.T7_17_of _ hd ⟨hd.1.2.2.2.1, hd.2.2, hrt⟩
    ⟨hd.1.2.2.2.2, key, completedSigma_eq _ hd.1.2.2.2.2 hd.2.2 key (.of_forall fun _ => rfl)⟩ hfac
  have hj : (normalExperiment p L R c h k bound).joint = treeChartLaw p L c bound := by
    change ((limitChartMeasure p c bound).map (chartRecord L c)).map _ = _
    rw [Measure.map_map (hd.2.1.prodMk measurable_snd) (measurable_chartRecord hx)]
    refine Measure.map_congr ?_
    filter_upwards [hrec] with z hz
    exact Prod.ext hz.1 rfl
  have := h717.2
  rwa [hj] at this

/-- The kernel of the record is the product of the kernels N at the entries. -/
theorem normal_kernel (hx : IsBlockExtraction p F L) (hR : IsChartReaders p L R) (hc : c.Separable) (hh : ∀ b, Measurable (h b))
    (hk : ∀ b, Measurable (k b)) {y : ChartInput} {s : ChartCut c}
    (hy : R.read c y = (outsideOf c s,fun b => s.2.2 (some b))) :
    (normalExperiment p L R c h k bound).productKernel y = Measure.pi fun b => blockKernel (h b) (L.reference c b) (entryData c b s) := by
  have hd : S13.U7_4_data (normalExperiment p L R c h k bound) := normal_data hx hR hc hh hk
  rw [S13.ChartExperiment.productKernel_of_borel _ hd.1]
  have := hd.1.1
  rw [Kernel.comap_apply]
  unfold F08.posteriorKernel
  rw [F08.piKernel_apply]
  congr 1
  funext b
  rw [Kernel.comap_apply]
  have hfa : ∀ b, IsFiniteMeasure (L.reference c b) := hd.1.1
  have hfb : IsFiniteMeasure (L.reference c b) := hfa b
  have e1 : blockKernel (h b) (L.reference c b) (entryData c b s) =
      F08.blockPosterior (fun _ : Unit => L.reference c b) (fun _ => h b) (fun _ => hh b) () (toCondition (entryData c b s)) := by
    unfold blockKernel
    rw [dite_eq_left ⟨hh b, hfb⟩]
    rfl
  rw [e1]
  have e2 : (normalExperiment p L R c h k bound).read y = (outsideOf c s,fun b : Fin c.blocks => normalTrees (s.2.1 (some b)) (s.2.2 (some b))) := by
    change ((R.read c y).1,fun b : Fin c.blocks => normalTrees ((R.read c y).1.2.1 b) ((R.read c y).2 b)) = _
    rw [hy]
    refine Prod.ext rfl (funext fun b => ?_)
    change normalTrees ((outsideOf c s).2.1 b) _ = _
    rw [entry_record']
  rw [e2]
  have e3 : normalModes ((outsideOf c s).2.1 b) = normalModes (s.2.1 (some b)) := by rw [entry_record']
  change F08.blockPosterior (S := fun _ => BlockParameter) (I := fun _ => ModeArray) (G := fun _ => TreeArray)
    (U := fun _ => BlockPayload) (L.reference c) h hh b ((scaleParameter c b s.1,normalModes ((outsideOf c s).2.1 b)),normalTrees (s.2.1 (some b)) (s.2.2 (some b))) = _
  rw [e3]
  rfl

end
end CriticalFK.P593
