import CriticalFK.P1949Cost
import CriticalFK.P596Same
import CriticalFK.P1587Data
import CriticalFK.P563Density

/-! P1949: the kernels N of Example 7.2 give, on fresh entries of a disk, the costs a law which depends on the view from the source only.
One reference law for all charts whose block is one disk. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1949
open I01 P1768

theorem fresh_measurable : MeasurableSet Fresh := by
  unfold Fresh
  have h1 : ∀ k : ℕ, Measurable fun e : EntryData => (e.2.1 k).1 := fun k => ((measurable_pi_apply k).comp measurable_snd.fst).fst
  have h3 : Measurable fun e : EntryData => e.2.2 0 [] := (measurable_pi_apply _).comp ((measurable_pi_apply 0).comp measurable_snd.snd)
  have h2 : Measurable bigE := ((measurable_pi_apply 0).comp measurable_fst.fst).min (durN_continuous.measurable.comp h3)
  have : {e : EntryData | (∀ k, (e.2.1 k).1 = true) ∧ 0 < bigE e} = (⋂ k, {e | (e.2.1 k).1 = true}) ∩ {e | 0 < bigE e} := by
    ext e; simp
  rw [this]
  exact (MeasurableSet.iInter fun k => measurableSet_eq_fun (h1 k) measurable_const).inter (measurableSet_lt measurable_const h2)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {b : Fin c.blocks}

/-- **The kernel n of the costs given the entry data is the kernel given the view.** -/
theorem kernel_view {i : ℕ} (h : c.rows[b] = [.terminal i]) {Ψ : DiskReading} (hm : ∀ u, Measurable (Ψ u)) (hΨ : Rootless Ψ)
    {u : ℕ → (ℕ → ℝ) × (ℕ → ℝ)} (hF : ∀ j, F j c b = readerOf Ψ (u j) c b)
    (hR : L7_15_readers) (hf : U7_4_factorization_actual) (h16 : L7_16_actual) (hcomplete : CompletionLimitExists) (hd : L7_15_dense_actual)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hex : IsBlockExtraction p F L) (hc : c.Separable) (bound : ℕ)
    [IsFiniteMeasure (L.reference c b)] {V : Set (ℕ → ℝ≥0∞)} (hV : MeasurableSet V)
    {n : EntryData → ℝ≥0∞} (hn : Measurable n)
    (hN : ∀ B : Set EntryData, MeasurableSet B → limitChartMeasure p c bound {z | entryData c b (L.cut c z) ∈ B ∧ costsOf (L.actual c b z).2 ∈ V} =
      ∫⁻ z in {z | entryData c b (L.cut c z) ∈ B}, n (entryData c b (L.cut c z)) ∂limitChartMeasure p c bound) :
    ∀ᵐ z ∂limitChartMeasure p c bound, entryData c b (L.cut c z) ∈ Fresh →
      n (entryData c b (L.cut c z)) = costKernel (L.reference c b) (seenE (entryData c b (L.cut c z))) V := by
  have hfin := finite_limitChart (c := c) hex bound
  have hs : Measurable (scaleParameter c b) := by
    obtain ⟨R,hR⟩ := hR Ω p F L hex
    exact (hR c hc).1 b
  have he := entry_ae h hm hΨ hF hR hf h16 hcomplete hd h1 h3 hex hc bound
  have hj := fun E hE => cost_joint h hm hΨ hF hR hf h16 hcomplete hex hc bound hV hs (E := E) hE
  set Q := limitChartMeasure p c bound
  let e : Ω × MosaicMarks → EntryData := fun z => entryData c b (L.cut c z)
  have me : Measurable e := (P599.entryData_measurable c b).comp (hex.2.2.2.2.1 c)
  let g : EntryData → ℝ≥0∞ := fun e => costKernel (L.reference c b) (seenE e) V
  have mg : Measurable g := (Kernel.measurable_coe _ hV).comp seenE_measurable
  let μ := (Q.map e).restrict Fresh
  have : IsFiniteMeasure (Q.map e) := Measure.isFiniteMeasure_map _ _
  have key : n =ᵐ[μ] g := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hn mg fun B hB _ => ?_
    have hBF := hB.inter fresh_measurable
    have pull : ∀ k : EntryData → ℝ≥0∞, Measurable k → ∫⁻ x in B, k x ∂μ = ∫⁻ z in {z | e z ∈ B ∩ Fresh}, k (e z) ∂Q := fun k hk => by
      simp only [μ]
      rw [Measure.restrict_restrict hB, setLIntegral_map hBF hk me]
      rfl
    rw [pull n hn, pull g mg, ← hN _ hBF]
    let E : Set ((ℕ → EntryMode) × Seen × ℝ) := {q | (∀ k, (q.1 k).1 = true) ∧ build q ∈ B}
    have hE : MeasurableSet E := by
      have : E = (⋂ k, {q | (q.1 k).1 = true}) ∩ build ⁻¹' B := by ext q; simp [E]
      rw [this]
      exact (MeasurableSet.iInter fun k => measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst).fst measurable_const).inter (build_measurable hB)
    have hk := hj E hE
    have same : ∀ᵐ z ∂Q, (e z ∈ B ∩ Fresh ↔ blockAt L c b z ∈ Pos ∧ ((L.cut c z).2.1 (some b),seenX (blockAt L c b z),srcX (blockAt L c b z)) ∈ E) ∧
        (e z ∈ B ∩ Fresh → g (e z) = costKernel (L.reference c b) (seenX (blockAt L c b z)) V) := by
      filter_upwards [he] with z hz
      have hmode : (∀ k, ((e z).2.1 k).1 = true) ↔ ∀ k, ((L.cut c z).2.1 (some b) k).1 = true :=
        forall_congr' fun k => by
          change (normalMode _).1 = true ↔ _
          rw [normal_fst]
      constructor
      · constructor
        · rintro ⟨x1,x2,x3⟩
          have hz1 := hz (hmode.1 x2)
          have x4 := hz1.1.1 x3
          have hz' := hz1.2 x4
          refine ⟨x4,hmode.1 x2,?_⟩
          have : e z = _ := hz'.2.2
          change build _ ∈ B
          rw [← this]; exact x1
        · rintro ⟨x3,x2,x1⟩
          have hz1 := hz x2
          have hz' := hz1.2 x3
          have : e z = _ := hz'.2.2
          refine ⟨?_,hmode.2 x2,hz1.1.2 x3⟩
          rw [this]; exact x1
      · rintro ⟨-,x2,x3⟩
        exact congrArg (fun s => costKernel (L.reference c b) s V) ((hz (hmode.1 x2)).2 ((hz (hmode.1 x2)).1.1 x3)).1
    have e1 : Q {z | e z ∈ B ∩ Fresh ∧ costsOf (L.actual c b z).2 ∈ V} = Q {z | blockAt L c b z ∈ Pos ∧ costsOf (L.actual c b z).2 ∈ V ∧
        ((L.cut c z).2.1 (some b),seenX (blockAt L c b z),srcX (blockAt L c b z)) ∈ E} := by
      refine measure_congr ?_
      filter_upwards [same] with z hz
      refine propext ?_
      rw [hz.1]
      exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
    refine e1.trans (hk.trans ?_)
    have e2 : ({z | blockAt L c b z ∈ Pos ∧ ((L.cut c z).2.1 (some b),seenX (blockAt L c b z),srcX (blockAt L c b z)) ∈ E} : Set _) =ᵐ[Q]
        {z | e z ∈ B ∩ Fresh} := by
      filter_upwards [same] with z hz
      exact propext hz.1.symm
    rw [Measure.restrict_congr_set e2]
    refine setLIntegral_congr_fun_ae (me hBF) ?_
    filter_upwards [same] with z hz hzz
    exact (hz.2 hzz).symm
  have h4 := (ae_restrict_iff' fresh_measurable).1 key
  exact ae_of_ae_map me.aemeasurable h4

/-- Charts whose block is one disk have the same reference laws. -/
theorem pair_same {c' : FiniteChartCode} {b' : Fin c'.blocks} {i i' : ℕ} (h : c.rows[b] = [.terminal i]) (h' : c'.rows[b'] = [.terminal i'])
    (hL : blockLattice c b = ⊤) (hL' : blockLattice c' b' = ⊤) (Ψ : DiskReading) (u : (ℕ → ℝ) × (ℕ → ℝ)) (P : ℝ) :
    referencePairLaw c b P (readerOf Ψ u c b) = referencePairLaw c' b' P (readerOf Ψ u c' b') := by
  have e1 : (compiledLayout c b).sweeps.length = (compiledLayout c' b').sweeps.length := by
    rw [P1587.sweeps_nil h, P1587.sweeps_nil h']
  have e2 : (compiledLayout c b).chunks.length = (compiledLayout c' b').chunks.length := by
    rw [P1587.chunks_nil h, P1587.chunks_nil h']; rfl
  have e3 : (compiledLayout c b).terminals.length = (compiledLayout c' b').terminals.length := by
    rw [P1587.terminals_one h, P1587.terminals_one h']; rfl
  have e4 : c.dim b = c'.dim b' := (P1587.dim_one h).trans (P1587.dim_one h').symm
  have hr : HEq (chartReferenceRecipe c b) (chartReferenceRecipe c' b') := by
    refine P1587.recipe_heq e4 e1 e2 e3 (fun o j => ?_) (P1587.bias_one h) (P1587.bias_one h') (P1587.fiber_univ h hL) (P1587.fiber_univ h' hL')
    rw [P1587.degree_one h, P1587.degree_one h']
    rfl
  have hq : ∀ {s k d t s' k' d' t' : ℕ}, s = s' → k = k' → d = d' → t = t' →
      HEq (fun z : P596.GAtom s k d t × BlockSeeds => Ψ u ((P596.gDiskAt z.1 0).1,z.2 0))
        (fun z : P596.GAtom s' k' d' t' × BlockSeeds => Ψ u ((P596.gDiskAt z.1 0).1,z.2 0)) := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  rw [P596.pairLaw_generic, P596.pairLaw_generic]
  exact P596.gPair_congr e1 e2 e4 e3 hr (hq e1 e2 e4 e3) P

end CriticalFK.P1949
