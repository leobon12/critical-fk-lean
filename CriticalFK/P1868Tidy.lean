import CriticalFK.K13Law
import CriticalFK.K13Sample
import CriticalFK.P192Push

/-! P1868: **every exploration can be made tidy**. `K13.IsExploration` says nothing about the charts of the callers of kind 1 (cells of half a layer), but the
comparisons `P598.SameLocal`, `P1602.SliceAlike` and the length `P1759.rimLength` speak of all callers. In a TIDY exploration such a
caller has the constant chart at the pole: its source and targets are the pole, its boundary length is 0. The kind is a function of the number.
The old chart is kept as a code in the area entry, so the change is a measurable embedding and nothing about non-measurable events is needed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1868
open K13

/-- The numbers of the callers of kind 1: odd addresses. -/
def Half (n : ℕ) : Prop := (S11.callerIndex n).2.2 ≠ [] ∧ ¬Even (S11.callerIndex n).2.2.length

theorem kind_half (d : S11.DepthReader) (b : S11.ComparisonBase) (s n : ℕ) : (S11.slotCaller d b s n).kind = 1 ↔ Half n := by
  unfold S11.slotCaller S11.callerFrom Half
  simp only
  by_cases h : (S11.callerIndex n).2.2 = []
  · simp [h]
  · by_cases h2 : Even (S11.callerIndex n).2.2.length <;> simp [h, h2]

/-- The constant chart at the pole. -/
def blank : C(S07.ClosedDisk, Sph) := ContinuousMap.const _ pole

/-- The charts of the callers of kind 1 are blank. -/
def TidyBase (d : Base) : Prop := ∀ n, Half n → (d.2.2.2 n).chart = blank ∧ (d.2.2.2 n).disk.2.2 = 0

/-! The change of the data. -/

theorem code_exists : ∃ f : S11.QuantumChart → ℝ, MeasurableEmbedding f := by
  have := P227.quantum_standard
  exact exists_measurableEmbedding_real _
def code : S11.QuantumChart → ℝ := code_exists.choose
theorem code_emb : MeasurableEmbedding code := code_exists.choose_spec

/-- The blank chart which remembers the old one. -/
def wipe (Q : S11.QuantumChart) : S11.QuantumChart := ⟨(0,(⟨Measure.dirac (code Q : ℂ),inferInstance⟩,0)),blank⟩

theorem wipe_measurable : Measurable wipe := by
  refine measurable_comap_iff.2 ((measurable_const.prodMk (Measurable.prodMk ?_ measurable_const)).prodMk measurable_const)
  exact Measurable.subtype_mk (Measure.measurable_dirac.comp (Complex.measurable_ofReal.comp code_emb.measurable))

theorem wipe_injective : Function.Injective wipe := fun P Q h => by
  have h1 := congrArg (fun R : S11.QuantumChart => ((R.disk.2.1 : FiniteMeasure ℂ) : Measure ℂ)) h
  have h2 : (code P : ℂ) = code Q := by
    by_contra hn
    have h3 := congrArg (fun m : Measure ℂ => m {(code P : ℂ)}) h1
    simp [wipe, Ne.symm hn] at h3
  exact code_emb.injective (Complex.ofReal_injective h2)

def tidyChart (n : ℕ) (Q : S11.QuantumChart) : S11.QuantumChart := if Half n then wipe Q else Q
def tidyBase (d : Base) : Base := (d.1,d.2.1,d.2.2.1,fun n => tidyChart n (d.2.2.2 n))
def tidyEnds (e : ℕ → S11.CallerEndpoints) : ℕ → S11.CallerEndpoints := fun n => if Half n then (0,fun _ => 0) else e n
def tidy (D : Data) : Data := ((tidyBase D.1.1,tidyEnds D.1.2),D.2)

theorem tidyChart_measurable (n : ℕ) : Measurable (tidyChart n) := by
  unfold tidyChart; split_ifs
  · exact wipe_measurable
  · exact measurable_id

theorem tidyChart_injective (n : ℕ) : Function.Injective (tidyChart n) := by
  unfold tidyChart; split_ifs
  · exact wipe_injective
  · exact fun _ _ h => h

theorem tidyBase_measurable : Measurable tidyBase :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
    (measurable_pi_iff.2 fun n => (tidyChart_measurable n).comp ((measurable_pi_apply n).comp measurable_snd.snd.snd))))

theorem tidyEnds_measurable : Measurable tidyEnds := measurable_pi_iff.2 fun n => by
  unfold tidyEnds; split_ifs
  · exact measurable_const
  · exact measurable_pi_apply n

theorem tidy_measurable : Measurable tidy :=
  ((tidyBase_measurable.comp measurable_fst.fst).prodMk (tidyEnds_measurable.comp measurable_fst.snd)).prodMk measurable_snd

instance base_std : StandardBorelSpace Base := by
  have h1 := P227.quantum_standard
  have h2 := P206.auxiliary_standardBorel
  have h3 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  infer_instance

theorem tidyBase_emb : MeasurableEmbedding tidyBase := by
  refine tidyBase_measurable.measurableEmbedding fun d e h => ?_
  have h1 : d.1 = e.1 := congrArg (·.1) h
  have h2 : d.2.1 = e.2.1 := congrArg (·.2.1) h
  have h3 : d.2.2.1 = e.2.2.1 := congrArg (·.2.2.1) h
  have h4 : d.2.2.2 = e.2.2.2 := funext fun n => tidyChart_injective n (congrFun (congrArg (·.2.2.2) h) n)
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

theorem tidyBase_tidy (d : Base) : TidyBase (tidyBase d) := fun n hn => by
  change (tidyChart n _).chart = _ ∧ (tidyChart n _).disk.2.2 = 0
  unfold tidyChart; rw [ite_eq_left hn]; exact ⟨rfl,rfl⟩

/-- The same change for a comparison with countably many copies. -/
def tidyAll (b : S11.ComparisonBase) : S11.ComparisonBase := ⟨b.scalar,b.liouville,b.roots,fun s n => tidyChart n (b.quantum s n)⟩

theorem tidyAll_emb : MeasurableEmbedding tidyAll := by
  have := P227.base_standard
  refine Measurable.measurableEmbedding ?_ fun b c h => ?_
  · refine measurable_comap_iff.2 ?_
    have h : Measurable fun b : S11.ComparisonBase => (b.scalar,b.liouville,b.roots,b.quantum) := comap_measurable _
    exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk (measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun n =>
      (tidyChart_measurable n).comp ((measurable_pi_apply n).comp ((measurable_pi_apply s).comp h.snd.snd.snd)))))
  · obtain ⟨b1,b2,b3,b4⟩ := b
    obtain ⟨c1,c2,c3,c4⟩ := c
    have h1 : b1 = c1 := congrArg (·.scalar) h
    have h2 : b2 = c2 := congrArg (·.liouville) h
    have h3 : b3 = c3 := congrArg (·.roots) h
    have h4 : b4 = c4 := funext fun s => funext fun n =>
      tidyChart_injective n (congrFun (congrFun (congrArg (·.quantum) h) s) n)
    rw [h1, h2, h3, h4]

theorem birth_tidy {P : Measure S11.ComparisonBase} {n : ℕ} (h : BirthMarginal P n) : BirthMarginal (P.map tidyAll) n := by
  have hT := tidyAll_emb
  by_cases hn : Half n
  · have h0 : {b : S11.ComparisonBase | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1} = ∅ := by
      ext b; simp [(kind_half depth b 0 n).2 hn]
    unfold BirthMarginal
    rw [h0, Measure.restrict_empty]
    simp only [Measure.map_zero, Measure.bind_zero_left]
    exact ⟨aemeasurable_zero_measure,aemeasurable_zero_measure,.rfl,.rfl⟩
  · obtain ⟨h1,h2,h3,h4⟩ := h
    let S : Set S11.ComparisonBase := {b | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1}
    have hS : (P.map tidyAll).restrict S = (P.restrict S).map tidyAll := hT.restrict_map P S
    have e0 : ∀ b, (tidyAll b).quantum 0 n = b.quantum 0 n := fun b => ite_eq_right hn
    have e1 : ∀ b, S11.callerMetadata depth (tidyAll b) 0 n = S11.callerMetadata depth b 0 n := fun b => by
      unfold S11.callerMetadata; rw [e0]; rfl
    have e2 : ∀ b, S11.unitScalar depth (tidyAll b) 0 n = S11.unitScalar depth b 0 n := fun b => by
      unfold S11.unitScalar; rw [e0]; rfl
    have hq : Measurable fun b : S11.ComparisonBase => b.quantum 0 n := P227.measurable_quantum 0 n
    have hqd : Measurable fun b : S11.ComparisonBase => (b.quantum 0 n).disk := P231.measurable_disk.comp hq
    have a1 : AEMeasurable (fun b => S11.callerMetadata depth b 0 n) ((P.restrict S).map tidyAll) :=
      hT.aemeasurable_map_iff.2 (h1.congr (ae_of_all _ fun b => (e1 b).symm))
    have a2 : AEMeasurable (fun b => S11.unitScalar depth b 0 n) ((P.restrict S).map tidyAll) :=
      hT.aemeasurable_map_iff.2 (h2.congr (ae_of_all _ fun b => (e2 b).symm))
    have push {Z : Type} [MeasurableSpace Z] {f : S11.ComparisonBase → Z} (hf : AEMeasurable f ((P.restrict S).map tidyAll))
        (e : ∀ b, f (tidyAll b) = f b) : ((P.restrict S).map tidyAll).map f = (P.restrict S).map f := by
      rw [AEMeasurable.map_map_of_aemeasurable hf hT.measurable.aemeasurable]
      exact congrArg (fun g => (P.restrict S).map g) (funext e)
    unfold BirthMarginal
    simp only
    rw [show (P.map tidyAll).restrict {b | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1} = _ from hS]
    refine ⟨a1,a2,?_,?_⟩
    · rw [push (a1.prodMk hqd.aemeasurable) (fun b => by rw [e1, e0]), push a1 e1]
      exact h3
    · rw [push ((a1.prodMk hq.aemeasurable).prodMk a2) (fun b => by rw [e1, e0, e2]), push (a1.prodMk hq.aemeasurable) (fun b => by rw [e1, e0])]
      exact h4

end CriticalFK.P1868
