import CriticalFK.P599Repair
import CriticalFK.P589Surface
import CriticalFK.P1600Env
import IGBlueprint.Lib.N25_1RecordMeas

/-! An extraction read on another sample space through a measure preserving map is an extraction. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P599
open I01

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

def pullData (p : PrimaryData Ω) (μ : Measure Ω') (ψ : Ω' → Ω) : PrimaryData Ω' where
  law := μ
  scale := p.scale
  finite j ω := p.finite j (ψ ω)
  limit ω := p.limit (ψ ω)
  placement ω j := p.placement (ψ ω) j

/-- The extraction x read at ψ(ω). -/
def pull (x : RawSurfaceData Ω) (μ : Measure Ω') (ψ : Ω' → Ω) : RawSurfaceData Ω' where
  primary := pullData x.primary μ ψ
  sphere ω := x.sphere (ψ ω)
  height ω := x.height (ψ ω)

theorem surfaceInput_pull (x : RawSurfaceData Ω) (μ : Measure Ω') (ψ : Ω' → Ω) (ω : Ω') :
    surfaceInput (pull x μ ψ) ω = surfaceInput x (ψ ω) := rfl

theorem finiteRead_pull (p : PrimaryData Ω) (μ : Measure Ω') (ψ : Ω' → Ω) (n : ℕ) (ω : Ω') :
    (primaryExperiment (pullData p μ ψ)).finiteRead n ω = (primaryExperiment p).finiteRead n (ψ ω) := by
  funext q
  simp only [primaryExperiment, primaryFiniteRead, pullData]
  cases finiteCaller (p.finite n (ψ ω)) ((Encodable.decode (Nat.unpair q).1).getD []) <;> rfl

theorem cell_pull (p : PrimaryData Ω) (μ : Measure Ω') (ψ : Ω' → Ω) (n : ℕ) (ω : Ω') (a : S12.Address) :
    finitePrimaryCell (pullData p μ ψ) ω n a = finitePrimaryCell p (ψ ω) n a := by
  simp only [finitePrimaryCell, pullData]
  cases finiteCaller (p.finite n (ψ ω)) a <;> rfl

/-- The caller at address a is fresh and has positive perimeter: a function of the birth past. -/
def freshSet (a : S12.Address) :
    Set ((ℕ → Unit ⊕ S12.PrimaryNode) × ℝ × Bool × Option (ℝ × ℝ)) :=
  {t | (a = [] ∨ t.2.2.1 = true ∨ t.2.2.2.elim True fun p => p.2 ≤ p.1) ∧ 0 < t.2.1}

theorem freshSet_measurable (a : S12.Address) : MeasurableSet (freshSet a) := by
  have h : MeasurableSet {v : Option (ℝ × ℝ) | v.elim True fun p => p.2 ≤ p.1} := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
    have h2 : {v : Option (ℝ × ℝ) | v.elim True fun p => p.2 ≤ p.1} =
        {none} ∪ some '' {p : ℝ × ℝ | p.2 ≤ p.1} := by
      ext v; cases v <;> simp
    rw [h2]
    exact Lib.N25_1.measurableSet_option_none.union (Lib.N25_1.measurableSet_option_some_image h1)
  refine MeasurableSet.inter ?_ (measurableSet_lt measurable_const measurable_snd.fst)
  exact (MeasurableSet.const _).union ((measurableSet_eq_fun measurable_snd.snd.fst
    measurable_const).union (measurable_snd.snd.snd h))

def pastRead (p : PrimaryData Ω) (a : S12.Address) (ω : Ω) :
    (ℕ → Unit ⊕ S12.PrimaryNode) × ℝ × Bool × Option (ℝ × ℝ) :=
  (fun j : ℕ => if j < a.length then (p.limit ω).tree (a.take j) else .inl (),
    (p.limit ω).perimeter a, (p.limit ω).positive a,
    (p.limit ω).inherited a |>.map (fun q => (q.left,q.right)))

theorem freshSet_iff (p : PrimaryData Ω) (a : S12.Address) (ω : Ω) :
    pastRead p a ω ∈ freshSet a ↔ S12.FreshBirth (primaryExperiment p) ω a ∧
      0 < (primaryExperiment p).perimeter ω a := by
  refine and_congr (or_congr Iff.rfl (or_congr Iff.rfl ?_)) Iff.rfl
  change (((p.limit ω).inherited a).map fun q => (q.left,q.right)).elim True (fun p => p.2 ≤ p.1) ↔
    S11.inheritedTargets id ((p.limit ω).inherited a) = ∅
  cases (p.limit ω).inherited a with
  | none => simp [S11.inheritedTargets]
  | some q =>
    simp only [Option.map_some, Option.elim_some, S11.inheritedTargets, S11.TargetInterval.carrier, id]
    constructor
    · intro h
      exact eq_empty_of_forall_notMem fun y hy => absurd (hy.1.trans hy.2) (not_lt.2 h)
    · intro h
      by_contra hn
      obtain ⟨y,hy⟩ := exists_between (not_le.1 hn)
      exact (eq_empty_iff_forall_notMem.1 h y) hy

/-- D7.1 on the new sample space. The source rule needs the past to be measurable. -/
theorem pull_D7_1 (p : PrimaryData Ω) {μ : Measure Ω'} {ψ : Ω' → Ω} (hψ : MeasurePreserving ψ μ p.law)
    (hpast : ∀ a, primaryPast p a ≤ ‹MeasurableSpace Ω›)
    (hsrc : Measurable fun ω => (p.limit ω).sources) (h : S12.D7_1 (primaryExperiment p)) :
    S12.D7_1 (primaryExperiment (pullData p μ ψ)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have hp : IsProbabilityMeasure p.law := h1
  have hae := hψ.quasiMeasurePreserving
  refine ⟨(Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).1 (hψ.map_eq ▸ hp),h2.comp hψ.measurable,hae.ae h3,
    fun _ _ => ⟨h2.comp hψ.measurable,rfl⟩,hae.ae h5,?_⟩
  intro a A hA hf B hB
  obtain ⟨V,hV,rfl⟩ := hA
  have hread : Measurable (pastRead p a) := by
    have := hpast a
    rw [primaryPast, ← measurable_iff_comap_le] at this
    exact this
  let A' : Set Ω := pastRead p a ⁻¹' (V ∩ freshSet a)
  have hA' : MeasurableSet[primaryPast p a] A' := ⟨_,hV.inter (freshSet_measurable a),rfl⟩
  have hpos : ∀ ω ∈ A', S12.FreshBirth (primaryExperiment p) ω a ∧
      0 < (primaryExperiment p).perimeter ω a := fun ω hω => (freshSet_iff p a ω).1 hω.2
  have hval := h6 a A' hA' hpos B hB
  have hmA : MeasurableSet A' := hpast a _ hA'
  -- on A' the source is the entry of the pool
  have hsource : A' ∩ {ω | ∃ u ∈ B, (primaryExperiment p).source ω a = some u} =
      A' ∩ {ω | (p.limit ω).sources (Encodable.encode a) ∈ B} := by
    ext ω
    refine and_congr_right fun hω => ?_
    have h7 := hpos ω hω
    have h8 : (primaryExperiment p).source ω a = some ((p.limit ω).sources (Encodable.encode a)) := by
      change (if (p.limit ω).fresh a then S12.sourceFraction _ _ _ else none) = _
      rw [ite_eq_left (show (p.limit ω).fresh a from h7.1), S12.sourceFraction,
        ite_eq_left (show 0 < (p.limit ω).perimeter a from h7.2)]
    change (∃ u ∈ B, (primaryExperiment p).source ω a = some u) ↔ _
    rw [h8]
    simp
  have hmS : MeasurableSet (A' ∩ {ω | ∃ u ∈ B, (primaryExperiment p).source ω a = some u}) := by
    rw [hsource]
    exact hmA.inter (((measurable_pi_apply _).comp hsrc) hB)
  have he : pastRead (pullData p μ ψ) a ⁻¹' V = ψ ⁻¹' A' := by
    ext ω
    exact ⟨fun hω => ⟨hω,(freshSet_iff p a (ψ ω)).2 (hf ω hω)⟩,fun hω => hω.1⟩
  change μ (pastRead (pullData p μ ψ) a ⁻¹' V ∩ {ω | ∃ u ∈ B,
      (primaryExperiment p).source (ψ ω) a = some u}) =
    μ (pastRead (pullData p μ ψ) a ⁻¹' V) * volume (B ∩ Ioo 0 1)
  rw [he, hψ.measure_preimage hmA.nullMeasurableSet]
  change μ (ψ ⁻¹' (A' ∩ {ω | ∃ u ∈ B, (primaryExperiment p).source ω a = some u})) = _
  rw [hψ.measure_preimage hmS.nullMeasurableSet]
  exact hval

theorem map_pull {A : Type*} [MeasurableSpace A] {μ : Measure Ω'} {ν : Measure Ω} {ψ : Ω' → Ω}
    (hψ : MeasurePreserving ψ μ ν) {f : Ω → A} (hf : AEMeasurable f ν) :
    μ.map (fun ω => f (ψ ω)) = ν.map f := by
  rw [← hψ.map_eq] at hf ⊢
  exact (AEMeasurable.map_map_of_aemeasurable hf hψ.aemeasurable).symm

theorem pull_joint (p : PrimaryData Ω) {μ : Measure Ω'} {ψ : Ω' → Ω} (hψ : MeasurePreserving ψ μ p.law)
    (h : S12.L7_2_joint_repaired (primaryExperiment p)) :
    S12.L7_2_joint_repaired (primaryExperiment (pullData p μ ψ)) := by
  obtain ⟨⟨h1,h2,h3,h4,h5⟩,h6,h7,h8,h9⟩ := h
  have hm := hψ.measurable
  have hfr : ∀ n, (primaryExperiment (pullData p μ ψ)).finiteRead n =
      fun ω => (primaryExperiment p).finiteRead n (ψ ω) := fun n => funext (finiteRead_pull p μ ψ n)
  refine ⟨⟨fun n => (h1 n).comp hm,h2.comp hm,fun n => (h3 n).comp hm,h4.comp hm,fun k => ?_⟩,
    fun n => (hfr n).symm ▸ (h6 n).comp hm,h7.comp hm,fun k => hm (h8 k),h9⟩
  have hr : MeasurePreserving ψ (μ.restrict (ψ ⁻¹' (primaryExperiment p).survival k))
      (p.law.restrict ((primaryExperiment p).survival k)) :=
    hψ.restrict_preimage (h8 k)
  have hfin : ∀ n, Measurable fun ω =>
      (S12.primaryCylinder ((primaryExperiment p).cylinderAddress k)
          ((primaryExperiment p).cylinderHorizon k) ((primaryExperiment p).finiteTree n ω),
        (fun i : Fin (k + 1) => S12.scaledTriangleArea (primaryExperiment p) n ω
          ((primaryExperiment p).cylinderAddress k i)),
        (fun i : Fin (k + 1) => (primaryExperiment p).finiteRead n ω i)) := fun n =>
    ((h9 k).comp (h1 n)).prodMk ((measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (h3 n)).prodMk
      (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (h6 n)))
  have hlim : Measurable fun ω =>
      (S12.primaryCylinder ((primaryExperiment p).cylinderAddress k)
          ((primaryExperiment p).cylinderHorizon k) ((primaryExperiment p).tree ω),
        (fun i : Fin (k + 1) => (primaryExperiment p).area ω
          ((primaryExperiment p).cylinderAddress k i)),
        (fun i : Fin (k + 1) => (primaryExperiment p).limitRead ω i)) :=
    ((h9 k).comp h2).prodMk ((measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp h4).prodMk
      (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp h7))
  intro f hf hb
  let G := fun (n : ℕ) (ω : Ω) =>
      (S12.primaryCylinder ((primaryExperiment p).cylinderAddress k)
          ((primaryExperiment p).cylinderHorizon k) ((primaryExperiment p).finiteTree n ω),
        (fun i : Fin (k + 1) => S12.scaledTriangleArea (primaryExperiment p) n ω
          ((primaryExperiment p).cylinderAddress k i)),
        (fun i : Fin (k + 1) => (primaryExperiment p).finiteRead n ω i))
  let L := fun ω : Ω =>
      (S12.primaryCylinder ((primaryExperiment p).cylinderAddress k)
          ((primaryExperiment p).cylinderHorizon k) ((primaryExperiment p).tree ω),
        (fun i : Fin (k + 1) => (primaryExperiment p).area ω
          ((primaryExperiment p).cylinderAddress k i)),
        (fun i : Fin (k + 1) => (primaryExperiment p).limitRead ω i))
  let μ' := μ.restrict (ψ ⁻¹' (primaryExperiment p).survival k)
  have e : Tendsto (fun n => ∫ v, f v ∂μ'.map (fun ω => G n (ψ ω))) atTop
      (𝓝 (∫ v, f v ∂μ'.map (fun ω => L (ψ ω)))) := by
    have e1 : ∀ n, μ'.map (fun ω => G n (ψ ω)) = _ := fun n => map_pull hr (hfin n).aemeasurable
    have e2 : μ'.map (fun ω => L (ψ ω)) = _ := map_pull hr hlim.aemeasurable
    rw [e2]
    simp only [e1]
    exact h5 k f hf hb
  simp only [hfr]
  exact e

theorem pull_primary (p : PrimaryData Ω) {μ : Measure Ω'} {ψ : Ω' → Ω}
    (hψ : MeasurePreserving ψ μ p.law) (hpast : ∀ a, primaryPast p a ≤ ‹MeasurableSpace Ω›)
    (hsrc : Measurable fun ω => (p.limit ω).sources) (h : IsMarkedPrimaryExtraction p) :
    IsMarkedPrimaryExtraction (pullData p μ ψ) := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩,h13⟩ := h
  have ha := hψ.quasiMeasurePreserving
  have h7' : PrimaryCellComparison (pullData p μ ψ) := by
    unfold PrimaryCellComparison
    simp only [cell_pull]
    exact ha.ae h7
  refine ⟨⟨h1,fun j => ⟨(h2 j).1,(h2 j).2.1.comp hψ.measurable,
      (map_pull hψ (h2 j).2.1.aemeasurable).trans (h2 j).2.2⟩,pull_D7_1 p hψ hpast hsrc h3,
    ⟨ha.ae h4.1,?_⟩,ha.ae h5,pull_joint p hψ h6,h7',ha.ae h8,ha.ae h9,ha.ae h10,ha.ae h11,
    fun k => ha.ae (h12 k)⟩,fun k => ha.ae (h13 k)⟩
  obtain ⟨rd,hrd,hr⟩ := h4.2
  exact ⟨rd,hrd,ha.ae hr⟩

theorem pull_extraction (x : RawSurfaceData Ω) {μ : Measure Ω'} {ψ : Ω' → Ω}
    (hψ : MeasurePreserving ψ μ x.primary.law)
    (hpast : ∀ a, primaryPast x.primary a ≤ ‹MeasurableSpace Ω›)
    (hsrc : Measurable fun ω => (x.primary.limit ω).sources) (h : IsRawChartExtraction x) :
    IsRawChartExtraction (pull x μ ψ) := by
  have hc := P589.surface_core .free x h
  have hi := P589.SurfaceInputMeasurable_of .free Ω x h
  obtain ⟨⟨h1,h2,h3,h4,h5,h6⟩,h7,⟨q,hq,h8⟩,hX⟩ := h
  have hm := hψ.measurable
  have he : μ.map (fun ω => (x.sphere (ψ ω),x.height (ψ ω))) =
      x.primary.law.map fun ω => (x.sphere ω,x.height ω) :=
    map_pull hψ (h2.prodMk h3).aemeasurable
  refine ⟨⟨pull_primary x.primary hψ hpast hsrc h1,h2.comp hm,h3.comp hm,?_,?_,
    hψ.quasiMeasurePreserving.ae h6⟩,fun j => ⟨(h7 j).1.comp hm,(h7 j).2.comp hm⟩,⟨q,hq,?_⟩,
    K15.explored_congr (map_pull hψ hi.2) hX⟩
  · exact he.le.absolutelyContinuous.trans h4
  · exact h5.trans he.symm.le.absolutelyContinuous
  · have e1 := map_pull hψ hc.2.1.aemeasurable
    have e2 := map_pull hψ (hc.2.1.aemeasurable.prodMk (measurable_snd.comp_aemeasurable hi.2))
    exact e2.trans (h8.trans (by rw [← e1]; rfl))

/-- The limits of all readings on the new sample space. -/
theorem pull_limits (x : RawSurfaceData Ω) (T : CostUnits) {μ : Measure Ω'} {ψ : Ω' → Ω}
    (hψ : MeasurePreserving ψ μ x.primary.law) (h : HasSurfaceLimits x T) :
    HasSurfaceLimits (pull x μ ψ) T := fun g =>
  ⟨fun j => ((h g).1 j).comp hψ.measurable,(h g).2.1.comp hψ.measurable,
    fun hg => hψ.quasiMeasurePreserving.ae ((h g).2.2.1 hg),hψ.quasiMeasurePreserving.ae (h g).2.2.2⟩

/-- The limits of all readings along a further subsequence. -/
theorem restrict_limits (x : RawSurfaceData Ω) (T : CostUnits) {s : ℕ → ℕ} (hs : StrictMono s)
    (h : HasSurfaceLimits x T) : HasSurfaceLimits (x.restrict s) (T.restrict s) := fun g => by
  have hv : ∀ j, Measurable (surfaceValues g (x.restrict s) (T.restrict s) j) := fun j => (h g).1 (s j)
  refine ⟨hv,?_,fun hg => ((h g).2.2.1 hg).mono fun ω ⟨v,hv⟩ => ⟨v,hv.comp hs.tendsto_atTop⟩,
    (h g).2.2.2.mono fun ω hω => by rw [P1600.surfaceProfiles_restrict hω hs]; exact hω⟩
  have hc : ∀ j a q k, Measurable fun ω => surfaceValues g (x.restrict s) (T.restrict s) j ω a q k :=
    fun j a q k => (measurable_pi_apply k).comp ((measurable_pi_apply q).comp
      ((measurable_pi_apply a).comp (hv j)))
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun q => ?_
  exact ((Measurable.iSup fun k => Measurable.liminf fun j => (hc j a q k).fst).prodMk
    (Measurable.iSup fun k => Measurable.limsup fun j => (hc j a q k).fst)).prodMk
    ((Measurable.iSup fun k => Measurable.liminf fun j => (hc j a q k).snd).prodMk
    (Measurable.iSup fun k => Measurable.limsup fun j => (hc j a q k).snd))

end CriticalFK.P599
#print axioms CriticalFK.P599.pull_extraction
