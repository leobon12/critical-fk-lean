import CriticalFK.P564Entries
import CriticalFK.P564Glue
import CriticalFK.P564Vanish
import CriticalFK.P564Topology
import CriticalFK.P73Proofs
import CriticalFK.P75SpectralIdentification
import CriticalFK.P81DiskLaw

/-! Along valid keys whose scales converge: the statements about entry data, private tapes and
canonical trees, and what follows from them for the outside data. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P564
open I01

theorem seedsLaw_probability : IsProbabilityMeasure seedsLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  unfold seedsLaw
  infer_instance

theorem criticalDisk_probability (n : ℕ) : IsProbabilityMeasure (S03.criticalDisk n) :=
  P81.disk_probability (P75.U3_criticalDisk_of P73.E3_3_of) n

theorem freshDisk_probability (o : Option ℕ) : IsProbabilityMeasure (freshDisk o) := by
  have h1 := seedsLaw_probability
  cases o with
  | none => unfold freshDisk; infer_instance
  | some n =>
    have h2 := criticalDisk_probability n
    have hm : Measurable (Sigma.mk (β := fun n => S03.Disk n) n) := measurable_of_countable _
    have h3 : IsProbabilityMeasure ((S03.criticalDisk n).map (Sigma.mk n)) :=
      ⟨by rw [Measure.map_apply hm .univ, preimage_univ]; exact measure_univ⟩
    unfold freshDisk
    infer_instance

theorem freshDisks_probability (I : Finset ℕ) (o : ℕ → Option ℕ) :
    IsProbabilityMeasure (freshDisks I o) := by
  have := fun i => freshDisk_probability (o i)
  unfold freshDisks
  infer_instance

theorem blockTapesLaw_probability (c : FiniteChartCode) : IsProbabilityMeasure (blockTapesLaw c) := by
  have h1 := seedsLaw_probability
  have h2 : IsProbabilityMeasure blockSeedsLaw := by unfold blockSeedsLaw; infer_instance
  unfold blockTapesLaw
  infer_instance

/-- The canonical tree of entry number i, given all entry data h and one disk with its tape. An
absent entry has the empty tree. -/
def canonicalTree (P : ℝ) (i : ℕ) (e : (S08.Filling × Seeds) × Header) : S12.PrimaryInput :=
  if e.2.2 i = none then S12.emptyPrimary else entryTree P e.1.1 e.1.2 (e.2.1.2 i)

theorem canonicalTree_measurable (P : ℝ) (i : ℕ) : Measurable (canonicalTree P i) := by
  have hs : Measurable fun e : (S08.Filling × Seeds) × Header => e.2.2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  refine Measurable.ite (hs (measurableSet_singleton none)) measurable_const ?_
  exact (entryTree_measurable P).comp (measurable_fst.prodMk
    ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))

section Statements
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ)

/-- Keys of positive mass with typical discrepancies, which make unbalanced rings unlikely. -/
def ValidKey (j : ℕ) (k : RawChartKey c) : Prop :=
  finiteChartMeasure p c bound j {z | finiteKey p c j z = k} ≠ 0 ∧ KeyTypical c (p.scale j) k ∧
    FairKey p c bound j k

/-- One key for every size, valid from some size on, whose scales converge to s. -/
def AlongKeys (s : ChartScales) (a : ℕ → RawChartKey c) : Prop :=
  (∀ᶠ j in atTop, ValidKey p c bound j (a j)) ∧
    Tendsto (fun j => keyScales c (p.scale j) (a j)) atTop (𝓝 s)

/-- The actual tree of every entry is the canonical continuation in its own disk, with its
private tape and its mode, up to a vanishing probability. -/
def Transport (s : ChartScales) : Prop :=
  ∀ a, AlongKeys p c bound s a → ∀ i, Tendsto (fun j => givenKey p c bound j (a j)
    {z | (finiteRest p c j z).2.2 i ≠
      canonicalTree (p.scale j) i (tapeOfEntry p c j z i,headerAt p c j z)}) atTop (𝓝 0)

/-- Given key and entry data, the tapes of the kept disks and the unexplored disks of finitely
many entries with their tapes are independent and fresh, up to a vanishing total error. -/
def FreshTapes (s : ChartScales) : Prop :=
  ∀ a, AlongKeys p c bound s a → ∀ (I : Finset ℕ)
    (Φ : ℕ → (Fin c.blocks → BlockSeeds) × Header × (I → S08.Filling × Seeds) → ℝ) (B : ℝ),
    (∀ j, Measurable (Φ j)) → (∀ j e, |Φ j e| ≤ B) → Tendsto (fun j =>
      ∫ z, Φ j (blockTapes p c j z,headerAt p c j z,fun i => tapeOfEntry p c j z i)
          ∂givenKey p c bound j (a j) -
        ∫ z, (∫ w, ∫ v, Φ j (w,headerAt p c j z,v) ∂freshDisks I (headerAt p c j z).2
          ∂blockTapesLaw c) ∂givenKey p c bound j (a j)) atTop (𝓝 0)

/-- The scaled entry data converge in law to q along one sequence of keys. -/
def HeaderLimit (a : ℕ → RawChartKey c) (q : Measure ScaledHeader) : Prop :=
  ∀ f : ScaledHeader →ᵇ ℝ, Tendsto (fun j =>
    ∫ z, f (scaleHeader (p.scale j) (headerAt p c j z)) ∂givenKey p c bound j (a j)) atTop
      (𝓝 (∫ h, f h ∂q))

end Statements

/-- The average of a test over fresh disks for finitely many entries, given all entry data. -/
def freshMean (I : Finset ℕ) (f : (ScaledHeader × (I → S12.PrimaryInput)) →ᵇ ℝ)
    (e : ℝ × Header) : ℝ :=
  ∫ v, f (scaleHeader e.1 e.2,fun i => canonicalTree e.1 i (v i,e.2)) ∂freshDisks I e.2.2

/-- The same average for the limit trees. -/
def limitMean (Θ : Kernel ScaledHeader TreeArray) (I : Finset ℕ)
    (f : (ScaledHeader × (I → S12.PrimaryInput)) →ᵇ ℝ) (x : ScaledHeader) : ℝ :=
  ∫ t, f (x,fun i => t i) ∂Θ x

/-- Θ is the limit law of the canonical trees of fresh disks as P goes to infinity, at all regular
entry data. No map and no chart occurs here. -/
def CanonicalLimit (Θ : Kernel ScaledHeader TreeArray) : Prop :=
  ∀ h, RegularHeader h → ∀ (I : Finset ℕ) (f : (ScaledHeader × (I → S12.PrimaryInput)) →ᵇ ℝ),
    ContinuousAt (limitMean Θ I f) h ∧
    Tendsto (freshMean I f)
      (comap Prod.fst atTop ⊓ comap (fun e => scaleHeader e.1 e.2) (𝓝 h)) (𝓝 (limitMean Θ I f h))

theorem freshMean_measurable (I : Finset ℕ) (f : (ScaledHeader × (I → S12.PrimaryInput)) →ᵇ ℝ)
    (hf : Measurable f) (P : ℝ) : Measurable fun h : Header => freshMean I f (P,h) := by
  have hg : Measurable fun e : Header × (I → S08.Filling × Seeds) =>
      f (scaleHeader P e.1,fun i => canonicalTree P i (e.2 i,e.1)) :=
    hf.comp (((scaleHeader_measurable P).comp measurable_fst).prodMk (measurable_pi_iff.2 fun i =>
      (canonicalTree_measurable P i).comp
        (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)))
  have ho : Measurable fun h : Header => fun i : I => h.2 i :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply (i : ℕ)).comp measurable_snd
  refine measurable_varying (f := fun (h : Header) (o : I → Option ℕ) =>
    ∫ v, f (scaleHeader P h,fun i => canonicalTree P i (v i,h))
      ∂(Measure.pi fun i => freshDisk (o i))) (fun o => ?_) ho
  have := fun i => freshDisk_probability (o i)
  exact (hg.stronglyMeasurable.integral_prod_right').measurable

theorem good_scaled : Good ScaledHeader :=
  ((good_mode.pi.pi.prod good_mode.pi).prod ((good_of Unit).sum (good_of ℝ)).pi).prod
    ((good_of (ℕ → Bool)).prod ((good_of ℝ).prod (good_of ℝ))).pi

/-- The outside data from entry data and trees. -/
def rebuild (e : ScaledHeader × TreeArray) : OutsideRest := (e.1.1.1.1,e.1.1.1.2,e.2)

theorem rebuild_continuous : Continuous rebuild :=
  (((continuous_fst.comp continuous_fst).comp continuous_fst).comp continuous_fst).prodMk
    ((((continuous_snd.comp continuous_fst).comp continuous_fst).comp continuous_fst).prodMk
      continuous_snd)

theorem rebuild_measurable : Measurable rebuild :=
  (((measurable_fst.comp measurable_fst).comp measurable_fst).comp measurable_fst).prodMk
    ((((measurable_snd.comp measurable_fst).comp measurable_fst).comp measurable_fst).prodMk
      measurable_snd)

/-- Along random entry data with a regular limit the two averages come together. -/
theorem means_agree {Z : Type*} [MeasurableSpace Z] {ν : ℕ → Measure Z}
    (hν : ∀ j, IsProbabilityMeasure (ν j)) {P : ℕ → ℝ} (hP : Tendsto P atTop atTop)
    {h : ℕ → Z → Header} (hh : ∀ j, Measurable (h j)) {q : Measure ScaledHeader}
    (hqp : IsProbabilityMeasure q) (hreg : ∀ᵐ x ∂q, RegularHeader x)
    (hlim : ∀ f : ScaledHeader →ᵇ ℝ, Tendsto (fun j => ∫ z, f (scaleHeader (P j) (h j z)) ∂ν j)
      atTop (𝓝 (∫ x, f x ∂q)))
    {Θ : Kernel ScaledHeader TreeArray} (hΘp : IsMarkovKernel Θ) (hΘ : CanonicalLimit Θ)
    (I : Finset ℕ) (f : (ScaledHeader × (I → S12.PrimaryInput)) →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, freshMean I f (P j,h j z) ∂ν j -
      ∫ z, limitMean Θ I f (scaleHeader (P j) (h j z)) ∂ν j) atTop (𝓝 0) := by
  obtain ⟨_, _, _⟩ := good_scaled
  obtain ⟨_, _, _⟩ := good_input
  have hf : Measurable f := f.continuous.measurable
  have hG : Measurable (limitMean Θ I f) := by
    have h1 : Measurable fun e : ScaledHeader × TreeArray => f (cut I e) :=
      hf.comp (measurable_cut I)
    exact (h1.stronglyMeasurable.integral_kernel_prod_right').measurable
  have hGb : ∀ x, |limitMean Θ I f x| ≤ ‖f‖ := fun x => by
    refine (norm_integral_le_of_norm_le_const (.of_forall fun t => f.norm_coe_le_norm _)).trans ?_
    simp
  have hAb : ∀ e, |freshMean I f e| ≤ ‖f‖ := fun e => by
    have := freshDisks_probability I e.2.2
    refine (norm_integral_le_of_norm_le_const (.of_forall fun t => f.norm_coe_le_norm _)).trans ?_
    simp
  have hy : ∀ j, Measurable fun z => scaleHeader (P j) (h j z) := fun j =>
    (scaleHeader_measurable _).comp (hh j)
  have hv := integral_vanish hν hy hqp hlim
    (d := fun j z => freshMean I f (P j,h j z) - limitMean Θ I f (scaleHeader (P j) (h j z)))
    (C := ‖f‖ + ‖f‖) (by positivity)
    (fun j z => (abs_sub _ _).trans (add_le_add (hAb _) (hGb _))) (by
      filter_upwards [hreg] with x hx ε hε
      have c1 := (hΘ x hx I f).1.eventually (Metric.ball_mem_nhds _ (half_pos hε))
      have c2 := (hΘ x hx I f).2.eventually (Metric.ball_mem_nhds _ (half_pos hε))
      obtain ⟨S,hS,T,hT,hST⟩ := eventually_inf.1 c2
      obtain ⟨S',hS',hSS⟩ := mem_comap.1 hS
      obtain ⟨T',hT',hTT⟩ := mem_comap.1 hT
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hP.eventually hS')
      refine ⟨_,inter_mem c1 hT',N,fun j hj z hz => ?_⟩
      have a1 : dist (limitMean Θ I f (scaleHeader (P j) (h j z))) (limitMean Θ I f x) < ε / 2 := hz.1
      have a2 : dist (freshMean I f (P j,h j z)) (limitMean Θ I f x) < ε / 2 :=
        hST (P j,h j z) ⟨hSS (hN j hj),hTT hz.2⟩
      have a3 := dist_triangle_right (freshMean I f (P j,h j z))
        (limitMean Θ I f (scaleHeader (P j) (h j z))) (limitMean Θ I f x)
      rw [Real.dist_eq] at a3
      linarith)
  refine hv.congr fun j => ?_
  exact integral_sub
    (.of_bound ((freshMean_measurable I f hf (P j)).comp (hh j)).aestronglyMeasurable ‖f‖
      (.of_forall fun z => hAb _))
    (.of_bound (hG.comp (hy j)).aestronglyMeasurable ‖f‖ (.of_forall fun z => hGb _))

section Along
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {bound : ℕ}
  {s : ChartScales} {q : Measure ScaledHeader} {Θ : Kernel ScaledHeader TreeArray}

/-- Limit law of the outside data and asymptotic independence of the kept tapes. -/
theorem along (hscale : Tendsto p.scale atTop atTop)
    (hfin : ∀ j, IsFiniteMeasure (finiteChartMeasure p c bound j))
    (hw : ∀ j, Measurable (blockTapes p c j)) (hh : ∀ j, Measurable (headerAt p c j))
    (hv : ∀ j, Measurable (tapeOfEntry p c j)) (hr : ∀ j, Measurable (finiteRest p c j))
    (hT : Transport p c bound s) (hF : FreshTapes p c bound s)
    (hqp : IsProbabilityMeasure q) (hreg : ∀ᵐ h ∂q, RegularHeader h)
    (hΘp : IsMarkovKernel Θ) (hΘ : CanonicalLimit Θ)
    {a : ℕ → RawChartKey c} (ha : AlongKeys p c bound s a) (hq : HeaderLimit p c bound a q)
    (ψ : OutsideRest →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, ψ (finiteRest p c j z) ∂givenKey p c bound j (a j)) atTop
      (𝓝 (∫ n, ψ n ∂(q ⊗ₘ Θ).map rebuild)) ∧
    ∀ (φ : ℕ → (Fin c.blocks → BlockSeeds) → ℝ) (C : ℝ), (∀ j, Measurable (φ j)) →
      (∀ j w, |φ j w| ≤ C) → Tendsto (fun j =>
        ∫ z, φ j (blockTapes p c j z) * ψ (finiteRest p c j z) ∂givenKey p c bound j (a j) -
          (∫ z, φ j (blockTapes p c j z) ∂givenKey p c bound j (a j)) *
            ∫ z, ψ (finiteRest p c j z) ∂givenKey p c bound j (a j)) atTop (𝓝 0) := by
  obtain ⟨_, _, _⟩ := good_scaled
  obtain ⟨_, _, _⟩ := good_input
  obtain ⟨_, _, _⟩ := good_rest
  obtain ⟨N,hN⟩ := eventually_atTop.1 ha.1
  let L : Layers (Ω × MosaicMarks) (Fin c.blocks → BlockSeeds) Header (S08.Filling × Seeds)
      ScaledHeader S12.PrimaryInput :=
    { ν := fun j => givenKey p c bound (j+N) (a (j+N))
      w := fun j => blockTapes p c (j+N)
      h := fun j => headerAt p c (j+N)
      v := fun j => tapeOfEntry p c (j+N)
      sc := fun j => scaleHeader (p.scale (j+N))
      tr := fun j i => canonicalTree (p.scale (j+N)) i
      t := fun j z => (finiteRest p c (j+N) z).2.2
      κ := blockTapesLaw c
      fr := fun I h => freshDisks I h.2
      prob := fun j => by
        have := hfin (j+N)
        exact cond_isProbabilityMeasure (hN (j+N) (Nat.le_add_left N j)).1
      kept := blockTapesLaw_probability c
      entry := fun I e => freshDisks_probability I e.2
      hw := fun j => hw _
      hh := fun j => hh _
      hv := fun j => hv _
      hsc := fun j => scaleHeader_measurable _
      htr := fun j i => canonicalTree_measurable _ i
      ht := fun j => measurable_snd.comp (measurable_snd.comp (hr _))
      same := fun i => (tendsto_add_atTop_iff_nat N).2 (hT a ha i)
      fresh := fun I Φ B hΦ hB => by
        have h1 := hF a ha I (fun j => Φ (j-N)) B (fun j => hΦ _) (fun j => hB _)
        have h2 := (tendsto_add_atTop_iff_nat N).2 h1
        simpa only [Nat.add_sub_cancel] using h2 }
  have hlim := L.limit (q := q) Θ (fun f => (tendsto_add_atTop_iff_nat N).2 (hq f))
    (fun I f => hreg.mono fun h hh => (hΘ h hh I f).1)
    (fun I f => means_agree L.prob ((tendsto_add_atTop_iff_nat N).2 hscale) L.hh hqp hreg
      (fun f => (tendsto_add_atTop_iff_nat N).2 (hq f)) hΘp hΘ I f)
  let f : (ScaledHeader × (ℕ → S12.PrimaryInput)) →ᵇ ℝ :=
    ψ.compContinuous ⟨rebuild,rebuild_continuous⟩
  constructor
  · rw [integral_map rebuild_measurable.aemeasurable
      ψ.continuous.stronglyMeasurable.aestronglyMeasurable]
    exact (tendsto_add_atTop_iff_nat N).1 (hlim f)
  · intro φ C hφ hC
    exact (tendsto_add_atTop_iff_nat N).1 (L.uncorrelated (ρ := q ⊗ₘ Θ) inferInstance hlim
      (fun j => φ (j+N)) (fun j => hφ _) (fun j w => hC _ w) f)

end Along

#print axioms along
end CriticalFK.P564
