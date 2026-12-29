import CriticalFK.P191FiniteMass
import CriticalFK.P74Kernel
import CriticalFK.P72Coefficients

/-! The law of the central ring and its two fillings under the actual marked law, as an equality of
measures. The start of the ring is uniform among the crossings of the loop, with bit `false`. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open ST1 FiniteModel S03

/-- Both perimeters, the ring word, the blue and the red filling. -/
abbrev CutCode := Σ p : ℕ × ℕ, RingWord p.1 p.2 × (Disk p.1 × Disk p.2)

instance (priority := 2000) cutCode_measurable : MeasurableSpace CutCode := ⊤
instance cutCode_discrete : DiscreteMeasurableSpace CutCode := ⟨fun _ => trivial⟩

variable {n : ℕ+}

/-- The point mass at a cut, if there is one. -/
def cutPoint (k l : ℕ) : Option (RingWord k l × (Disk k × Disk l)) → Measure CutCode
  | some q => Measure.dirac ⟨(k, l), q⟩
  | none => 0

theorem cutPoint_same {k l : ℕ} (q : RingWord k l × (Disk k × Disk l))
    (o : Option (RingWord k l × (Disk k × Disk l))) : cutPoint k l o {⟨(k, l), q⟩} =
      ENNReal.ofReal (match o with
        | some p => (fun p => if p = q then (1 : ℝ) else 0) p
        | none => 0) := by
  cases o with
  | none => simp [cutPoint]
  | some p =>
    change Measure.dirac (⟨(k, l), p⟩ : CutCode) _ = ENNReal.ofReal (if p = q then 1 else 0)
    rw [Measure.dirac_apply]
    by_cases hp : p = q
    · subst hp
      rw [indicator_of_mem (mem_singleton _)]; simp
    · have h : (⟨(k, l), p⟩ : CutCode) ∉ ({⟨(k, l), q⟩} : Set CutCode) := fun h =>
        hp (eq_of_heq (Sigma.mk.inj (mem_singleton_iff.1 h)).2)
      rw [indicator_of_notMem h]
      simp [hp]

theorem cutPoint_other {k l k' l' : ℕ} (h : ¬ (k' = k ∧ l' = l)) (q : RingWord k l × (Disk k × Disk l))
    (o : Option (RingWord k' l' × (Disk k' × Disk l'))) :
    cutPoint k' l' o {(⟨(k, l), q⟩ : CutCode)} = 0 := by
  cases o with
  | none => simp [cutPoint]
  | some p =>
    refine (Measure.dirac_apply _ _).trans (indicator_of_notMem (fun h1 => ?_) _)
    have h2 := congrArg Sigma.fst (mem_singleton_iff.1 h1)
    exact h ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- The cut of a loop read at one flag of it. -/
def cutDirac (M : ST1.F n) (L : Interface (representative M).1.val (representative M).2) (t : Flag n) :
    Measure CutCode :=
  if H : (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t = L ∧
      t.2 = false then
    cutPoint _ _ (selectedCut ⟨M, L, t, H.1⟩ (bluePerimeter (representative M) L)
        (redPerimeter (representative M) L))
  else 0

/-- The cut of a loop at a uniform start. -/
def cutLaw (M : ST1.F n) (L : Interface (representative M).1.val (representative M).2) :
    Measure CutCode :=
  ENNReal.ofReal (1 / (bluePerimeter (representative M) L + redPerimeter (representative M) L : ℕ)) •
    ∑ t : Flag n, cutDirac M L t

theorem indicator_terms_nonneg {k l : ℕ} (q : RingWord k l × (Disk k × Disk l)) (M : ST1.F n)
    (L : Interface (representative M).1.val (representative M).2) (t : Flag n) :
    0 ≤ (if H : (interfaceGraph (representative M).1.val (representative M).2).connectedComponentMk t = L ∧
        t.2 = false then
      match selectedCut ⟨M, L, t, H.1⟩ k l with
      | some p => (fun p => if p = q then (1 : ℝ) else 0) p
      | none => 0
    else 0) := by
  split_ifs
  · split
    · dsimp only; split_ifs <;> norm_num
    · exact le_rfl
  · exact le_rfl

theorem cut_singleton {k l : ℕ} (q : RingWord k l × (Disk k × Disk l)) (M : ST1.F n) :
    ∑ L : Interface (representative M).1.val (representative M).2, cutLaw M L {⟨(k, l), q⟩} =
      ENNReal.ofReal (testedLoop k l (fun p => if p = q then 1 else 0) M) := by
  unfold testedLoop
  rw [ENNReal.ofReal_sum_of_nonneg fun L _ => ?_]
  swap
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => indicator_terms_nonneg q M L t)
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases hL : bluePerimeter (representative M) L = k ∧ redPerimeter (representative M) L = l
  · obtain ⟨rfl, rfl⟩ := hL
    rw [cutLaw, Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by positivity),
      Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg fun t _ => ?_]
    swap
    · exact indicator_terms_nonneg q M L t
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold cutDirac
    split_ifs with H
    · exact cutPoint_same q _
    · simp
  · have e1 : ∀ t, cutDirac M L t {⟨(k, l), q⟩} = 0 := fun t => by
      unfold cutDirac
      split_ifs with H
      · exact cutPoint_other hL q _
      · simp
    rw [cutLaw, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero fun t _ => e1 t,
      smul_zero, Finset.sum_eq_zero fun t _ => ?_, mul_zero, ENNReal.ofReal_zero]
    split_ifs with H
    · rw [P85.selected_none (m := ⟨M, L, t, H.1⟩) hL]
    · rfl

/-- The intensity of the ring and its fillings: the exact prefactor times two independent critical
disks and a uniform word, on the event of the right total volume. -/
def fillingIntensity (m : ℕ) : Measure CutCode :=
  Measure.sum fun p : ℕ × ℕ => if 0 < p.1 + p.2 then
    ENNReal.ofReal (ringPrefactor m p.1 p.2) •
      ((ringFillings p.1 p.2).restrict {q | q.2 ∈ volumeConstraint m p.1 p.2}).map (Sigma.mk p) else 0

theorem prefactor_nonneg (m k l : ℕ) : 0 ≤ ringPrefactor m k l := by
  have h1 := P74.f_nonneg k
  have h2 := P74.f_nonneg l
  have h3 : 0 ≤ ringKernel k l := by unfold ringKernel; positivity
  have h4 : 0 ≤ normalizedZ m := mul_nonneg (pow_nonneg P75.X_pos.le _) (P72.Z_nonneg m)
  unfold ringPrefactor
  positivity

/-- The cut law of the finite model at a point. Counting loops, the ring with its two fillings has the
intensity `fillingIntensity`. -/
theorem cut_intensity_point (h1 : CriticalFK.S03.U3_ring) (c : CutCode)
    (hc : 0 < c.1.1 + c.1.2) :
    ∫⁻ y : ST1.Sample n, ∑ L : Interface (representative y.1).1.val (representative y.1).2,
      cutLaw y.1 L {c} ∂sampleMeasure n = fillingIntensity n {c} := by
  obtain ⟨⟨k, l⟩, q⟩ := c
  have : IsProbabilityMeasure (ringFillings k l) := (h1.2.2.2 k l).2.2
  simp_rw [cut_singleton]
  rw [lintegral_sample (fun M => testedLoop k l (fun p => if p = q then 1 else 0) M) fun M => ?_]
  swap
  · exact Finset.sum_nonneg fun L _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => indicator_terms_nonneg q M L t)
  rw [h1.2.2.1 n k l hc _ ⟨1, fun p => by split_ifs <;> simp⟩, ENNReal.ofReal_mul (prefactor_nonneg n k l),
    fillingIntensity, Measure.sum_apply _ .of_discrete, tsum_eq_single (k, l) fun p hp => ?_]
  swap
  · split_ifs
    · rw [Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete]
      have : Sigma.mk p ⁻¹' {(⟨(k, l), q⟩ : CutCode)} = ∅ := by
        ext r
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h => hp (congrArg Sigma.fst h)
      rw [this, measure_empty, smul_zero]
    · simp
  rw [ite_eq_left (show 0 < (k, l).1 + (k, l).2 from hc), Measure.smul_apply, smul_eq_mul,
    Measure.map_apply .of_discrete .of_discrete]
  congr 1
  have e : Sigma.mk (k, l) ⁻¹' {(⟨(k, l), q⟩ : CutCode)} = {q} := by
    ext r; simp
  rw [e, Measure.restrict_apply .of_discrete]
  have e2 : (fun p : RingWord k l × (Disk k × Disk l) =>
      if p.2 ∈ volumeConstraint n k l then (if p = q then (1 : ℝ) else 0) else 0) =
      ({q} ∩ {p | p.2 ∈ volumeConstraint n k l}).indicator 1 := by
    funext p
    by_cases h : p.2 ∈ volumeConstraint n k l <;> by_cases h' : p = q <;>
      simp [indicator, h, h']
  rw [e2, integral_indicator_one .of_discrete, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Only loops of positive total perimeter are counted. -/
theorem cut_intensity_zero {c : CutCode} (hc : ¬ 0 < c.1.1 + c.1.2) :
    (∀ (M : ST1.F n) L, cutLaw M L {c} = 0) ∧ fillingIntensity n {c} = 0 := by
  obtain ⟨⟨k, l⟩, q⟩ := c
  have hkl : k = 0 ∧ l = 0 := by dsimp only at hc; omega
  constructor
  · intro M L
    by_cases hL : bluePerimeter (representative M) L = k ∧ redPerimeter (representative M) L = l
    · have h0 : bluePerimeter (representative M) L + redPerimeter (representative M) L = 0 := by
        rw [hL.1, hL.2, hkl.1, hkl.2]
      rw [cutLaw, h0]
      simp
    · rw [cutLaw, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero, smul_zero]
      intro t _
      unfold cutDirac
      split_ifs
      · exact cutPoint_other hL q _
      · simp
  · rw [fillingIntensity, Measure.sum_apply _ .of_discrete, ENNReal.tsum_eq_zero]
    intro p
    split_ifs with hp
    · have hne : p ≠ (k, l) := by rintro rfl; exact hc hp
      rw [Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete]
      have : Sigma.mk p ⁻¹' {(⟨(k, l), q⟩ : CutCode)} = ∅ := by
        ext r
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h => hne (congrArg Sigma.fst h)
      rw [this, measure_empty, smul_zero]
    · simp

/-- Functions of the class are measurable on the samples. -/
theorem measurable_class {Z : Type*} [MeasurableSpace Z] (g : ST1.F n → Z) :
    Measurable (fun y : ST1.Sample n => g y.1) := by
  apply measurable_sigma_out
  intro c
  exact (measurable_const : Measurable fun _ : MarkTriple (representative c).1.val => g c)

/-- **The cut law of the finite model.** Counting loops, the ring with its two fillings has the
intensity `fillingIntensity`: an equality of measures. -/
theorem cut_intensity (h1 : CriticalFK.S03.U3_ring) :
    (sampleMeasure n).bind (fun y => ∑ L : Interface (representative y.1).1.val (representative y.1).2,
      cutLaw y.1 L) = fillingIntensity n := by
  refine Measure.ext_of_singleton fun c => ?_
  rw [Measure.bind_apply .of_discrete
    (measurable_class (fun M => ∑ L, cutLaw M L)).aemeasurable]
  simp only [Measure.finsetSum_apply]
  by_cases hc : 0 < c.1.1 + c.1.2
  · exact cut_intensity_point h1 c hc
  · obtain ⟨h2, h3⟩ := cut_intensity_zero (n := n) hc
    rw [h3]
    simp [h2]

theorem sum_side {I : Type} [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [Countable I] (F : I → Bool → ℝ≥0∞) :
    ∫⁻ p, F p.1 p.2 ∂(∑ i : I, Measure.dirac i).prod S08.fairSide = ∑ i, ∫⁻ b, F i b ∂S08.fairSide := by
  rw [lintegral_prod _ Measurable.of_discrete.aemeasurable, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun i _ => lintegral_dirac _ _

theorem side_swap (μ : Measure CutCode) (G : CutCode → Bool → ℝ≥0∞) :
    ∫⁻ b, (∫⁻ c, G c b ∂μ) ∂S08.fairSide = ∫⁻ c, (∫⁻ b, G c b ∂S08.fairSide) ∂μ := by
  simp only [S08.fairSide, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [lintegral_add_left .of_discrete, lintegral_const_mul _ .of_discrete,
    lintegral_const_mul _ .of_discrete]

/-- **The cut law of the actual marked samples**, with the fair side: every readout `G` of the
perimeters, the ring word, the two disks and the side has the integral of two independent critical
disks with the right total volume. -/
theorem marked_cut_law (h1 : CriticalFK.S03.U3_ring) (m : ℕ) (G : CutCode → Bool → ℝ≥0∞) :
    ∫⁻ x, ∫⁻ c, G c x.2.2 ∂cutLaw x.1.2.1 x.2.1 ∂S09.finiteMarkedLaw m =
      ∫⁻ c, ∫⁻ b, G c b ∂S08.fairSide ∂fillingIntensity (m + 1) := by
  set N : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩ with hN
  have hf : Measurable (fun x : S09.FiniteMarked => ∫⁻ c, G c x.2.2 ∂cutLaw x.1.2.1 x.2.1) :=
    measurable_of_code _ fun _ _ _ _ _ _ => rfl
  have hk (x : S09.FiniteSample) : ∫⁻ z, (∫⁻ c, G c z.2.2 ∂cutLaw z.1.2.1 z.2.1) ∂countingKernel x =
      ∫⁻ c, ∫⁻ b, G c b ∂S08.fairSide
        ∂(∑ L : Interface (representative x.2.1).1.val (representative x.2.1).2, cutLaw x.2.1 L) := by
    have hm : Measurable (fun p : S09.SourceLoop x × Bool => (⟨x, p⟩ : S09.FiniteMarked)) :=
      symm_measurable.comp (insertLoop_measurable x)
    change ∫⁻ z, _ ∂Measure.map (fun p : S09.SourceLoop x × Bool => (⟨x, p⟩ : S09.FiniteMarked)) _ = _
    rw [lintegral_map hf hm]
    refine (sum_side (fun (L : S09.SourceLoop x) b => ∫⁻ c, G c b ∂cutLaw x.2.1 L)).trans ?_
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun L _ => side_swap _ _
  have hc : Measurable (fun y : ST1.Sample N =>
      ∑ L : Interface (representative y.1).1.val (representative y.1).2, cutLaw y.1 L) :=
    measurable_class (fun M => ∑ L, cutLaw M L)
  have hg : Measurable (fun x : S09.FiniteSample =>
      ∫⁻ z, (∫⁻ c, G c z.2.2 ∂cutLaw z.1.2.1 z.2.1) ∂countingKernel x) :=
    (Measure.measurable_lintegral hf).comp countingKernel_measurable
  rw [S09.finiteMarkedLaw, Measure.lintegral_bind countingKernel_measurable.aemeasurable hf.aemeasurable]
  change ∫⁻ x, (∫⁻ z, _ ∂countingKernel x) ∂(sampleMeasure N).map (Sigma.mk N) = _
  rw [lintegral_map hg (measurable_sigma_in N)]
  simp_rw [hk]
  have h2 := Measure.lintegral_bind (m := sampleMeasure N) hc.aemeasurable
    (f := fun c => ∫⁻ b, G c b ∂S08.fairSide) Measurable.of_discrete.aemeasurable
  rw [cut_intensity h1] at h2
  exact h2.symm

#print axioms marked_cut_law
end CriticalFK.P191
