import CriticalFK.H23Near

/-! P1908: **the pair of fans of area one** (`H23.Gap3`): the written law `H23.unitFans` has the null sets which `P534.UnitCore` asks for, and its two rooted disks have exactly
the law `H23.unitRoots`. A calculation; no maps. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1908
open S48 P1699 P534 H23
open P1637 (Core)

/-! The density. -/

theorem scale_measurable : Measurable P494.scaleOf := P494.measurable_scaleOf

theorem unitWeight_measurable : Measurable unitWeight := by
  have h : Measurable fun u : ℝ => ENNReal.ofReal (u * Real.exp (-u - 1 / u)) := by fun_prop
  exact h.comp scale_measurable

theorem scale_nonneg (y : LoopDisk × LoopDisk) : 0 ≤ P494.scaleOf y := by unfold P494.scaleOf; positivity

theorem unitWeight_le (y : LoopDisk × LoopDisk) : unitWeight y ≤ 1 := by
  have h0 := scale_nonneg y
  unfold unitWeight
  set u := P494.scaleOf y
  refine ENNReal.ofReal_le_one.2 ?_
  have h1 : 0 ≤ 1 / u := by positivity
  calc u * Real.exp (-u - 1 / u) ≤ Real.exp u * Real.exp (-u) := by
        gcongr
        · linarith [Real.add_one_le_exp u]
        · linarith
    _ = 1 := by rw [← Real.exp_add]; simp

theorem unitWeight_pos : ∀ᵐ y ∂twoDisks, unitWeight y ≠ 0 := by
  filter_upwards [positive_area] with y hy
  have : 0 < P494.scaleOf y := by unfold P494.scaleOf; positivity
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-! Normalized laws. -/

theorem normalized_prob {E : Type} [MeasurableSpace E] {m : Measure E} (h0 : m univ ≠ 0) (h1 : m univ ≠ ⊤) : IsProbabilityMeasure (S09.normalizedFinite m) :=
  ⟨by rw [S09.normalizedFinite, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩

theorem normalized_ac {E : Type} [MeasurableSpace E] (m : Measure E) : S09.normalizedFinite m ≪ m := Measure.smul_absolutelyContinuous

theorem ac_normalized {E : Type} [MeasurableSpace E] {m : Measure E} (h1 : m univ ≠ ⊤) : m ≪ S09.normalizedFinite m :=
  Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 h1)

theorem normalized_map {E F : Type} [MeasurableSpace E] [MeasurableSpace F] (m : Measure E) {f : E → F} (hf : Measurable f) :
    (S09.normalizedFinite m).map f = S09.normalizedFinite (m.map f) := by
  rw [S09.normalizedFinite, S09.normalizedFinite, Measure.map_smul _ hf.aemeasurable, Measure.map_apply hf .univ, preimage_univ]

theorem density_map {E F : Type} [MeasurableSpace E] [MeasurableSpace F] (m : Measure E) {f : E → F} (hf : Measurable f) {w : F → ℝ≥0∞} (hw : Measurable w) :
    (m.withDensity fun x => w (f x)).map f = (m.map f).withDensity w := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hf, lintegral_withDensity_eq_lintegral_mul _ hw hg, lintegral_map (hw.mul hg) hf]
  exact lintegral_withDensity_eq_lintegral_mul _ (hw.comp hf) (hg.comp hf)

/-- The density before it is normalized. -/
def raw : Measure (LoopDisk × LoopDisk) := twoDisks.withDensity unitWeight

theorem raw_finite : raw univ ≠ ⊤ := by
  have h : raw univ ≤ 1 := by
    rw [raw, withDensity_apply _ .univ, Measure.restrict_univ]
    calc _ ≤ ∫⁻ _, 1 ∂twoDisks := lintegral_mono unitWeight_le
      _ = 1 := by rw [lintegral_one, measure_univ]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top h

theorem raw_large : twoDisks ≪ raw := withDensity_absolutelyContinuous' unitWeight_measurable.aemeasurable unitWeight_pos

theorem raw_mass : raw univ ≠ 0 := fun h => by
  have := raw_large h
  rw [measure_univ] at this
  exact one_ne_zero this

/-! One free area moves the length: null sets of lengths stay null. -/

/-- For a fixed area `a` the length `1/√(a+v)` of the pair avoids a null set of positive lengths, for almost every `v > 0`. -/
theorem length_null {a : ℝ} (ha : 0 ≤ a) {B : Set ℝ} (hB : ∀ᵐ u : ℝ, 0 < u → u ∉ B) : ∀ᵐ v : ℝ, 0 < v → 1 / Real.sqrt (a + v) ∉ B := by
  have h0 : volume (B ∩ Ioi 0) = 0 := by
    refine measure_mono_null (fun u hu => ?_) (ae_iff.1 hB)
    exact fun h => h hu.2 hu.1
  have h1 : volume ((fun u : ℝ => 1 / u ^ 2 - a) '' (B ∩ Ioi 0)) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun u hu => ?_) h0
    have hu0 : u ≠ 0 := ne_of_gt hu.2
    have h2 : DifferentiableAt ℝ (fun u : ℝ => u ^ 2) u := differentiableAt_pow 2
    exact (((differentiableAt_const (1 : ℝ)).div h2 (pow_ne_zero 2 hu0)).sub (differentiableAt_const a)).differentiableWithinAt
  refine ae_iff.2 (measure_mono_null (fun v hv => ?_) h1)
  obtain ⟨hv0, hvB⟩ : 0 < v ∧ 1 / Real.sqrt (a + v) ∈ B := by simpa using hv
  have hs : 0 < a + v := by linarith
  refine ⟨1 / Real.sqrt (a + v), ⟨hvB, by simp only [mem_Ioi]; positivity⟩, ?_⟩
  simp only
  rw [div_pow, one_pow, Real.sq_sqrt hs.le, one_div_one_div]; ring

/-- The area of a unit disk has a density. -/
theorem area_ac : unitLaw.map LoopDisk.totalArea ≪ volume := by
  rw [P494.unit_area]; exact withDensity_absolutelyContinuous _ _

/-- The density of `mixedLength` is positive on the positive numbers. -/
theorem length_large {B : Set ℝ} (h : mixedLength B = 0) : ∀ᵐ u : ℝ, 0 < u → u ∉ B := by
  have m : Measurable fun s : ℝ => if 0 < s then ENNReal.ofReal (Real.exp (-s - 1 / s)) else 0 := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have pm := P1361.mixedLength_prob
  have hne : (volume.withDensity fun s : ℝ => if 0 < s then ENNReal.ofReal (Real.exp (-s - 1 / s)) else 0) univ ≠ ⊤ := fun htop => by
    have := pm.measure_univ
    rw [mixedLength, S09.normalizedFinite, Measure.smul_apply, htop, ENNReal.inv_top, zero_smul] at this
    exact zero_ne_one this
  have h1 := (ae_withDensity_iff m).1 (measure_eq_zero_iff_ae_notMem.1 (ac_normalized hne h))
  filter_upwards [h1] with u hu h0
  refine hu ?_
  rw [ite_eq_left h0]
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

section fans
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem rootsAt_measurable (h : IsFan Φ) (h0 : Φ.start = none) : Measurable (rootsAt Φ) :=
  ((rooted_law h h0).1.comp measurable_fst).prodMk ((rooted_law h h0).1.comp measurable_snd)

theorem rootsAt_law (h : IsFan Φ) (h0 : Φ.start = none) : (Φ.law.prod Φ.law).map (rootsAt Φ) = twoDisks := by
  have p : IsProbabilityMeasure Φ.law := h.2.2.2.1
  obtain ⟨m, e⟩ := rooted_law h h0
  have := Measure.map_prod_map Φ.law Φ.law m m
  rw [e] at this
  exact this.symm

/-- Two fans with the density. -/
def fans (Φ : FanSpace T Z) : Measure (Z × Z) := (Φ.law.prod Φ.law).withDensity fun z => unitWeight (rootsAt Φ z)

theorem fans_roots (h : IsFan Φ) (h0 : Φ.start = none) : (fans Φ).map (rootsAt Φ) = raw := by
  rw [fans, density_map _ (rootsAt_measurable h h0) unitWeight_measurable, rootsAt_law h h0, raw]

theorem fans_mass (h : IsFan Φ) (h0 : Φ.start = none) : fans Φ univ = raw univ := by
  rw [← fans_roots h h0, Measure.map_apply (rootsAt_measurable h h0) .univ, preimage_univ]

/-- Length and pair of fans. -/
def withLength (Φ : FanSpace T Z) (z : Z × Z) : ℝ × (Bool → Z) := (P494.scaleOf (rootsAt Φ z), putSide false z.1 z.2)

theorem withLength_measurable (h : IsFan Φ) (h0 : Φ.start = none) : Measurable (withLength Φ) :=
  (scale_measurable.comp (rootsAt_measurable h h0)).prodMk (putSide_measurable false)

/-- What does not read the sign. -/
theorem unitFans_map (h : IsFan Φ) (h0 : Φ.start = none) {E : Type} [MeasurableSpace E] {f : ℝ × (Bool → Z) → E} (hf : Measurable f) :
    (unitFans Φ).map (fun q => f q.2) = (S09.normalizedFinite (fans Φ)).map fun z => f (withLength Φ z) := by
  have hb := P659.fairBit_probability
  have p : IsProbabilityMeasure (S09.normalizedFinite (fans Φ)) := normalized_prob (fans_mass h h0 ▸ raw_mass) (fans_mass h h0 ▸ raw_finite)
  have m := withLength_measurable h h0
  have e : (unitFans Φ).map Prod.snd = (S09.normalizedFinite (fans Φ)).map (withLength Φ) := by
    change (fairBit.prod ((S09.normalizedFinite (fans Φ)).map (withLength Φ))).map Prod.snd = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  change (unitFans Φ).map (f ∘ Prod.snd) = _
  rw [← Measure.map_map hf measurable_snd, e, Measure.map_map hf m]; rfl

theorem unitFans_prob (h : IsFan Φ) (h0 : Φ.start = none) : IsProbabilityMeasure (unitFans Φ) := by
  have hb := P659.fairBit_probability
  have p : IsProbabilityMeasure (S09.normalizedFinite (fans Φ)) := normalized_prob (fans_mass h h0 ▸ raw_mass) (fans_mass h h0 ▸ raw_finite)
  have p' : IsProbabilityMeasure ((S09.normalizedFinite (fans Φ)).map (withLength Φ)) :=
    (Measure.isProbabilityMeasure_map_iff (withLength_measurable h h0).aemeasurable).2 p
  change IsProbabilityMeasure (fairBit.prod ((S09.normalizedFinite (fans Φ)).map (withLength Φ)))
  infer_instance

/-- **The two rooted disks.** -/
theorem area_exact (h : IsFan Φ) (h0 : Φ.start = none) : AreaExact Φ (unitFans Φ) := by
  have m := (rooted_law h h0).1
  have mf : Measurable fun u : ℝ × (Bool → Z) => (Φ.rooted (u.2 false) [], Φ.rooted (u.2 true) []) :=
    (m.comp ((measurable_pi_apply false).comp measurable_snd)).prodMk (m.comp ((measurable_pi_apply true).comp measurable_snd))
  have e := unitFans_map h h0 mf
  change (unitFans Φ).map (fun q => (Φ.rooted (q.2.2 false) [], Φ.rooted (q.2.2 true) [])) = _
  rw [e]
  change (S09.normalizedFinite (fans Φ)).map (rootsAt Φ) = _
  rw [normalized_map _ (rootsAt_measurable h h0), fans_roots h h0]; rfl

/-- The length and the first of two free fans have no other null sets than length and fan of a free pair. -/
theorem free_side (h : IsFan Φ) (h0 : Φ.start = none) {A : Set (ℝ × Z)} (hA : (mixedLength.prod Φ.law) A = 0) :
    ∀ᵐ z ∂Φ.law.prod Φ.law, (1 / Real.sqrt ((Φ.rooted z.1 []).totalArea + (Φ.rooted z.2 []).totalArea), z.1) ∉ A := by
  have p : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have pm := P1361.mixedLength_prob
  obtain ⟨m, e⟩ := rooted_law h h0
  obtain ⟨B, hAB, mB, hB⟩ := exists_measurable_superset_of_null hA
  have ma : Measurable fun z => (Φ.rooted z []).totalArea := P494.measurable_totalArea.comp m
  have mg : Measurable fun z : Z × Z => (1 / Real.sqrt ((Φ.rooted z.1 []).totalArea + (Φ.rooted z.2 []).totalArea), z.1) :=
    ((by fun_prop : Measurable fun x : ℝ => 1 / Real.sqrt x).comp ((ma.comp measurable_fst).add (ma.comp measurable_snd))).prodMk measurable_fst
  have h1 : ∀ᵐ z ∂Φ.law, mixedLength ((fun u => (u, z)) ⁻¹' B) = 0 := by
    rw [Measure.prod_apply_symm mB] at hB
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right mB)).1 hB
  have key : ∀ᵐ z ∂Φ.law.prod Φ.law, z ∈ (fun z : Z × Z => (1 / Real.sqrt ((Φ.rooted z.1 []).totalArea + (Φ.rooted z.2 []).totalArea), z.1)) ⁻¹' Bᶜ := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (mg mB.compl)).2 ?_
    filter_upwards [h1] with z hz
    have h2 := length_null (a := (Φ.rooted z []).totalArea) ENNReal.toReal_nonneg (length_large hz)
    have h3 : ∀ᵐ v ∂unitLaw.map LoopDisk.totalArea, 0 < v → 1 / Real.sqrt ((Φ.rooted z []).totalArea + v) ∉ (fun u => (u, z)) ⁻¹' B := area_ac.ae_le h2
    have h4 := ae_of_ae_map P494.measurable_totalArea.aemeasurable h3
    have h5 : ∀ᵐ y ∂unitLaw, 1 / Real.sqrt ((Φ.rooted z []).totalArea + y.totalArea) ∉ (fun u => (u, z)) ⁻¹' B := by
      filter_upwards [h4, P494.unit_pos] with y a b using a b
    exact ae_of_ae_map m.aemeasurable (e.symm ▸ h5)
  exact key.mono fun z hz hz' => hz (hAB hz')

/-- **Length and one side.** -/
theorem side_ac (h : IsFan Φ) (h0 : Φ.start = none) (s : Bool) : (unitFans Φ).map (fun q => (q.2.1, q.2.2 s)) ≪ mixedLength.prod Φ.law := by
  have p : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have mf : Measurable fun u : ℝ × (Bool → Z) => (u.1, u.2 s) := measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd)
  rw [unitFans_map h h0 mf]
  refine Measure.AbsolutelyContinuous.mk fun A mA hA => ?_
  refine (Measure.map_apply (mf.comp (withLength_measurable h h0)) mA).trans ?_
  refine ((normalized_ac _).trans (withDensity_absolutelyContinuous _ _)) (measure_eq_zero_iff_ae_notMem.2 ?_)
  have h1 := free_side h h0 hA
  cases s
  · exact h1
  · have h2 := (Measure.measurePreserving_swap (μ := Φ.law) (ν := Φ.law)).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with z hz hz'
    refine hz ?_
    rw [Prod.fst_swap, Prod.snd_swap, add_comm]
    exact hz'

/-- **The clauses of `UnitCore`.** -/
theorem unit_core (h : IsFan Φ) (h0 : Φ.start = none) : UnitCore Φ (unitFans Φ) := by
  have mR := rootsOf_measurable h h0
  have e := area_exact h h0
  have e' : (unitFans Φ).map (rootsOf Φ) = S09.normalizedFinite raw := e
  have hsmall : (unitFans Φ).map (rootsOf Φ) ≪ twoDisks := by rw [e']; exact (normalized_ac _).trans (withDensity_absolutelyContinuous _ _)
  refine ⟨unitFans_prob h h0, ?_, side_ac h h0, hsmall, by rw [e']; exact raw_large.trans (ac_normalized raw_finite)⟩
  -- the length is the scale at which the two disks have area one
  have hl : ∀ᵐ q ∂unitFans Φ, q.2.1 = P494.scaleOf (rootsOf Φ q) := by
    have m := (rooted_law h h0).1
    have m2 : Measurable fun u : ℝ × (Bool → Z) => (u.1, P494.scaleOf (Φ.rooted (u.2 false) [], Φ.rooted (u.2 true) [])) :=
      measurable_fst.prodMk (scale_measurable.comp ((m.comp ((measurable_pi_apply false).comp measurable_snd)).prodMk (m.comp ((measurable_pi_apply true).comp measurable_snd))))
    have h1 := unitFans_map h h0 m2
    have hd : MeasurableSet {v : ℝ × ℝ | v.1 = v.2} := measurableSet_eq_fun measurable_fst measurable_snd
    have h2 : ∀ᵐ v ∂(unitFans Φ).map (fun q => (q.2.1, P494.scaleOf (Φ.rooted (q.2.2 false) [], Φ.rooted (q.2.2 true) []))), v.1 = v.2 := by
      rw [h1]
      exact (ae_map_iff (m2.comp (withLength_measurable h h0)).aemeasurable hd).2 (ae_of_all _ fun z => rfl)
    exact ae_of_ae_map (m2.comp measurable_snd).aemeasurable h2
  have hpos : ∀ᵐ y ∂twoDisks, 0 < y.1.totalArea ∧ 0 < y.2.totalArea :=
    (Measure.quasiMeasurePreserving_fst.ae P494.unit_pos).and (Measure.quasiMeasurePreserving_snd.ae P494.unit_pos)
  filter_upwards [hl, ae_of_ae_map mR.aemeasurable (hsmall.ae_le hpos)] with q a1 a2
  rw [a1]; exact P494.scale_total a2.1 a2.2

end fans

/-- **The task.** -/
theorem Gap3_of : CriticalFK.H23.Gap3 := fun _ _ _ _ _ _ _ _ h h0 => ⟨unit_core h h0, area_exact h h0⟩

end CriticalFK.P1908
#print axioms CriticalFK.P1908.Gap3_of
#check (CriticalFK.P1908.Gap3_of : CriticalFK.H23.Gap3)
