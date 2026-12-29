import CriticalFK.S48DefsSphere
import CriticalFK.P191OneSide
import CriticalFK.P161RingWords
import CriticalFK.P81DiskLaw
import CriticalFK.P75SpectralIdentification
import CriticalFK.P73Proofs
import CriticalFK.P494Couple

/-! P494, the finite half of one cell: the law of a cut at exact volume, with the filling of the hole of the first disk drawn last. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S48 S03

/-! ### General kernels -/

/-- The first marginal of a kernel product on an event. -/
theorem fst_restrict {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {S : Set (α × β)} (hS : MeasurableSet S) : ((μ ⊗ₘ κ).restrict S).map Prod.fst = μ.withDensity fun x => κ x (Prod.mk x ⁻¹' S) := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA), withDensity_apply _ hA,
    Measure.compProd_apply ((measurable_fst hA).inter hS), ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    congr 1; ext y; simp [hx]
  · rw [indicator_of_notMem hx]
    convert measure_empty (μ := κ x)
    ext y; simp [hx]

/-! ### The laws -/

instance disk_probability (p : ℕ) : IsProbabilityMeasure (criticalDisk p) :=
  P81.disk_probability (P75.U3_criticalDisk_of P73.E3_3_of) p

instance word_probability (k l : ℕ) : IsProbabilityMeasure (ringWordLaw k l) := by
  constructor
  have h : (Fintype.card (RingWord k l) : ℝ≥0∞) ≠ 0 := by
    rw [P161.card_ringWord]; exact_mod_cast (Nat.choose_pos (Nat.le_add_right k l)).ne'
  rw [ringWordLaw, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _)

instance tape_probability : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

/-- The critical disk as a filling. -/
def fillLaw (k : ℕ) : Measure S08.Filling := (criticalDisk k).map (Sigma.mk k : Disk k → S08.Filling)

theorem measurable_toFilling (k : ℕ) : Measurable (Sigma.mk k : Disk k → S08.Filling) := fun _ _ => trivial

instance fill_probability (k : ℕ) : IsProbabilityMeasure (fillLaw k) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_toFilling k).aemeasurable).2 inferInstance

instance finite_probability (k : ℕ) : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; exact inferInstanceAs (IsProbabilityMeasure ((fillLaw k).prod tapeLaw))

theorem finite_fst (k : ℕ) : (finiteLaw k).map Prod.fst = fillLaw k := by
  have : (finiteLaw k).map Prod.fst = ((fillLaw k).prod tapeLaw).map Prod.fst := rfl
  rw [this, Measure.map_fst_prod, measure_univ, one_smul]

/-- All fillings, by perimeter. -/
def fillK : Kernel ℕ S08.Filling := ⟨fillLaw, .of_discrete⟩
instance : IsMarkovKernel fillK := ⟨fun p => fill_probability p⟩

theorem filled_eq {X : Type} [MeasurableSpace X] (ρ : Measure X) [SFinite ρ] {p : X → ℕ} (hp : Measurable p) :
    filled ρ p = ρ ⊗ₘ (fillK.comap p hp) := by
  rw [Measure.compProd_eq_comp_prod, filled]
  refine congrArg (Measure.bind ρ) (funext fun o => ?_)
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
  change (criticalDisk (p o)).map _ = (fillLaw (p o)).map (Prod.mk o)
  rw [fillLaw, Measure.map_map measurable_prodMk_left (measurable_toFilling _)]
  rfl

/-- Volume of a filling. -/
def vol (D : S08.Filling) : ℕ := diskVolume D.2

theorem measurable_vol : Measurable vol := fun _ _ => trivial

theorem fill_volume (p : ℕ) (j : ℤ) : fillLaw p {C | (vol C : ℤ) = j} = ENNReal.ofReal (volumeMass p j) := by
  rw [fillLaw, Measure.map_apply (measurable_toFilling p) trivial]
  exact P191.volume_point p j

/-- A filling as a disk of perimeter `k`. -/
def asDisk (k : ℕ) (D : S08.Filling) : Disk k := if h : D.1 = k then h ▸ D.2 else Classical.choice (nonempty_of_isProbabilityMeasure (criticalDisk k))

theorem asDisk_mk (k : ℕ) (D : Disk k) : asDisk k ⟨k, D⟩ = D := dite_eq_left rfl

theorem asDisk_spec {k : ℕ} {D : S08.Filling} (h : D.1 = k) : (⟨k, asDisk k D⟩ : S08.Filling) = D := by
  obtain ⟨p, D⟩ := D
  change p = k at h
  subst h
  rw [asDisk_mk]

theorem fill_perimeter (k : ℕ) : ∀ᵐ D ∂fillLaw k, D.1 = k := by
  rw [fillLaw, ae_map_iff (measurable_toFilling k).aemeasurable trivial]
  exact ae_of_all _ fun _ => rfl

/-- The code of a word and two fillings. -/
def codeOf (k l : ℕ) (w : RingWord k l) (D E : S08.Filling) : P191.CutCode := ⟨(k, l), w, (asDisk k D, asDisk l E)⟩

theorem measurable_codeOf (k l : ℕ) : Measurable fun q : RingWord k l × (S08.Filling × S08.Filling) => codeOf k l q.1 q.2.1 q.2.2 := by
  let c : RingWord k l × (Disk k × Disk l) → P191.CutCode := fun q => ⟨(k, l), q⟩
  have m0 : Measurable c := .of_discrete
  have mk : Measurable (asDisk k) := fun _ _ => trivial
  have ml : Measurable (asDisk l) := fun _ _ => trivial
  exact m0.comp (measurable_fst.prodMk ((mk.comp measurable_snd.fst).prodMk (ml.comp measurable_snd.snd)))

/-- The part of the cut law with perimeters `k`, `l`, without the base weight. -/
def cellCode (n k l : ℕ) : Measure P191.CutCode :=
  (n : ℝ≥0∞) • ((ringFillings k l).restrict {q | q.2 ∈ volumeConstraint n k l}).map (Sigma.mk (k, l))

theorem cellCode_eq (n k l : ℕ) : cellCode n k l =
    ((n : ℝ≥0∞) • ((ringWordLaw k l).prod ((fillLaw k).prod (fillLaw l))).restrict {q | k + l + vol q.2.1 + vol q.2.2 = 2 * n}).map
      fun q => codeOf k l q.1 q.2.1 q.2.2 := by
  have m1 := measurable_codeOf k l
  have mS : MeasurableSet {q : RingWord k l × (S08.Filling × S08.Filling) | k + l + vol q.2.1 + vol q.2.2 = 2 * n} :=
    measurableSet_eq_fun (((measurable_vol.comp measurable_snd.fst).const_add (k + l)).add (measurable_vol.comp measurable_snd.snd)) measurable_const
  let φ : RingWord k l × (Disk k × Disk l) → RingWord k l × (S08.Filling × S08.Filling) := Prod.map id (Prod.map (Sigma.mk k) (Sigma.mk l))
  have mφ : Measurable φ := measurable_id.prodMap ((measurable_toFilling k).prodMap (measurable_toFilling l))
  have e : (ringWordLaw k l).prod ((fillLaw k).prod (fillLaw l)) = (ringFillings k l).map φ := by
    rw [ringFillings, independentDisks, fillLaw, fillLaw, Measure.map_prod_map _ _ (measurable_toFilling k) (measurable_toFilling l)]
    conv_lhs => rw [← Measure.map_id (μ := ringWordLaw k l)]
    rw [Measure.map_prod_map _ _ measurable_id ((measurable_toFilling k).prodMap (measurable_toFilling l))]
  rw [cellCode, e, Measure.map_smul _ m1.aemeasurable, Measure.restrict_map mφ mS, Measure.map_map m1 mφ]
  have e1 : {q : RingWord k l × (Disk k × Disk l) | q.2 ∈ volumeConstraint n k l} =
      φ ⁻¹' {q | k + l + vol q.2.1 + vol q.2.2 = 2 * n} := by
    ext q
    change (diskVolume q.2.1 : ℤ) + diskVolume q.2.2 = remainingVolume n k l ↔ k + l + diskVolume q.2.1 + diskVolume q.2.2 = 2 * n
    unfold remainingVolume; omega
  have e2 : ((fun q : RingWord k l × (S08.Filling × S08.Filling) => codeOf k l q.1 q.2.1 q.2.2) ∘ φ) = @Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) (k, l) := by
    funext q
    simp [φ, codeOf, asDisk_mk]
  rw [e1, e2]

/-! ### The outside with the filling drawn last -/

variable {Ω : Type} [MeasurableSpace Ω]

abbrev FinBase (O : Outside Ω) (k l : ℕ) := RingWord k l × (O.Out × FDisk)

def finBase (O : Outside Ω) (k l : ℕ) : Measure (FinBase O k l) := (ringWordLaw k l).prod (O.law.prod (finiteLaw l))

/-- The exact total volume. -/
def Exactly (O : Outside Ω) (n k l : ℕ) : Set (FinBase O k l × S08.Filling) := {z | k + l + (O.N z.1.2.1 + vol z.2) + vol z.1.2.2.1 = 2 * n}

omit [MeasurableSpace Ω] in
theorem measurable_exactly {O : Outside Ω} (hN : Measurable O.N) (n k l : ℕ) : MeasurableSet (Exactly O n k l) :=
  measurableSet_eq_fun ((((hN.comp measurable_fst.snd.fst).add (measurable_vol.comp measurable_snd)).const_add (k + l)).add
    (measurable_vol.comp measurable_fst.snd.snd.fst)) measurable_const

def holeK (O : Outside Ω) (hp : Measurable O.p) (k l : ℕ) : Kernel (FinBase O k l) S08.Filling := fillK.comap (fun x => O.p x.2.1) (hp.comp measurable_snd.fst)

instance (O : Outside Ω) (hp : Measurable O.p) (k l : ℕ) : IsMarkovKernel (holeK O hp k l) := by unfold holeK; infer_instance

/-- The finite half, before the normalization by the scale. -/
def finHalf (O : Outside Ω) (hp : Measurable O.p) (n k l : ℕ) : Measure (FinBase O k l × S08.Filling) :=
  (n : ℝ≥0∞) • (finBase O k l ⊗ₘ holeK O hp k l).restrict (Exactly O n k l)

/-- The density of the outside in the exact law. -/
def finDensity (O : Outside Ω) (n k l : ℕ) (x : FinBase O k l) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ) * volumeMass (O.p x.2.1) (2 * (n : ℤ) - (k + l + O.N x.2.1 + vol x.2.2.1 : ℕ)))

omit [MeasurableSpace Ω] in
theorem finHalf_fst (O : Outside Ω) [IsProbabilityMeasure O.law] (hp : Measurable O.p) (hN : Measurable O.N) (n k l : ℕ) :
    (finHalf O hp n k l).map Prod.fst = (finBase O k l).withDensity (finDensity O n k l) := by
  have : IsProbabilityMeasure (finBase O k l) := by unfold finBase; infer_instance
  rw [finHalf, Measure.map_smul _ measurable_fst.aemeasurable, fst_restrict _ _ (measurable_exactly hN n k l),
    ← withDensity_smul' _ _ (ENNReal.natCast_ne_top n)]
  congr 1; funext x
  rw [Pi.smul_apply, smul_eq_mul, finDensity, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ← fill_volume]
  congr 1
  change fillLaw (O.p x.2.1) _ = _
  congr 1; ext C
  simp only [Exactly, mem_preimage, mem_ofPred_eq]
  omega

/-- The code of the finite half. -/
def finCode (O : Outside Ω) (k l : ℕ) (z : FinBase O k l × S08.Filling) : P191.CutCode := codeOf k l z.1.1 (O.fill z.1.2.1 z.2) z.1.2.2.1

/-- What `Outside.Good` says about the filled outside. -/
def FillGood (O : Outside Ω) (k : ℕ) : Prop := ∀ᵐ o ∂O.law, (O.N o + O.p o) % 2 = k % 2 ∧ ∀ C : S08.Filling, C.1 = O.p o →
    (O.fill o C).1 = k ∧ diskVolume (O.fill o C).2 = O.N o + diskVolume C.2

omit [MeasurableSpace Ω] in
theorem finHalf_facts {O : Outside Ω} [IsProbabilityMeasure O.law] (hp : Measurable O.p) (hN : Measurable O.N) (hf : Measurable (Function.uncurry O.fill))
    {k : ℕ} (hg : FillGood O k) (l : ℕ) : ∀ᵐ z ∂finBase O k l ⊗ₘ holeK O hp k l, z.2.1 = O.p z.1.2.1 ∧
      (O.fill z.1.2.1 z.2).1 = k ∧ vol (O.fill z.1.2.1 z.2) = O.N z.1.2.1 + vol z.2 := by
  have : IsProbabilityMeasure (finBase O k l) := by unfold finBase; infer_instance
  have mf : Measurable fun z : FinBase O k l × S08.Filling => O.fill z.1.2.1 z.2 := hf.comp (measurable_fst.snd.fst.prodMk measurable_snd)
  have m1 : Measurable fun D : S08.Filling => D.1 := fun _ _ => trivial
  have mS : MeasurableSet {z : FinBase O k l × S08.Filling | z.2.1 = O.p z.1.2.1 ∧ (O.fill z.1.2.1 z.2).1 = k ∧
      vol (O.fill z.1.2.1 z.2) = O.N z.1.2.1 + vol z.2} :=
    (measurableSet_eq_fun (m1.comp measurable_snd) (hp.comp measurable_fst.snd.fst)).inter
      ((measurableSet_eq_fun (m1.comp mf) measurable_const).inter
        (measurableSet_eq_fun (measurable_vol.comp mf) ((hN.comp measurable_fst.snd.fst).add (measurable_vol.comp measurable_snd))))
  refine (Measure.ae_compProd_iff mS).2 ?_
  have h1 : ∀ᵐ x ∂finBase O k l, ∀ C : S08.Filling, C.1 = O.p x.2.1 →
      (O.fill x.2.1 C).1 = k ∧ diskVolume (O.fill x.2.1 C).2 = O.N x.2.1 + diskVolume C.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (hg.mono fun o ho => ho.2))
  filter_upwards [h1] with x hx
  exact (fill_perimeter (O.p x.2.1)).mono fun C hC => ⟨hC, hx C hC⟩

omit [MeasurableSpace Ω] in
/-- The finite half has the law of the cut. -/
theorem finHalf_code {O : Outside Ω} [IsProbabilityMeasure O.law] (hp : Measurable O.p) (hN : Measurable O.N) (hf : Measurable (Function.uncurry O.fill))
    {k : ℕ} (hg : FillGood O k) (hl : (filled O.law O.p).map (Function.uncurry O.fill) = fillLaw k) (n l : ℕ) :
    (finHalf O hp n k l).map (finCode O k l) = cellCode n k l := by
  have : IsProbabilityMeasure (finBase O k l) := by unfold finBase; infer_instance
  have mf : Measurable fun z : FinBase O k l × S08.Filling => O.fill z.1.2.1 z.2 := hf.comp (measurable_fst.snd.fst.prodMk measurable_snd)
  let ψ : FinBase O k l × S08.Filling → RingWord k l × (S08.Filling × S08.Filling) := fun z => (z.1.1, (O.fill z.1.2.1 z.2, z.1.2.2.1))
  have mψ : Measurable ψ := measurable_fst.fst.prodMk (mf.prodMk measurable_fst.snd.snd.fst)
  have m1 := measurable_codeOf k l
  have mS : MeasurableSet {q : RingWord k l × (S08.Filling × S08.Filling) | k + l + vol q.2.1 + vol q.2.2 = 2 * n} :=
    measurableSet_eq_fun (((measurable_vol.comp measurable_snd.fst).const_add (k + l)).add (measurable_vol.comp measurable_snd.snd)) measurable_const
  -- the law without the constraint
  have key : (finBase O k l ⊗ₘ holeK O hp k l).map ψ = (ringWordLaw k l).prod ((fillLaw k).prod (fillLaw l)) := by
    refine Measure.ext_of_lintegral _ fun H hH => ?_
    have mH : Measurable fun z : FinBase O k l × S08.Filling => H (ψ z) := hH.comp mψ
    rw [lintegral_map hH mψ, Measure.lintegral_compProd mH, finBase]
    have mI : Measurable fun x : FinBase O k l => ∫⁻ C, H (ψ (x, C)) ∂holeK O hp k l x := Measurable.lintegral_kernel_prod_right' mH
    rw [lintegral_prod _ mI.aemeasurable, lintegral_prod _ hH.aemeasurable]
    refine lintegral_congr fun w => ?_
    have mHw : Measurable fun q : S08.Filling × S08.Filling => H (w, q) := hH.comp measurable_prodMk_left
    have mIw : Measurable fun y : O.Out × FDisk => ∫⁻ C, H (ψ ((w, y), C)) ∂holeK O hp k l (w, y) := mI.comp measurable_prodMk_left
    rw [lintegral_prod_symm (fun y : O.Out × FDisk => ∫⁻ C, H (ψ ((w, y), C)) ∂holeK O hp k l (w, y)) mIw.aemeasurable,
      lintegral_prod_symm (fun q : S08.Filling × S08.Filling => H (w, q)) mHw.aemeasurable, ← finite_fst l]
    have mR : Measurable fun E : S08.Filling => ∫⁻ D, H (w, (D, E)) ∂fillLaw k :=
      Measurable.lintegral_prod_left' mHw
    rw [lintegral_map mR measurable_fst]
    refine lintegral_congr fun E => ?_
    have mHE : Measurable fun D : S08.Filling => H (w, (D, E.1)) := mHw.comp measurable_prodMk_right
    have mU : Measurable (Function.uncurry O.fill) := hf
    have mG : Measurable fun x : O.Out × S08.Filling => H (w, (Function.uncurry O.fill x, E.1)) := mHE.comp mU
    rw [← hl, lintegral_map mHE mU, filled_eq O.law hp, Measure.lintegral_compProd mG]
    rfl
  have e1 : (finHalf O hp n k l).map (finCode O k l) = ((finHalf O hp n k l).map ψ).map fun q => codeOf k l q.1 q.2.1 q.2.2 :=
    (Measure.map_map m1 mψ).symm
  have e2 : (finBase O k l ⊗ₘ holeK O hp k l).restrict (Exactly O n k l) = (finBase O k l ⊗ₘ holeK O hp k l).restrict
      (ψ ⁻¹' {q | k + l + vol q.2.1 + vol q.2.2 = 2 * n}) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [finHalf_facts hp hN hf hg l] with z hz
    refine propext ?_
    change k + l + (O.N z.1.2.1 + vol z.2) + vol z.1.2.2.1 = 2 * n ↔ k + l + vol (O.fill z.1.2.1 z.2) + vol z.1.2.2.1 = 2 * n
    rw [hz.2.2]
  rw [e1, cellCode_eq, ← key, finHalf, e2, Measure.map_smul _ mψ.aemeasurable, Measure.restrict_map mψ mS]

end CriticalFK.P494
