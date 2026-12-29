import CriticalFK.P1699Kernel

/-! P1699: the joint law of the pair of fans and the reweighted cut record with the same rooted disks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1699
open ST3 S08 S48 P495 I01 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem fairBit_prob : IsProbabilityMeasure fairBit := ⟨by
  simp only [fairBit, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1⟩

theorem coreLaw_prob (h : IsFan Φ) : IsProbabilityMeasure (coreLaw Φ) := by
  have h1 := fairBit_prob
  have h2 := P1361.mixedLength_prob
  have h3 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  unfold coreLaw pairFanLaw; infer_instance

/-- Common length and root disks are independent. -/
theorem core_law (h : IsFan Φ) (h0 : Φ.start = none) :
    (coreLaw Φ).map (fun q => (q.2.1, rootsOf Φ q)) = mixedLength.prod twoDisks := by
  have h1 := fairBit_prob
  have h2 := P1361.mixedLength_prob
  have h3 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  obtain ⟨m, e⟩ := rooted_law h h0
  have m1 : Measurable fun z : Bool → Z => (z false, z true) := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  have m2 : Measurable fun z : Z × Z => (Φ.rooted z.1 [], Φ.rooted z.2 []) := (m.comp measurable_fst).prodMk (m.comp measurable_snd)
  have e1 : (Measure.pi fun _ : Bool => Φ.law).map (fun z => (Φ.rooted (z false) [], Φ.rooted (z true) [])) = twoDisks := by
    have e2 : (Measure.pi fun _ : Bool => Φ.law).map (fun z => (z false, z true)) = Φ.law.prod Φ.law := P494.pi_bool _
    calc _ = ((Measure.pi fun _ : Bool => Φ.law).map (fun z => (z false, z true))).map
          (fun z : Z × Z => (Φ.rooted z.1 [], Φ.rooted z.2 [])) := (Measure.map_map m2 m1).symm
      _ = _ := by
        rw [e2]
        have := (Measure.map_prod_map Φ.law Φ.law m m).symm
        rw [e] at this; exact this
  have e3 : (coreLaw Φ).map Prod.snd = pairFanLaw Φ := by
    unfold coreLaw pairFanLaw
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have m3 : Measurable fun z : Bool → Z => (Φ.rooted (z false) [], Φ.rooted (z true) []) := m2.comp m1
  have m4 : Measurable fun q : ℝ × (Bool → Z) => (q.1, (Φ.rooted (q.2 false) [], Φ.rooted (q.2 true) [])) :=
    measurable_fst.prodMk (m3.comp measurable_snd)
  calc _ = ((coreLaw Φ).map Prod.snd).map (fun q : ℝ × (Bool → Z) => (q.1, (Φ.rooted (q.2 false) [], Φ.rooted (q.2 true) []))) :=
        (Measure.map_map m4 measurable_snd).symm
    _ = _ := by
      rw [e3, ← e1]
      have := (Measure.map_prod_map mixedLength (Measure.pi fun _ : Bool => Φ.law) measurable_id m3).symm
      rw [Measure.map_id] at this
      exact this

theorem roots_law (h : IsFan Φ) (h0 : Φ.start = none) : (coreLaw Φ).map (rootsOf Φ) = twoDisks := by
  have h2 := P1361.mixedLength_prob
  have hm := rootsOf_measurable h h0
  have e := congrArg (fun μ : Measure (ℝ × (LoopDisk × LoopDisk)) => μ.map Prod.snd) (core_law h h0)
  simp only [Measure.map_snd_prod, measure_univ, one_smul] at e
  rw [Measure.map_map measurable_snd ((by fun_prop : Measurable fun q : Core Z => q.2.1).prodMk hm)] at e
  exact e

theorem length_positive (h : IsFan Φ) (h0 : Φ.start = none) : ∀ᵐ q ∂coreLaw Φ, 0 < q.2.1 := by
  have hm := rootsOf_measurable h h0
  have h1 : ∀ᵐ s ∂mixedLength, 0 < s := by
    unfold mixedLength S09.normalizedFinite
    refine Measure.ae_smul_measure ?_ _
    rw [ae_withDensity_iff (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)]
    refine ae_of_all _ fun s hs => ?_
    by_contra hc
    exact hs (ite_eq_right hc)
  have h2 : ∀ᵐ v ∂(coreLaw Φ).map (fun q => (q.2.1, rootsOf Φ q)), 0 < v.1 := by
    rw [core_law h h0]; exact Measure.quasiMeasurePreserving_fst.ae h1
  exact ae_of_ae_map ((by fun_prop : Measurable fun q : Core Z => q.2.1).prodMk hm).aemeasurable h2

/-! The conditional law. `hκ`: the disks and κ give ρ. -/

section disintegration
variable {ρ : Measure (CutRecord × ℝ)} [IsProbabilityMeasure ρ] {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ]
  (hκ : twoDisks ⊗ₘ κ = ρ.map fun x => (diskPair x, x))
include hκ

omit [IsProbabilityMeasure ρ] in
theorem pair_lintegral {G : CutRecord × ℝ → ℝ≥0∞} (hG : Measurable G) : ∫⁻ y, ∫⁻ x, G x ∂κ y ∂twoDisks = ∫⁻ x, G x ∂ρ := by
  have m : Measurable fun x : CutRecord × ℝ => (diskPair x, x) := diskPair_measurable.prodMk measurable_id
  have e := congrArg (fun μ => ∫⁻ v, G v.2 ∂μ) hκ
  change ∫⁻ v, G v.2 ∂(twoDisks ⊗ₘ κ) = ∫⁻ v, G v.2 ∂ρ.map (fun x => (diskPair x, x)) at e
  rw [Measure.lintegral_compProd (f := fun v : (LoopDisk × LoopDisk) × CutRecord × ℝ => G v.2) (hG.comp measurable_snd),
    lintegral_map (f := fun v : (LoopDisk × LoopDisk) × CutRecord × ℝ => G v.2) (hG.comp measurable_snd) m] at e
  exact e

theorem fibre_iff {S : Set (CutRecord × ℝ)} (hS : MeasurableSet S) : (∀ᵐ y ∂twoDisks, ∀ᵐ x ∂κ y, x ∈ S) ↔ ∀ᵐ x ∂ρ, x ∈ S := by
  have e := pair_lintegral hκ (G := Sᶜ.indicator 1) (measurable_one.indicator hS.compl)
  simp only [lintegral_indicator_one hS.compl] at e
  have hm : Measurable fun y => κ y Sᶜ := Kernel.measurable_coe κ hS.compl
  have e1 : (∀ᵐ y ∂twoDisks, ∀ᵐ x ∂κ y, x ∈ S) ↔ ∫⁻ y, κ y Sᶜ ∂twoDisks = 0 := (lintegral_eq_zero_iff hm).symm
  rw [e1, e]; rfl

theorem fibre_ae {p : CutRecord × ℝ → Prop} (hp : ∀ᵐ x ∂ρ, p x) : ∀ᵐ y ∂twoDisks, ∀ᵐ x ∂κ y, p x := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h1 := (fibre_iff hκ hNm.compl).2 (measure_eq_zero_iff_ae_notMem.1 hN0)
  exact h1.mono fun y hy => hy.mono fun x hx => by_contra fun hc => hx (hN hc)

omit [IsProbabilityMeasure ρ] in
theorem fibre_disks : ∀ᵐ y ∂twoDisks, ∀ᵐ x ∂κ y, diskPair x = y := by
  have := P494.standard_loops
  have m : Measurable fun x : CutRecord × ℝ => (diskPair x, x) := diskPair_measurable.prodMk measurable_id
  have hS : MeasurableSet {v : (LoopDisk × LoopDisk) × CutRecord × ℝ | diskPair v.2 = v.1} :=
    measurableSet_eq_fun (diskPair_measurable.comp measurable_snd) measurable_fst
  refine (Measure.ae_compProd_iff hS).1 ?_
  rw [hκ]
  exact (ae_map_iff m.aemeasurable hS).2 (ae_of_all _ fun x => rfl)

/-- Length and record are independent. -/
theorem length_record (h : IsFan Φ) (h0 : Φ.start = none) {S : Set (ℝ × CutRecord × ℝ)} (hS : MeasurableSet S) :
    (∀ᵐ q ∂coreLaw Φ, ∀ᵐ x ∂κ (rootsOf Φ q), (q.2.1, x) ∈ S) ↔ ∀ᵐ s ∂mixedLength, ∀ᵐ x ∂ρ, (s, x) ∈ S := by
  have h2 := P1361.mixedLength_prob
  have m : Measurable fun q : Core Z => (q.2.1, rootsOf Φ q) := (by fun_prop : Measurable fun q : Core Z => q.2.1).prodMk (rootsOf_measurable h h0)
  let A : Set (ℝ × (LoopDisk × LoopDisk)) := {v | κ v.2 (Prod.mk v.1 ⁻¹' Sᶜ) = 0}
  have hA : MeasurableSet A := by
    have k : MeasurableSet {v : (ℝ × (LoopDisk × LoopDisk)) × (CutRecord × ℝ) | (v.1.1, v.2) ∈ Sᶜ} :=
      (by fun_prop : Measurable fun v : (ℝ × (LoopDisk × LoopDisk)) × (CutRecord × ℝ) => (v.1.1, v.2)) hS.compl
    exact (Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.snd measurable_snd) k) (measurableSet_singleton 0)
  have e1 : (∀ᵐ q ∂coreLaw Φ, ∀ᵐ x ∂κ (rootsOf Φ q), (q.2.1, x) ∈ S) ↔ ∀ᵐ v ∂mixedLength.prod twoDisks, v ∈ A := by
    rw [← core_law h h0]
    exact (ae_map_iff m.aemeasurable hA).symm
  refine (e1.trans (Measure.ae_prod_iff_ae_ae hA)).trans ?_
  exact eventually_congr (ae_of_all _ fun s => fibre_iff hκ (measurable_prodMk_left hS))

/-- The law of record and frame. -/
theorem draw_law (h : IsFan Φ) (h0 : Φ.start = none) :
    (coreLaw Φ ⊗ₘ (allK κ).comap (rootsOf Φ) (rootsOf_measurable h h0)).map (fun w => w.2.1) =
      ρ ⊗ₘ redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop) := by
  have hp := coreLaw_prob h
  have mR := rootsOf_measurable h h0
  have fρ : IsFiniteMeasure ρ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  have sρ : SigmaFinite ρ := IsFiniteMeasure.toSigmaFinite ρ
  have s2 : SFinite ρ := inferInstance
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : Measurable fun w : Core Z × Draw × Marks => w.2.1 := by fun_prop
  rw [lintegral_map hf hm, Measure.lintegral_compProd hf]
  refine (Measure.lintegral_compProd (hf.comp hm)).trans ?_
  have g1 : Measurable fun x : CutRecord × ℝ => ∫⁻ p, f (x, p) ∂redMarks x.1.1 :=
    hf.lintegral_kernel_prod_right' (κ := redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop))
  have g2 : Measurable fun y => ∫⁻ x, ∫⁻ p, f (x, p) ∂redMarks x.1.1 ∂κ y := Measurable.lintegral_kernel g1
  refine Eq.trans ?_ (pair_lintegral hκ g1)
  have e1 : ∫⁻ y, ∫⁻ x, ∫⁻ p, f (x, p) ∂redMarks x.1.1 ∂κ y ∂twoDisks =
      ∫⁻ q, ∫⁻ x, ∫⁻ p, f (x, p) ∂redMarks x.1.1 ∂κ (rootsOf Φ q) ∂coreLaw Φ := by
    rw [← roots_law h h0]; exact lintegral_map g2 mR
  refine Eq.trans ?_ e1.symm
  refine lintegral_congr fun q => ?_
  refine (allK_lintegral κ (rootsOf Φ q) (f := fun v => f v.1) (hf.comp measurable_fst)).trans ?_
  simp only [lintegral_const, measure_univ, mul_one]
  exact drawK_lintegral κ _ hf

end disintegration

theorem allK_ae {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ] {y : LoopDisk × LoopDisk} {p : CutRecord × ℝ → Prop}
    (hp : ∀ᵐ x ∂κ y, p x) : ∀ᵐ v ∂allK κ y, p v.1.1 := by
  have e1 : (allK κ y).map Prod.fst = drawK κ y := by
    rw [← Kernel.fst_apply]; unfold allK; rw [Kernel.fst_compProd]
  have e2 : (drawK κ y).map Prod.fst = κ y := by
    rw [← Kernel.fst_apply]; unfold drawK; rw [Kernel.fst_compProd]
  rw [← e2] at hp
  have h2 := ae_of_ae_map measurable_fst.aemeasurable hp
  rw [← e1] at h2
  exact ae_of_ae_map measurable_fst.aemeasurable h2

end CriticalFK.P1699
#print axioms CriticalFK.P1699.length_record
#print axioms CriticalFK.P1699.draw_law
#print axioms CriticalFK.P1699.fibre_disks
#print axioms CriticalFK.P1699.allK_ae
