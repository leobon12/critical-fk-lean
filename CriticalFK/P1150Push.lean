import CriticalFK.P801LocalDefs
import CriticalFK.P801PairWitness
import CriticalFK.P1019Rigidity
import CriticalFK.P1150Mean

/-! Transfer of an admissible pair to the standard Borel space of two fields
and a countably generated flag. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1150
open S10 P801

theorem comap_exterior {Ω Ω' : Type} (U D : Window) (f : Ω' → Fld U) (ψ : Ω → Ω') :
    MeasurableSpace.comap ψ (exteriorRecord U D f) = exteriorRecord U D (fun ω => f (ψ ω)) := by
  unfold exteriorRecord
  rw [MeasurableSpace.comap_iSup]
  refine iSup_congr fun φ => ?_
  split_ifs
  · rw [MeasurableSpace.comap_comp]; rfl
  · exact MeasurableSpace.comap_bot

theorem factor {Ω Ω' Z : Type} [Nonempty Z] [MeasurableSpace Z] [StandardBorelSpace Z]
    (𝒢 : MeasurableSpace Ω') {ψ : Ω → Ω'} {g : Ω → Z}
    (hg : Measurable[MeasurableSpace.comap ψ 𝒢] g) : ∃ g' : Ω' → Z, Measurable[𝒢] g' ∧ g = g' ∘ ψ :=
  Measurable.exists_eq_measurable_comp (mY := 𝒢) hg

abbrev Code (U V : Window) : Type := Fld U × Fld V × (ℕ → Bool)

@[reducible] def codeFlags (U V : Window) : MeasurableSpace (Code U V) :=
  MeasurableSpace.comap (fun x => x.2.2) inferInstance

/-- The record of a test window on the code space. -/
@[reducible] def codeRecord (U V D : Window) : MeasurableSpace (Code U V) :=
  codeFlags U V ⊔ exteriorRecord U D (fun x => x.1) ⊔ exteriorRecord V D (fun x => x.2.1)

theorem codeFlags_le (U V : Window) :
    codeFlags U V ≤ (inferInstance : MeasurableSpace (Code U V)) :=
  (measurable_snd.comp measurable_snd).comap_le

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem push_markov {U V O : Window} {h : Ω → Fld U} {k : Ω → Fld V}
    (hh : Measurable h) (hk : Measurable k) {F : Ω → ℕ → Bool} (hF : Measurable F)
    {S : Set (ℕ → Bool)} (hS : MeasurableSet S) (hOU : O ≤ U)
    (hm : InteriorMarkov (MeasurableSpace.comap F inferInstance) P U V O h k (F ⁻¹' S)) :
    InteriorMarkov (codeFlags U V) (P.map fun ω => ((h ω, k ω, F ω) : Code U V)) U V O
      (fun x => x.1) (fun x => x.2.1) {x | x.2.2 ∈ S} := by
  intro D hD hDO
  let ψ : Ω → Code U V := fun ω => (h ω, k ω, F ω)
  have hψ : Measurable ψ := hh.prodMk (hk.prodMk hF)
  have hsb : StandardBorelSpace (Fld D) := LQGMetric.standardBorelSpace_distOn D
  have : Nonempty (Fld D) := ⟨0⟩
  have hDU : D ≤ U := (subset_closure.trans hDO).trans hOU
  have hc : MeasurableSpace.comap ψ (codeRecord U V D) = MeasurableSpace.comap F inferInstance ⊔
      exteriorRecord U D h ⊔ exteriorRecord V D k := by
    simp only [codeRecord, MeasurableSpace.comap_sup, comap_exterior, codeFlags, MeasurableSpace.comap_comp]
    rfl
  have ext_le : ∀ (W : Window) {f : Code U V → Fld W}, Measurable f →
      exteriorRecord W D f ≤ (inferInstance : MeasurableSpace (Code U V)) := by
    intro W f hf
    refine iSup_le fun φ => ?_
    split_ifs
    · exact ((LQGMetric.measurable_distOn_apply φ).comp hf).comap_le
    · exact bot_le
  have hrec : codeRecord U V D ≤ (inferInstance : MeasurableSpace (Code U V)) :=
    sup_le (sup_le (codeFlags_le U V) (ext_le U measurable_fst))
      (ext_le V (measurable_fst.comp measurable_snd))
  obtain ⟨g, hg, hharm⟩ := hm D hD hDO
  have hgm := hg.gm
  rw [← hc] at hgm
  obtain ⟨g', hg', rfl⟩ := factor (codeRecord U V D) hgm
  have hSm : MeasurableSet[codeRecord U V D] {x : Code U V | x.2.2 ∈ S} :=
    ((le_sup_left : codeFlags U V ≤ _).trans le_sup_left : codeFlags U V ≤ codeRecord U V D) _ ⟨S, hS, rfl⟩
  have hrm : Measurable fun x : Code U V => restrictField D x.1 :=
    (Lib.N2_3R.measurable_restrictField hDU).comp measurable_fst
  refine ⟨g', ⟨hrec, hrm, hg', measurable_const, hSm, ae_of_all _ fun _ _ => le_rfl,
    fun E hE hES φ => ?_⟩, ?_⟩
  · have hE' := hrec _ hE
    have hcm : Continuous fun a : ℝ => charGaussian a (greenCov (points D) φ φ) := by
      simp only [char_eq]; exact continuous_cis'.mul continuous_const
    have m1 : AEStronglyMeasurable (fun x : Code U V => cis (restrictField D x.1 φ))
        ((P.map ψ).restrict E) := (continuous_cis'.measurable.comp
      ((LQGMetric.measurable_distOn_apply φ).comp hrm)).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (fun x : Code U V =>
        charGaussian (g' x φ) (greenCov (points D) φ φ)) ((P.map ψ).restrict E) :=
      (hcm.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp
        (hg'.mono hrec le_rfl))).aestronglyMeasurable
    have hEc : MeasurableSet[MeasurableSpace.comap ψ (codeRecord U V D)] (ψ ⁻¹' E) := ⟨E, hE, rfl⟩
    rw [hc] at hEc
    have h1 := hg.cond (ψ ⁻¹' E) hEc (fun ω hω => hES hω) φ
    rw [Measure.restrict_map hψ hE'] at m1 m2 ⊢
    rw [integral_map hψ.aemeasurable m1, integral_map hψ.aemeasurable m2]
    exact h1
  · have hms : MeasurableSet {x : Code U V | x.2.2 ∈ S → HarmonicMean D (g' x)} := by
      have h1 : MeasurableSet {x : Code U V | x.2.2 ∈ S} := hrec _ hSm
      have h2 : MeasurableSet {x : Code U V | HarmonicMean D (g' x)} :=
        (hg'.mono hrec le_rfl) (measurableSet_harmonicMean D)
      have he : {x : Code U V | x.2.2 ∈ S → HarmonicMean D (g' x)} =
          {x | x.2.2 ∈ S}ᶜ ∪ {x | HarmonicMean D (g' x)} := by
        ext x; simp [imp_iff_not_or]
      rw [he]
      exact h1.compl.union h2
    exact (ae_map_iff hψ.aemeasurable hms).2 hharm

theorem measurableSet_aligned (U V O : Window) (hOU : O ≤ U) (hOV : O ≤ V) (d : ℝ) :
    MeasurableSet {p : Fld U × Fld V | restrictField O p.2 =
      P38.fieldHeightEquiv O d (restrictField O p.1)} := by
  have hsb : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  exact measurableSet_eq_fun ((Lib.N2_3R.measurable_restrictField hOV).comp measurable_snd)
    ((P38.fieldHeightEquiv O d).measurable.comp
      ((Lib.N2_3R.measurable_restrictField hOU).comp measurable_fst))

/-- The aligned lift with the prescribed shift, on the code space. -/
theorem push_aligned {U V O : Window} {h : Ω → Fld U} {k : Ω → Fld V}
    (hh : Measurable h) (hk : Measurable k) {F : Ω → ℕ → Bool} (hF : Measurable F)
    {S : Set (ℕ → Bool)} (hS : MeasurableSet S) (hOU : O ≤ U) (hOV : O ≤ V) (j : ℤ)
    (hal : ∀ ω, F ω ∈ S → restrictField O (k ω) =
      P38.fieldHeightEquiv O ((j : ℝ) * commonPeriod) (restrictField O (h ω))) :
    ∀ᵐ x ∂P.map fun ω => ((h ω, k ω, F ω) : Code U V), x.2.2 ∈ S → restrictField O x.2.1 =
      P38.fieldHeightEquiv O ((j : ℝ) * commonPeriod) (restrictField O x.1) := by
  have hψ : Measurable fun ω => ((h ω, k ω, F ω) : Code U V) := hh.prodMk (hk.prodMk hF)
  have m1 : Measurable fun x : Code U V => x.1 := measurable_fst
  have m2 : Measurable fun x : Code U V => x.2.1 := measurable_fst.comp measurable_snd
  have hms : MeasurableSet {x : Code U V | x.2.2 ∈ S → restrictField O x.2.1 =
      P38.fieldHeightEquiv O ((j : ℝ) * commonPeriod) (restrictField O x.1)} := by
    have he : {x : Code U V | x.2.2 ∈ S → restrictField O x.2.1 =
        P38.fieldHeightEquiv O ((j : ℝ) * commonPeriod) (restrictField O x.1)} =
        {x | x.2.2 ∈ S}ᶜ ∪ (fun x : Code U V => (x.1, x.2.1)) ⁻¹' {p | restrictField O p.2 =
          P38.fieldHeightEquiv O ((j : ℝ) * commonPeriod) (restrictField O p.1)} := by
      ext x; simp [imp_iff_not_or]
    rw [he]
    exact ((measurable_snd.comp measurable_snd) hS).compl.union
      ((m1.prodMk m2) (measurableSet_aligned U V O hOU hOV _))
  exact (ae_map_iff hψ.aemeasurable hms).2 (ae_of_all _ hal)

/-- The pair on the code space, with the canonical hierarchies. -/
theorem push_admissible (hF' : S43.U6_1a) [IsProbabilityMeasure P] {U V O : Window} {c d : ℝ}
    {h : Ω → Fld U} {k : Ω → Fld V} (hh : Measurable h) (hk : Measurable k)
    (hhl : P.map h = gffLaw U (fun _ => c)) (hkl : P.map k = gffLaw V (fun _ => d))
    {F : Ω → ℕ → Bool} (hF : Measurable F) {S : Set (ℕ → Bool)} (hS : MeasurableSet S)
    (hOU : O ≤ U) (hOV : O ≤ V) (j : ℤ)
    (hal : ∀ ω, F ω ∈ S → restrictField O (k ω) =
      P38.fieldHeightEquiv O ((j : ℝ) * commonPeriod) (restrictField O (h ω)))
    (hm : InteriorMarkov (MeasurableSpace.comap F inferInstance) P U V O h k (F ⁻¹' S)) :
    AdmissiblePair (MeasurableSpace.comap (fun x : Code U V => diskHierarchy U c x.1) inferInstance)
      (MeasurableSpace.comap (fun x : Code U V => diskHierarchy V d x.2.1) inferInstance)
      (codeFlags U V) (P.map fun ω => ((h ω, k ω, F ω) : Code U V)) U V O c d
      (fun x => x.1) (fun x => x.2.1) (fun x => diskHierarchy U c x.1)
      (fun x => diskHierarchy V d x.2.1) {x | x.2.2 ∈ S} := by
  have hψ : Measurable fun ω => ((h ω, k ω, F ω) : Code U V) := hh.prodMk (hk.prodMk hF)
  have m1 : Measurable fun x : Code U V => x.1 := measurable_fst
  have m2 : Measurable fun x : Code U V => x.2.1 := measurable_fst.comp measurable_snd
  have hT := measurable_diskHierarchy hF' U c
  have hR := measurable_diskHierarchy hF' V d
  have e1 : (P.map fun ω => ((h ω, k ω, F ω) : Code U V)).map (fun x => x.1) =
      gffLaw U (fun _ => c) := by rw [Measure.map_map m1 hψ]; exact hhl
  have e2 : (P.map fun ω => ((h ω, k ω, F ω) : Code U V)).map (fun x => x.2.1) =
      gffLaw V (fun _ => d) := by rw [Measure.map_map m2 hψ]; exact hkl
  have hpr : IsProbabilityMeasure (P.map fun ω => ((h ω, k ω, F ω) : Code U V)) :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 inferInstance
  refine ⟨hpr, ⟨m1, hT.comp m1, ?_⟩, ⟨m2, hR.comp m2, ?_⟩, comap_measurable _, comap_measurable _,
    (hT.comp m1).comap_le, (hR.comp m2).comap_le, codeFlags_le U V, ⟨S, hS, rfl⟩, ?_, ?_,
    push_markov hh hk hF hS hOU hm⟩
  · rw [FullGibbsHierarchy, fullGibbsLaw, ← e1,
      Measure.map_map (g := fun f : Fld U => (f, diskHierarchy U c f)) (measurable_id.prodMk hT) m1]
    rfl
  · rw [FullGibbsHierarchy, fullGibbsLaw, ← e2,
      Measure.map_map (g := fun f : Fld V => (f, diskHierarchy V d f)) (measurable_id.prodMk hR) m2]
    rfl
  · filter_upwards [push_aligned hh hk hF hS hOU hOV j hal] with x hx hxS
    exact ⟨⟨hOU, hOV, j, hx hxS⟩⟩
  · refine InteractingSLE.Sec6.condIndepEv_of_le_aeSigma (m1.prodMk m2).comap_le (hR.comp m2).comap_le
      (le_trans ?_ (InteractingSLE.LocalSets.le_aeSigma _ _))
    rw [show (fun x : Code U V => diskHierarchy U c x.1) =
      (fun p : Fld U × Fld V => diskHierarchy U c p.1) ∘ fun x : Code U V => (x.1, x.2.1) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hT.comp measurable_fst).comap_le

#print axioms push_admissible

end CriticalFK.P1150
