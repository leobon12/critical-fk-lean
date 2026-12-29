import CriticalFK.P1150Version
import CriticalFK.P1150Stable
import CriticalFK.P1150Sigma
import MoT.S03A10BC
import CriticalFK.P1150Code
import IGBlueprint.Lib.N27_4FiberBridge

/-! The interior Markov property needs only a countably generated part of
the flags, and the flag may be replaced by a smaller event which is read
from the exterior of every test window. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1150
open P801

theorem exterior_mono {Ω : Type} (U : Window) {D D' : Window} (h : D ≤ D') (f : Ω → Fld U) :
    exteriorRecord U D' f ≤ exteriorRecord U D f := by
  refine iSup_mono fun φ => ?_
  by_cases hd : Disjoint (tsupport φ) (points D')
  · have hd' : Disjoint (tsupport φ) (points D) := hd.mono_right (show points D ⊆ points D' from h)
    simp only [hd, hd', ite_true, le_refl]
  · simp only [hd, ite_false, bot_le]

theorem exterior_le {Ω : Type} [mΩ : MeasurableSpace Ω] (U D : Window) {f : Ω → Fld U}
    (hf : Measurable f) : exteriorRecord U D f ≤ mΩ := by
  refine iSup_le fun φ => ?_
  split_ifs
  · exact ((LQGMetric.measurable_distOn_apply φ).comp hf).comap_le
  · exact bot_le

theorem exterior_read {Ω : Type} (U D : Window) (f : Ω → Fld U) (φ : Test U)
    (h : Disjoint (tsupport φ) (points D)) :
    Measurable[exteriorRecord U D f] fun ω => f ω φ := by
  rw [measurable_iff_comap_le]
  exact le_trans (by simp only [h, ite_true, le_refl]) (le_iSup (fun φ : Test U =>
    if Disjoint (tsupport φ) (points D) then
      MeasurableSpace.comap (fun ω => f ω φ) inferInstance else ⊥) φ)

/-- The completion of a record inside the ambient sigma-algebra. -/
@[reducible] def compl {Ω : Type} (𝒢 m : MeasurableSpace Ω) (P : @Measure Ω m) : MeasurableSpace Ω :=
  @eventuallyMeasurableSpace Ω 𝒢 (ae P) _ ⊓ m

theorem le_compl {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (h : 𝒢 ≤ mΩ) : 𝒢 ≤ compl 𝒢 mΩ P :=
  le_inf (@le_eventuallyMeasurableSpace Ω 𝒢 (ae P) _) h

theorem mem_compl_of {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet[𝒢] t) (h : s =ᵐ[P] t) :
    MeasurableSet[compl 𝒢 mΩ P] s :=
  MeasurableSpace.measurableSet_inf.2 ⟨⟨t, ht, h⟩, hs⟩

theorem cond_compl {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {D : Window} {G : Set Ω} {h g : Ω → Fld D}
    (hr : FullRecordOn 𝒢 P D G h g (fun _ => D)) {E : Set Ω}
    (hE : MeasurableSet[compl 𝒢 mΩ P] E) (hEG : E ⊆ G) (φ : Test D) :
    ∫ ω in E, cis (h ω φ) ∂P =
      ∫ ω in E, charGaussian (g ω φ) (greenCov (points D) φ φ) ∂P := by
  obtain ⟨⟨E', hE', he⟩, _⟩ := MeasurableSpace.measurableSet_inf.1 hE
  have he' : E =ᵐ[P] (E' ∩ G : Set Ω) := by
    have h1 := EventuallyEqSet.inter he (EventuallyEqSet.refl (ae P) G)
    rwa [inter_eq_left.2 hEG] at h1
  rw [setIntegral_congr_set he', setIntegral_congr_set he']
  exact hr.cond _ (hE'.inter hr.success) inter_subset_right φ

/-- Distributions are a Borel subset of the values on countably many tests. -/
theorem exists_decoder (D : Window) : ∃ (e : ℕ × ℕ → Test D) (d : (ℕ × ℕ → ℝ) → Fld D),
    Measurable d ∧ ∀ g : Fld D, d (fun i => g (e i)) = g := by
  obtain ⟨e, he⟩ := MoT.S03A10B.exists_sep D
  have : StandardBorelSpace (Fld D) := LQGMetric.standardBorelSpace_distOn D
  have hm : Measurable fun (g : Fld D) (i : ℕ × ℕ) => g (e i) :=
    measurable_pi_iff.2 fun i => LQGMetric.measurable_distOn_apply (e i)
  have hi : Function.Injective fun (g : Fld D) (i : ℕ × ℕ) => g (e i) :=
    fun f g h => he f g fun i => congrFun h i
  obtain ⟨d, hd, h⟩ := (hm.measurableEmbedding hi).exists_measurable_extend
    (measurable_id (α := Fld D)) fun _ => ⟨0⟩
  exact ⟨e, d, hd, fun g => congrFun h g⟩

/-- The joint exterior record. -/
@[reducible] def ext {Ω : Type} {U V : Window} (h : Ω → Fld U) (k : Ω → Fld V) (D : Window) :
    MeasurableSpace Ω := exteriorRecord U D h ⊔ exteriorRecord V D k

theorem ext_mono {Ω : Type} {U V : Window} (h : Ω → Fld U) (k : Ω → Fld V) {D D' : Window}
    (hd : D ≤ D') : ext h k D' ≤ ext h k D :=
  sup_le_sup (exterior_mono U hd h) (exterior_mono V hd k)

theorem ext_le {Ω : Type} [mΩ : MeasurableSpace Ω] {U V : Window} {h : Ω → Fld U} {k : Ω → Fld V}
    (hh : Measurable h) (hk : Measurable k) (D : Window) : ext h k D ≤ mΩ :=
  sup_le (exterior_le U D hh) (exterior_le V D hk)

/-- **Reduction of the flags**, for a given family of windows and new flags. -/
theorem reduce_core {Ω : Type} {flags fl : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V O : Window}
    (hOU : O ≤ U) (hO : Bornology.IsBounded (points O))
    {h : Ω → Fld U} {k : Ω → Fld V} (hh : Measurable h) (hk : Measurable k)
    {G A : Set Ω} (hf : flags ≤ mΩ)
    (hm : InteriorMarkov flags P U V O h k G) (hAG : A ⊆ G)
    (hfl : fl ≤ mΩ) (hAfl : MeasurableSet[fl] A)
    (hcomp : ∀ D : Window, closure (points D) ⊆ points O →
      fl ⊔ ext h k D ≤ compl (flags ⊔ ext h k D) mΩ P)
    {W : ℕ → Window}
    (hsep : ∀ K S : Set ℂ, IsCompact K → IsOpen S → K ⊆ S →
      ∃ n, K ⊆ points (W n) ∧ closure (points (W n)) ⊆ S)
    (hg : ∀ n, closure (points (W n)) ⊆ points O → ∃ g : Ω → Fld (W n),
      FullRecordOn (flags ⊔ ext h k (W n)) P (W n) G (fun ω => restrictField (W n) (h ω)) g
        (fun _ => W n) ∧ Measurable[fl ⊔ ext h k (W n)] g) :
    InteriorMarkov fl P U V O h k A := by
  intro D hD hDO
  obtain ⟨gD, hgD, hharm⟩ := hm D hD hDO
  rw [sup_assoc] at hgD
  have hDU : D ≤ U := (subset_closure.trans hDO).trans hOU
  have hDb : Bornology.IsBounded (points D) := hO.subset (subset_closure.trans hDO)
  have hnew : fl ⊔ ext h k D ≤ mΩ := sup_le hfl (ext_le hh hk D)
  have hAnew : MeasurableSet[fl ⊔ ext h k D] A := (le_sup_left : fl ≤ fl ⊔ ext h k D) _ hAfl
  have key : ∀ φ : Test D, ∃ g', StronglyMeasurable[fl ⊔ ext h k D] g' ∧
      A.indicator (fun ω => cis (gD ω φ)) =ᵐ[P] g' := by
    intro φ
    refine cis_version (𝒢 := compl (flags ⊔ ext h k D) mΩ P) inf_le_right (hcomp D hDO) hAnew
      (X := fun ω => restrictField D (h ω) φ) (s := greenCov (points D) φ φ)
      ((LQGMetric.measurable_distOn_apply φ).comp hgD.hm)
      (((LQGMetric.measurable_distOn_apply φ).comp hgD.gm).mono
        (le_compl (sup_le hf (ext_le hh hk D))) le_rfl)
      (fun E hE hEA => cond_compl hgD hE (hEA.trans hAG) φ) fun ε hε => ?_
    let φ' : Test (⊤ : Window) := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
    obtain ⟨S, hSb, hSc, hSe⟩ := hD φ' ε hε
    obtain ⟨n, hn1, hn2⟩ := hsep (closure (points D)) (points S ∩ points O) hDb.isCompact_closure
      (S.isOpen.inter O.isOpen) (subset_inter hSc hDO)
    have hnO := hn2.trans inter_subset_right
    obtain ⟨gn, hgn, hgm⟩ := hg n hnO
    have hDW : D ≤ W n := subset_closure.trans hn1
    have hWU : W n ≤ U := (subset_closure.trans hnO).trans hOU
    let ψ : Test (W n) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hDW⟩
    have hle : fl ⊔ ext h k (W n) ≤ fl ⊔ ext h k D := sup_le_sup_left (ext_mono h k hDW) fl
    refine ⟨fl ⊔ ext h k (W n), fun ω => gn ω ψ, greenCov (points (W n)) φ φ, hle,
      (le_sup_left : fl ≤ _) _ hAfl, ?_, ?_, fun E hE hEA => ?_⟩
    · exact (LQGMetric.measurable_distOn_apply ψ).comp
        hgm
    · exact (cov_mono hSb (V := W n) (subset_closure.trans (hn2.trans inter_subset_left)) φ').trans hSe
    · have h1 := cond_compl hgn (hcomp (W n) hnO _ hE) (hEA.trans hAG) ψ
      have h2 : ∀ ω, restrictField (W n) (h ω) ψ = restrictField D (h ω) φ := fun ω => by
        rw [Lib.N27_4.restrictField_apply_of_coe hWU (h ω) ψ
            ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hDU⟩ fun _ => rfl,
          Lib.N27_4.restrictField_apply_of_coe hDU (h ω) φ
            ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hDU⟩ fun _ => rfl]
      simp only [h2] at h1
      exact h1
  obtain ⟨e, d, hd, hde⟩ := exists_decoder D
  have hreal : ∀ i, ∃ g' : Ω → ℝ, Measurable[fl ⊔ ext h k D] g' ∧
      ∀ᵐ ω ∂P, ω ∈ A → g' ω = gD ω (e i) := fun i => real_version hnew fun n => by
    simpa only [map_smul, smul_eq_mul] using key (((n : ℝ) + 1)⁻¹ • e i)
  choose v hv1 hv2 using hreal
  have hv : Measurable[fl ⊔ ext h k D] fun ω => d (fun i => v i ω) :=
    hd.comp (@measurable_pi_iff Ω (ℕ × ℕ) _ (fl ⊔ ext h k D) _ _ |>.2 hv1)
  have hev : ∀ᵐ ω ∂P, ω ∈ A → d (fun i => v i ω) = gD ω := by
    filter_upwards [ae_all_iff.2 hv2] with ω hω hωA
    rw [show (fun i => v i ω) = fun i => gD ω (e i) from funext fun i => hω i hωA, hde]
  refine ⟨fun ω => d (fun i => v i ω), ?_, ?_⟩
  · rw [sup_assoc]
    refine ⟨hnew, hgD.hm, hv, measurable_const, hAnew, ae_of_all _ fun _ _ => le_rfl,
      fun E hE hEA φ => ?_⟩
    rw [cond_compl hgD (hcomp D hDO _ hE) (hEA.trans hAG) φ]
    refine setIntegral_congr_ae (hnew _ hE) ?_
    filter_upwards [hev] with ω hω hωE
    rw [hω (hEA hωE)]
  · filter_upwards [hev, hharm] with ω h1 h2 hωA
    rw [h1 hωA]
    exact h2 (hAG hωA)

theorem cg_single {Ω : Type} (A : Set Ω) :
    @MeasurableSpace.CountablyGenerated Ω (MeasurableSpace.generateFrom {A}) :=
  @MeasurableSpace.CountablyGenerated.mk Ω (MeasurableSpace.generateFrom {A}) ⟨{A}, countable_singleton A, rfl⟩

/-- **Reduction of the flags.** -/
theorem reduce_markov {Ω : Type} {flags : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V O : Window}
    (hOU : O ≤ U) (hO : Bornology.IsBounded (points O))
    {h : Ω → Fld U} {k : Ω → Fld V} (hh : Measurable h) (hk : Measurable k)
    {G A : Set Ω} (hf : flags ≤ mΩ) (hG : MeasurableSet[flags] G)
    (hm : InteriorMarkov flags P U V O h k G) (hA : MeasurableSet A) (hAG : A ⊆ G)
    (hread : ∀ D : Window, closure (points D) ⊆ points O → ∃ B : Set Ω,
      MeasurableSet[ext h k D] B ∧ A =ᵐ[P] (G ∩ B : Set Ω)) :
    ∃ F : Ω → ℕ → Bool, Measurable F ∧ MeasurableSet[MeasurableSpace.comap F inferInstance] A ∧
      InteriorMarkov (MeasurableSpace.comap F inferInstance) P U V O h k A := by
  obtain ⟨W, hW, hsep⟩ := exists_stable_family
  choose g hg _ using fun n : {n : ℕ // closure (points (W n)) ⊆ points O} => hm (W n) (hW n).1 n.2
  have hsb : ∀ D : Window, StandardBorelSpace (Fld D) := fun D => LQGMetric.standardBorelSpace_distOn D
  obtain ⟨A₀, hc, hA₀, hgm⟩ := exists_countable_part (A := flags)
    (B := fun n : {n : ℕ // closure (points (W n)) ⊆ points O} => ext h k (W n))
    (f := g) fun n => by have := (hg n).gm; rwa [sup_assoc] at this
  have hfA : MeasurableSpace.generateFrom {A} ≤ mΩ :=
    MeasurableSpace.generateFrom_le (by rintro _ rfl; exact hA)
  obtain ⟨F, hF⟩ := exists_code (A₀ ⊔ MeasurableSpace.generateFrom {A})
    (MeasurableSpace.CountablyGenerated.sup hc (cg_single A))
  have hfl : A₀ ⊔ MeasurableSpace.generateFrom {A} ≤ mΩ := sup_le (hA₀.trans hf) hfA
  have hAfl : MeasurableSet[A₀ ⊔ MeasurableSpace.generateFrom {A}] A :=
    (le_sup_right : MeasurableSpace.generateFrom {A} ≤ _) _
      (MeasurableSpace.measurableSet_generateFrom rfl)
  refine ⟨F, @Measurable.mono _ _ _ _ _ _ F (measurable_iff_comap_le.2 le_rfl) (hF.le.trans hfl) le_rfl,
    by rw [hF]; exact hAfl, ?_⟩
  rw [hF]
  refine reduce_core (mΩ := mΩ) hOU hO hh hk hf hm hAG hfl hAfl (fun D hDO => ?_) hsep
    fun n hn => ⟨g ⟨n, hn⟩, ?_, ?_⟩
  · have hle : flags ⊔ ext h k D ≤ mΩ := sup_le hf (ext_le (mΩ := mΩ) hh hk D)
    refine sup_le (sup_le ((hA₀.trans le_sup_left).trans (le_compl (mΩ := mΩ) hle)) ?_)
      (le_sup_right.trans (le_compl (mΩ := mΩ) hle))
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ rfl
    obtain ⟨B, hB, he⟩ := hread D hDO
    exact mem_compl_of (mΩ := mΩ) hA (((le_sup_left : flags ≤ flags ⊔ ext h k D) _ hG).inter
      ((le_sup_right : ext h k D ≤ flags ⊔ ext h k D) _ hB)) he
  · have := hg ⟨n, hn⟩
    rwa [sup_assoc] at this
  · exact (hgm ⟨n, hn⟩).mono (sup_le_sup_right le_sup_left _) le_rfl

#print axioms reduce_markov

end CriticalFK.P1150
