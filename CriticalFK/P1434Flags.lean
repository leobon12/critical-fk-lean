import CriticalFK.P1436Geometry
import CriticalFK.P525Defs
import CriticalFK.P547Uniformization
import CriticalFK.P54Resampling
import CriticalFK.P84Area
import CriticalFK.P193Laws
import CriticalFK.P266Remark
import CriticalFK.P266Measure

/-! P1434: the first part of `P1436.lean` (P1436: the flags of two loops with definite areas
stay apart), repeated under this number without the import of `P525Plan`, which does not compile any
more with the corrected `U10_10_nonconstant`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1434
open P1436
open ST3 (Sphere)

/-- The trace of an interface in the placed sphere. -/
abbrev placedTrace (x : S09.FiniteSample) (H : S09.Source x ≃ₜ Sphere) (i : S09.SourceLoop x) :
    Set Sphere :=
  H '' ST1.interfaceTrace (ST1.representative x.2.1).1.val (ST1.representative x.2.1).2 i

/-- If the placed trace lies in a set with connected complement, that set carries one full side. -/
theorem side_small (x : S09.FiniteSample) (H : S09.Source x ≃ₜ Sphere) (i : S09.SourceLoop x)
    {W : Set Sphere} (hs : placedTrace x H i ⊆ W) (hW : IsPreconnected Wᶜ) {ε : ℝ}
    (hm : (S09.placedArea x H W).toReal < ε)
    (h1 : ε ≤ S03.blueArea (ST1.representative x.2.1) i)
    (h2 : S03.blueArea (ST1.representative x.2.1) i ≤ 1 - ε) : False := by
  set M := ST1.representative x.2.1
  have hprob : IsProbabilityMeasure (ST1.area M.1.val) := (P266.FiniteMeasureFacts_holds.1 _ M.1).1
  have harea : S09.placedArea x H W = ST1.area M.1.val (H ⁻¹' W) :=
    H.measurableEmbedding.map_apply _ _
  rw [harea] at hm
  have hsub : (H ⁻¹' W)ᶜ ⊆ (ST1.interfaceTrace M.1.val M.2 i)ᶜ :=
    fun z hz hzt => hz (hs ⟨z, hzt, rfl⟩)
  have hpre : IsPreconnected (H ⁻¹' W)ᶜ := by
    rw [← preimage_compl]
    exact H.isPreconnected_preimage.mpr hW
  by_cases hmeet : (S03.blueSide M i ∩ (H ⁻¹' W)ᶜ).Nonempty
  · obtain ⟨z, hz, hzW⟩ := hmeet
    have hbig : (H ⁻¹' W)ᶜ ⊆ S03.blueSide M i := by
      unfold S03.blueSide at hz ⊢
      rw [connectedComponentIn_eq hz]
      exact hpre.subset_connectedComponentIn hzW hsub
    have hone : (1 : ℝ) ≤ S03.blueArea M i + (ST1.area M.1.val (H ⁻¹' W)).toReal := by
      have hle : ST1.area M.1.val univ ≤
          ST1.area M.1.val (S03.blueSide M i) + ST1.area M.1.val (H ⁻¹' W) :=
        (measure_mono fun z _ => (em (z ∈ H ⁻¹' W)).elim Or.inr fun h => Or.inl (hbig h)).trans
          (measure_union_le _ _)
      rw [measure_univ] at hle
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
      rwa [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
    linarith
  · have hin : S03.blueSide M i ⊆ H ⁻¹' W := fun z hz => by
      by_contra h
      exact hmeet ⟨z, hz, h⟩
    have : S03.blueArea M i ≤ (ST1.area M.1.val (H ⁻¹' W)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hin)
    linarith

theorem trace_nonempty (x : S09.FiniteSample) (H : S09.Source x ≃ₜ Sphere) (i : S09.SourceLoop x) :
    (placedTrace x H i).Nonempty :=
  ⟨_, _, ⟨i.out, Quot.out_eq i, 0, rfl⟩, rfl⟩

theorem far_of {d : ℝ} {p q p' q' : Sphere} (h : d ≤ dist p q) (hp : dist p p' < d / 4)
    (hq : dist q' q < d / 4) : d / 2 ≤ dist p' q' := by
  linarith [dist_triangle4 p p' q' q]

/-- On the good event the flags crossed by two distinct macroscopic tours stay uniformly apart in
the original normalization. Stated for every normalized map: they are all equal. -/
theorem flags_apart {Ω : Type} [MeasurableSpace Ω] (x : I01.SpatialData Ω) (ω : Ω)
    (hν : ∀ z, ((x.limit ω).1.1.2 : Measure Sphere) {z} = 0)
    (hd : (x.limit ω).1.2.IsSimpleDisjoint)
    (hf : S09.placedFlagMesh (x.unmarked ω) (x.placement ω))
    (hw : S09.FiniteWeakly (fun j => S09.placedArea (x.unmarked ω j) (x.placement ω j))
      ((x.limit ω).1.1.2 : Measure Sphere))
    (hl : S09.FullLoopComparison (x.unmarked ω) (x.limit ω) (x.placement ω))
    (hc : TendstoUniformly (fun j => (x.coordinate ω j).symm)
      (S16.prescribedNormalization (x.marks ω)).symm atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ i j : S09.SourceLoop (x.unmarked ω n), i ≠ j →
      let M := ST1.representative (x.unmarked ω n).2.1
      ∀ φ, ST1.IsNormalized M.1.val (x.unmarked ω n).2.2 φ →
      ε ≤ S03.blueArea M i → S03.blueArea M i ≤ 1 - ε →
      ε ≤ S03.blueArea M j → S03.blueArea M j ≤ 1 - ε →
      ∀ t u, (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t = i →
      (ST1.interfaceGraph M.1.val M.2).connectedComponentMk u = j → ∀ k l,
        c ≤ dist (φ (ST1.flagInclusion M.1.val t k) : Sphere) (φ (ST1.flagInclusion M.1.val u l)) := by
  obtain ⟨δ, hδ, hs⟩ := small_sets hw hν hε
  obtain ⟨d, hd0, ha⟩ := large_tours_apart hl hd hδ
  obtain ⟨c, hc0, hco⟩ := coordinates_apart hc (half_pos hd0)
  refine ⟨c, hc0, ?_⟩
  filter_upwards [hs, ha, hco, hf (d / 4) (by positivity)]
    with n hs ha hco hf i j hij M φ hnorm hi1 hi2 hj1 hj2 t u ht hu k l
  have big (i : S09.SourceLoop (x.unmarked ω n)) (h1 : ε ≤ S03.blueArea M i)
      (h2 : S03.blueArea M i ≤ 1 - ε) :
      δ ≤ Metric.diam (placedTrace (x.unmarked ω n) (x.placement ω n) i) := by
    by_contra h
    obtain ⟨W, hW, hWp, hWm⟩ := hs _ (trace_nonempty _ _ i) (not_le.mp h)
    exact side_small _ _ i hW hWp hWm h1 h2
  have hφ : φ = ST4.uniformization M.1 (x.unmarked ω n).2.2 :=
    (P547.normalizedUniformization_exists_unique _ _).unique hnorm
      (ST4.uniformization_spec_of P266.uniformizationExists _ _)
  have hcoord (z : S09.Source (x.unmarked ω n)) :
      x.coordinate ω n (x.placement ω n z) = φ z := by
    obtain ⟨g, hg⟩ := (ST4.uniformization_spec_of P266.uniformizationExists
      M.1 (x.unmarked ω n).2.2).1.1
    have h : ∃ f : ST2.Sphere ≃ₜ ST2.Sphere, ∀ z,
        f z = ST4.uniformization (ST1.representative (x.finite n ω).1.1).1
          (x.finite n ω).1.2 ((x.placement ω n).symm z) :=
      ⟨(x.placement ω n).symm.trans g, fun z => congrFun hg _⟩
    have h1 : x.coordinate ω n = h.choose := by
      unfold I01.SpatialData.coordinate
      exact dite_eq_left h
    rw [h1, h.choose_spec, hφ]
    exact congrArg (ST4.uniformization M.1 (x.unmarked ω n).2.2)
      ((x.placement ω n).symm_apply_apply z)
  rw [← hcoord, ← hcoord]
  apply hco
  have h1 := ha i j hij (big i hi1 hi2) (big j hj1 hj2)
    _ ⟨_, ⟨t, ht, 0, rfl⟩, rfl⟩ _ ⟨_, ⟨u, hu, 0, rfl⟩, rfl⟩
  exact far_of h1 (hf t (ST1.segmentPoint M.2 t 0) k) (hf u l (ST1.segmentPoint M.2 u 0))

theorem limit_regular (hT : ST4.T1_1) : ∀ᵐ y ∂S09.sphereSamplingLaw,
    (∀ z, (y.1.1.2 : Measure Sphere) {z} = 0) ∧ y.1.2.IsSimpleDisjoint := by
  have hP : ST2.CriticalSphereLaw ST2.Pcrit := by
    rw [P266.pcrit_eq]
    exact hT.1.1
  have hC : ∀ᵐ Γ ∂(ST3.cle4Law : Measure ST3.LoopCollection), Γ.IsSimpleDisjoint :=
    hT.2.2.2.2.2.2.1.2.2.2.1
  have h : ∀ᵐ p ∂((ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)),
      (∀ z, (p.1.2 : Measure Sphere) {z} = 0) ∧ p.2.IsSimpleDisjoint :=
    (Measure.quasiMeasurePreserving_fst.ae (P54.no_atoms_of_resampling hP.resampling)).and
      (Measure.quasiMeasurePreserving_snd.ae hC)
  rw [← P193.sphereSamplingLaw_fst] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- The almost sure statement on every common extraction; all contacts are covered at once. -/
theorem flags_apart_ae (h8 : I01.P8_5) (hT : ST4.T1_1) {Ω : Type} [MeasurableSpace Ω]
    (x : I01.SpatialData Ω) (hx : I01.IsCommonExtraction x) : ∀ᵐ ω ∂x.law, ∀ ε > 0,
    ∃ c > 0, ∀ᶠ n in atTop, ∀ i j : S09.SourceLoop (x.unmarked ω n), i ≠ j →
      let M := ST1.representative (x.unmarked ω n).2.1
      ∀ φ, ST1.IsNormalized M.1.val (x.unmarked ω n).2.2 φ →
      ε ≤ S03.blueArea M i → S03.blueArea M i ≤ 1 - ε →
      ε ≤ S03.blueArea M j → S03.blueArea M j ≤ 1 - ε →
      ∀ t u, (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t = i →
      (ST1.interfaceGraph M.1.val M.2).connectedComponentMk u = j → ∀ k l,
        c ≤ dist (φ (ST1.flagInclusion M.1.val t k) : Sphere) (φ (ST1.flagInclusion M.1.val u l)) := by
  obtain ⟨-, -, -, hlm, hll, hgood⟩ := hx.1
  have hreg := limit_regular hT
  rw [← hll] at hreg
  filter_upwards [ae_of_ae_map hlm.aemeasurable hreg, hgood, h8.1 Ω x hx]
    with ω hr hg hco ε hε
  exact flags_apart x ω hr.1 hr.2 hg.2.1 hg.2.2.1 hg.2.2.2.1 hco.2.1 hε

end CriticalFK.P1434
