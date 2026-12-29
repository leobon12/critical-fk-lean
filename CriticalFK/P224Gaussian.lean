import CriticalFK.P224Local
import CriticalFK.S11StatementsGaussian
import IGBlueprint.Lib.N22_1CollarProduct

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open QuantumZipper LQGMetric InteractingSLE.GFF IGBlueprint.Lib IGBlueprint.Lib.N25_2
open SupercriticalConformalCovariance.GM24 (smoothDist smoothDist_apply integrable_test_mul)

namespace CriticalFK.P224

/-- Read the two collars after adding a deterministic mean. -/
def readPair (A B : Window) (m : ℂ → ℝ) (S : Fld (A ⊔ B)) : Fld A × Fld B :=
  (restrictDist A (S + smoothDist (A ⊔ B) m), restrictDist B (S + smoothDist (A ⊔ B) m))

theorem measurable_readPair (A B : Window) (m : ℂ → ℝ) : Measurable (readPair A B m) :=
  ((measurable_restrictDist A).comp (measurable_add_fld _)).prodMk
    ((measurable_restrictDist B).comp (measurable_add_fld _))

theorem collarLaw_eq {D A B : Window} (hD : ZBAdmissible D) (hC : A ⊔ B ≤ D) {m : ℂ → ℝ}
    (hm : Harmonic (points D) m) :
    S11.collarLaw D A B m =
      ((gffLaw D (fun _ => 0)).map (restrictDist (A ⊔ B))).map (readPair A B m) := by
  have hmc : ContinuousOn m (points D) := continuousOn_of_harmonic hm
  have hml : LocallyIntegrableOn m (points D) := hmc.locallyIntegrableOn D.isOpen.measurableSet
  have := isProbabilityMeasure_gffLaw hD hml
  have hz := isZeroBoundaryGFF_gffLaw hD hml
  have hl : (gffLaw D m).map (fun T => T - regular D m) = gffLaw D (fun _ => 0) :=
    map_eq_gffLaw_zero hD hz
  rw [← hl, Measure.map_map (measurable_restrictDist _) hz.measurable,
    Measure.map_map (measurable_readPair A B m)
      ((measurable_restrictDist _).comp hz.measurable)]
  unfold S11.collarLaw
  congr 1
  funext T
  have he : restrictDist (A ⊔ B) (T - regular D m) + smoothDist (A ⊔ B) m =
      restrictDist (A ⊔ B) T := by
    apply fld_ext
    intro φ
    change (T (testIncl _ D φ) - regular D m (testIncl _ D φ)) + smoothDist (A ⊔ B) m φ =
      T (testIncl _ D φ)
    rw [regular_apply hml, smoothDist_apply (hmc.mono hC), coe_testIncl hC]
    simp only [mul_comm (m _)]
    ring
  simp only [Function.comp_apply, readPair, he]
  rw [N25_2.restrictDist_restrictDist le_sup_left hC, N25_2.restrictDist_restrictDist le_sup_right hC,
    restrictField_eq (le_sup_left.trans hC), restrictField_eq (le_sup_right.trans hC)]

/-- Change of harmonic mean on one domain, up to its rough boundary. -/
theorem mean_equiv {W A B O : Window} (hW : ZBAdmissible W) (hC : A ⊔ B ≤ W)
    (hc : IsCompact (closure (points (A ⊔ B)))) (hO : closure (points (A ⊔ B)) ⊆ points O)
    {m n : ℂ → ℝ} (hm : Harmonic (points W) m) (hn : Harmonic (points W) n)
    (hb : ∀ z ∈ frontier (points W) ∩ points O,
      Tendsto (fun x => m x - n x) (𝓝[points W] z) (𝓝 0)) :
    Equivalent (((gffLaw W (fun _ => 0)).map (restrictDist (A ⊔ B))).map (readPair A B m))
      (((gffLaw W (fun _ => 0)).map (restrictDist (A ⊔ B))).map (readPair A B n)) := by
  have := isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  have hz := isZeroBoundaryGFF_gffLaw_zero hW
  have h := map_restrictAdd_mutuallyAbsCont_of_tendsto_frontier hW
    (hc.isBounded.subset subset_closure) hC O.isOpen hO hz hz hm hn hb
  let R : Fld (A ⊔ B) → Fld A × Fld B := fun S => (restrictDist A S, restrictDist B S)
  have hR : Measurable R := (measurable_restrictDist A).prodMk (measurable_restrictDist B)
  have hF (f : ℂ → ℝ) : Measurable (fun T : Fld W => restrictAdd (A ⊔ B) T f) :=
    (measurable_add_fld (smoothDist (A ⊔ B) f)).comp (measurable_restrictDist (A ⊔ B))
  have he (f : ℂ → ℝ) : ((gffLaw W (fun _ => 0)).map (restrictDist (A ⊔ B))).map (readPair A B f) =
      ((gffLaw W (fun _ => 0)).map (fun T => restrictAdd (A ⊔ B) T f)).map R := by
    rw [Measure.map_map (measurable_readPair A B f) (measurable_restrictDist _),
      Measure.map_map hR (hF f)]
    rfl
  rw [he, he]
  exact equivalent_map hR h

/-- A law equivalent to a product is equivalent to the product of its marginals. -/
theorem equivalent_marginals {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {J : Measure (X × Y)} [IsProbabilityMeasure J] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : Equivalent J (μ.prod ν)) :
    Equivalent J ((J.map Prod.fst).prod (J.map Prod.snd)) := by
  have h₁ := equivalent_map measurable_fst h
  have h₂ := equivalent_map measurable_snd h
  rw [← Measure.fst, ← Measure.fst, Measure.fst_prod] at h₁
  rw [← Measure.snd, ← Measure.snd, Measure.snd_prod] at h₂
  exact ⟨h.1.trans (h₁.2.prod h₂.2), (h₁.1.prod h₂.1).trans h.2⟩

theorem collar_product {D A B : Window} (hDb : Bornology.IsBounded (points D))
    (hC : A ⊔ B ≤ D) (hc : IsCompact (closure (points (A ⊔ B))))
    (hd : Disjoint (closure (points A)) (closure (points B))) {m : ℂ → ℝ}
    (hm : Harmonic (points D) m) :
    Equivalent (S11.collarLaw D A B m) (((S11.collarLaw D A B m).map Prod.fst).prod
      ((S11.collarLaw D A B m).map Prod.snd)) := by
  have hD : ZBAdmissible D := zbAdmissible_of_isBounded hDb
  obtain ⟨P, Q, hP, hQ, hAP, hBQ, hPQ⟩ := normal_separation isClosed_closure isClosed_closure hd
  let W₁ : Window := D ⊓ ⟨P, hP⟩
  let W₂ : Window := D ⊓ ⟨Q, hQ⟩
  have hW₁ : ZBAdmissible W₁ := zbAdmissible_mono inf_le_left hD
  have hW₂ : ZBAdmissible W₂ := zbAdmissible_mono inf_le_left hD
  have hA : A ≤ W₁ := fun z hz => ⟨hC (Or.inl hz), hAP (subset_closure hz)⟩
  have hB : B ≤ W₂ := fun z hz => ⟨hC (Or.inr hz), hBQ (subset_closure hz)⟩
  have hdis : Disjoint (points W₁) (points W₂) :=
    hPQ.mono (fun _ h => h.2) (fun _ h => h.2)
  have hsup : D ⊓ ((⟨P, hP⟩ : Window) ⊔ ⟨Q, hQ⟩) = W₁ ⊔ W₂ := inf_sup_left _ _ _
  have hCW : A ⊔ B ≤ W₁ ⊔ W₂ := sup_le_sup hA hB
  have hcl : closure (points (A ⊔ B)) ⊆ points ((⟨P, hP⟩ : Window) ⊔ ⟨Q, hQ⟩) := by
    change closure (points A ∪ points B) ⊆ P ∪ Q
    rw [closure_union]
    exact union_subset_union hAP hBQ
  have h₀ := zero_local_equiv hD hC hc hcl
  rw [hsup] at h₀
  have h₁ := equivalent_map (measurable_readPair A B m) h₀
  rw [← collarLaw_eq hD hC hm] at h₁
  let r := smoothDist (A ⊔ B) m
  let a := restrictDist A r
  let b := restrictDist B r
  have := isProbabilityMeasure_gffLaw hW₁ (m := fun _ => 0) locallyIntegrableOn_zero
  have := isProbabilityMeasure_gffLaw hW₂ (m := fun _ => 0) locallyIntegrableOn_zero
  have hmc := continuousOn_of_harmonic hm
  have := isProbabilityMeasure_gffLaw hD (hmc.locallyIntegrableOn D.isOpen.measurableSet)
  have hpair : ((gffLaw (W₁ ⊔ W₂) (fun _ => 0)).map (restrictDist (A ⊔ B))).map (readPair A B m) =
      (((gffLaw W₁ (fun _ => 0)).map (restrictDist A)).map (· + a)).prod
        (((gffLaw W₂ (fun _ => 0)).map (restrictDist B)).map (· + b)) := by
    rw [Measure.map_prod_map _ _ (measurable_add_fld a) (measurable_add_fld b),
      ← N22_1.disjoint_zb_restrict_product
        (hDb.subset (show points (W₁ ⊔ W₂) ⊆ points D from fun z hz => hz.elim (fun h => h.1) (fun h => h.1))) hdis hA hB,
      Measure.map_map (measurable_readPair A B m) (measurable_restrictDist _),
      Measure.map_map ((measurable_add_fld a).prodMap (measurable_add_fld b))
        ((measurable_restrictDist A).prodMk (measurable_restrictDist B))]
    congr 1
    funext T
    simp only [Function.comp_apply, readPair, Prod.map_apply, N25_2.restrictDist_add,
      N25_2.restrictDist_restrictDist le_sup_left hCW,
      N25_2.restrictDist_restrictDist le_sup_right hCW, a, b, r]
  rw [hpair] at h₁
  have : IsProbabilityMeasure (S11.collarLaw D A B m) := by
    unfold S11.collarLaw
    infer_instance
  exact equivalent_marginals h₁

/-- U6.collarTilt-Gaussian (p. 105), with no hypotheses. -/
theorem U6_collarTilt_gaussian_of : CriticalFK.S11.U6_collarTilt_gaussian := by
  rintro D T A B O m n ⟨hb, hDT, hAB, hc, hO, hd, hm, hn, -, hcont, hzero⟩
  have hDb : Bornology.IsBounded (points D) := hb.subset subset_union_left
  have hTb : Bornology.IsBounded (points T) := hb.subset subset_union_right
  have hD : ZBAdmissible D := zbAdmissible_of_isBounded hDb
  have hT : ZBAdmissible T := zbAdmissible_of_isBounded hTb
  have hCD : A ⊔ B ≤ D := fun z hz => (hAB hz).1
  have hCT : A ⊔ B ≤ T := fun z hz => (hAB hz).2
  refine ⟨?_, collar_product hDb hCD hc hd hm⟩
  have hW : D ⊓ O = T ⊓ O := TopologicalSpace.Opens.ext hDT
  have h₁ := equivalent_map (measurable_readPair A B m) (zero_local_equiv hD hCD hc hO)
  have h₃ := equivalent_map (measurable_readPair A B n) (zero_local_equiv hT hCT hc hO)
  rw [← collarLaw_eq hD hCD hm] at h₁
  rw [← collarLaw_eq hT hCT hn, ← hW] at h₃
  have hsub : points (D ⊓ O) ⊆ points D ∩ points T := fun z hz =>
    ⟨hz.1, (hDT.subset hz).1⟩
  have h₂ := mean_equiv (W := D ⊓ O) (O := O) (zbAdmissible_mono inf_le_left hD)
    (fun z hz => ⟨hCD hz, hO (subset_closure hz)⟩) hc hO
    (fun z hz => hm z (hsub hz).1) (fun z hz => hn z (hsub hz).2) (by
      rintro z ⟨hzf, hzO⟩
      have hzc : z ∈ closure (points D ∩ points T) := closure_mono hsub hzf.1
      have hzD : z ∈ frontier (points D) := by
        refine ⟨closure_mono (fun _ h => h.1) hzf.1, fun hi => hzf.2 ?_⟩
        exact (D ⊓ O).isOpen.interior_eq.symm.subset ⟨interior_subset hi, hzO⟩
      have ht := hcont z ⟨hzc, hzO⟩
      rw [ContinuousWithinAt, hzero z ⟨hzD, hzO⟩] at ht
      exact ht.mono_left (nhdsWithin_mono z fun x hx => ⟨subset_closure (hsub hx), hx.2⟩))
  exact ⟨h₁.1.trans (h₂.1.trans h₃.2), h₃.1.trans (h₂.2.trans h₁.2)⟩

#print axioms U6_collarTilt_gaussian_of

end CriticalFK.P224
