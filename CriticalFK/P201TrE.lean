import CriticalFK.P201TrField

/-! P201: the field of the disc is a measurable function of the field of the exterior window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace Bornology IGBlueprint CriticalFK.S10
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open scoped Classical ENNReal

namespace CriticalFK.P201

variable {D U : Window} {q : ℂ} {f g : ℂ → ℂ}

/-- Along suitable cutoffs the part of the test near the point disappears. -/
theorem exists_cut_zero (P : Punct D U q f g) (c : ℝ) (φ : Test D) :
    ∃ (χ : ℕ → ℂ → ℝ) (h : Cut (pn D q) χ),
      ∀ᵐ k ∂gffLaw D (fun _ => c), Tendsto (fun j => k (rem h φ j)) atTop (𝓝 0) := by
  have hG := Lib.N25_2.gff_gffLaw P.admD (m := fun _ => c) (locallyIntegrableOn_const _)
  have hP : IsProbabilityMeasure (gffLaw D fun _ => c) := hG.1
  have hc : ∀ ψ : Test D, ∫ k, cis (k ψ) ∂gffLaw D (fun _ => c) =
      charGaussian (∫ z, c * ψ z) (gv (D : Set ℂ) ψ) := fun ψ => Lib.N26_1Fin.gff_char P.admD hG ψ
  obtain ⟨χ, h, X, hX, hlim⟩ := exists_limit P.bD (κ := gffLaw D fun _ => c) (W := D) le_rfl
    (pn_le D q) (m := fun _ => c) measurable_const (B := |c|) (fun _ => le_rfl) hc φ
  refine ⟨χ, h, ?_⟩
  -- second moments
  set a : ℕ → ℝ := fun j => ∫ z, c * rem h φ j z
  set v : ℕ → ℝ := fun j => gv (D : Set ℂ) (rem h φ j)
  have hmom : ∀ j, MemLp (fun k : Fld D => k (rem h φ j)) 2 (gffLaw D fun _ => c) ∧
      ∫ k : Fld D, k (rem h φ j) ^ 2 ∂gffLaw D (fun _ => c) = v j + a j ^ 2 := fun j => by
    refine second_moment (meas_ev _) (gv_nonneg P.bD le_rfl _) fun t => ?_
    have h1 := hc (t • rem h φ j)
    rw [gv_smul] at h1
    have e : ∫ z, c * (t • rem h φ j : Test D) z = t * a j := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by
        show c * (t * rem h φ j z) = _; ring)
    rw [e] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun k => by simp)
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 := rem_lim h φ (m := fun _ => c) measurable_const (B := |c|) fun _ => le_rfl
    have e : ∫ z, (pn D q : Set ℂ)ᶜ.indicator (fun z => c * φ z) z = 0 := by
      refine integral_eq_zero_of_ae ?_
      have : ∀ᵐ z : ℂ, z ≠ q := by simp [ae_iff]
      filter_upwards [this] with z hz
      by_cases h0 : z ∈ D
      · exact indicator_of_notMem (fun h' : z ∈ (pn D q : Set ℂ)ᶜ => h' ⟨h0, hz⟩) _
      · have h2 : φ z = 0 := φ.zero_on_compl h0
        rw [indicator_of_mem (show z ∈ (pn D q : Set ℂ)ᶜ from fun h' => h0 h'.1), h2, mul_zero]
        rfl
    rwa [e] at h1
  have hv : Tendsto v atTop (𝓝 0) := by
    have h1 := gv_rem P.bD h φ (pn_le D q) (A := pn D q) le_rfl
    exact h1.congr fun j => gv_punct D q _
  have hs : Tendsto (fun j => ENNReal.ofReal (v j + a j ^ 2)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto _).comp (hv.add (ha.pow 2))
    simpa [Function.comp_def] using this
  -- Fatou
  have h1 : ∫⁻ k, ENNReal.ofReal (X k ^ 2) ∂gffLaw D (fun _ => c) = 0 := by
    have h2 : ∫⁻ k, ENNReal.ofReal (X k ^ 2) ∂gffLaw D (fun _ => c) =
        ∫⁻ k, liminf (fun j => ENNReal.ofReal (k (rem h φ j) ^ 2)) atTop ∂gffLaw D (fun _ => c) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlim] with k hk
      exact (Tendsto.liminf_eq (f := atTop) ((ENNReal.continuous_ofReal.tendsto _).comp (hk.pow 2))).symm
    have h3 : ∀ j, ∫⁻ k, ENNReal.ofReal (k (rem h φ j) ^ 2) ∂gffLaw D (fun _ => c) =
        ENNReal.ofReal (v j + a j ^ 2) := fun j => by
      rw [← (hmom j).2, ofReal_integral_eq_lintegral_ofReal (hmom j).1.integrable_sq
        (ae_of_all _ fun k => sq_nonneg _)]
    have h4 := lintegral_liminf_le (u := atTop) (μ := gffLaw D fun _ => c)
      (f := fun j (k : Fld D) => ENNReal.ofReal (k (rem h φ j) ^ 2))
      fun j => ((meas_ev _).pow_const 2).ennreal_ofReal
    simp only [h3] at h4
    rw [hs.liminf_eq] at h4
    rw [h2]; exact le_antisymm h4 zero_le
  have h5 := (lintegral_eq_zero_iff (hX.pow_const 2).ennreal_ofReal).1 h1
  filter_upwards [hlim, h5] with k hk h6
  have h7 : X k = 0 := by
    have : X k ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 h6
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  rwa [h7] at hk

/-- **The inverse.** -/
theorem exists_inv (P : Punct D U q f g) (c : ℝ) : ∃ E : Fld U → Fld D, Measurable E ∧
    ∀ᵐ k ∂gffLaw D (fun _ => c), E (rf P k) = k := by
  have hc : ∀ j : {j : Lib.N79_1Field.Index // (Lib.N79_1Field.block j.1 : Set ℂ) ⊆ (D : Set ℂ)},
      ∃ (χ : ℕ → ℂ → ℝ) (h : Cut (pn D q) χ), ∀ᵐ k ∂gffLaw D (fun _ => c),
        Tendsto (fun n => k (rem h (TestFunction.ofSupportedIn j.2
          (Lib.N79_1Field.seq j.1.1 j.1.2) : Test D) n)) atTop (𝓝 0) :=
    fun j => exists_cut_zero P c _
  choose χ h hae using hc
  set S : Set (Fld D) := {k | ∀ j, Tendsto (fun n => k (rem (h j) (TestFunction.ofSupportedIn j.2
          (Lib.N79_1Field.seq j.1.1 j.1.2) : Test D) n)) atTop (𝓝 0)} with hS
  have hSm : MeasurableSet S := by
    rw [hS, ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_tendsto _ fun n => meas_ev _
  have hSae : ∀ᵐ k ∂gffLaw D (fun _ => c), k ∈ S := ae_all_iff.2 hae
  have hinj : InjOn (rf P) S := by
    intro k hk k' hk' e
    refine Lib.N79_1Field.injective_code D (funext fun j => ?_)
    unfold Lib.N79_1Field.code
    by_cases hj : (Lib.N79_1Field.block j.1 : Set ℂ) ⊆ (D : Set ℂ)
    · rw [dite_eq_left hj, dite_eq_left hj]
      set φ : Test D := TestFunction.ofSupportedIn hj (Lib.N79_1Field.seq j.1 j.2)
      have h1 : ∀ n, k (near (h ⟨j, hj⟩) φ n) = k' (near (h ⟨j, hj⟩) φ n) := fun n => by
        rw [near_pu P, ← rf_apply, ← rf_apply, e]
      have h2 : ∀ l ∈ S, Tendsto (fun n => l (near (h ⟨j, hj⟩) φ n)) atTop (𝓝 (l φ)) := fun l hl => by
        have h3 := (hl ⟨j, hj⟩).const_sub (l φ)
        rw [sub_zero] at h3
        refine h3.congr fun n => ?_
        rw [← map_sub]; congr 1; simp [rem, φ]
      exact tendsto_nhds_unique (h2 k hk) ((h2 k' hk').congr fun n => (h1 n).symm)
    · rw [dite_eq_right hj, dite_eq_right hj]
  have : StandardBorelSpace (Fld D) := LQGMetric.standardBorelSpace_distOn D
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have : StandardBorelSpace S := hSm.standardBorel
  have hemb : MeasurableEmbedding (S.domRestrict (rf P)) :=
    ((meas_rf P).comp measurable_subtype_coe).measurableEmbedding (injOn_iff_injective.1 hinj)
  refine ⟨Function.extend (S.domRestrict (rf P)) Subtype.val fun _ => 0,
    hemb.measurable_extend measurable_subtype_coe measurable_const, ?_⟩
  filter_upwards [hSae] with k hk
  exact hemb.injective.extend_apply Subtype.val _ ⟨k, hk⟩

/-- The inverse in terms of the law of `U`. -/
theorem inv_ae (P : Punct D U q f g) (hU : IsDirichletDomain U) {c : ℝ} {E : Fld U → Fld D} (hE : Measurable E)
    (h : ∀ᵐ k ∂gffLaw D (fun _ => c), E (rf P k) = k) :
    (∀ᵐ l ∂gffLaw U (fun _ => c), rf P (E l) = l) ∧ (gffLaw U fun _ => c).map E = gffLaw D fun _ => c := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  rw [← rf_law P hU c]
  constructor
  · refine (ae_map_iff (meas_rf P).aemeasurable
      (measurableSet_eq_fun ((meas_rf P).comp hE) measurable_id)).2 ?_
    filter_upwards [h] with k hk
    show rf P (E (rf P k)) = rf P k
    rw [hk]
  · have e : E ∘ rf P =ᵐ[gffLaw D fun _ => c] id := h
    rw [Measure.map_map hE (meas_rf P), Measure.map_congr e, Measure.map_id]

end CriticalFK.P201
