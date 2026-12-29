import CriticalFK.P210LayCh
import CriticalFK.P210LayCon
import CriticalFK.P210Bar
import CriticalFK.S10StatementsField
import CriticalFK.P212Layer
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import LQGMetric.Field.StandardBorelDist

/-! P210 (Lemma 6.5): the field with the layer of its tree is a two-valued coupling, for a fixed pair of ends. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib CriticalFK.S10
open IGBlueprint.Lib.N4_5K (gCF)

/-- One coordinate of a product may be sampled apart. -/
theorem upd_law {ι : Type} [DecidableEq ι] {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ι) :
    ((μ j).prod (Measure.infinitePi μ)).map (fun p => Function.update p.2 j p.1) = Measure.infinitePi μ := by
  have hm : Measurable fun p : X j × ((i : ι) → X i) => Function.update p.2 j p.1 := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i = j
    · subst h; simpa using measurable_fst
    · simp only [Function.update_of_ne h]; exact (measurable_pi_apply i).comp measurable_snd
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have h1 : (fun p : X j × ((i : ι) → X i) => Function.update p.2 j p.1) ⁻¹' (Set.pi s t) =
      (if j ∈ s then t j else univ) ×ˢ (Set.pi (s.erase j) t) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
    constructor
    · refine fun h => ⟨?_, fun i hi => ?_⟩
      · split_ifs with hj
        · simpa using h j hj
        · exact mem_univ _
      · simpa [Function.update_of_ne hi.1] using h i hi.2
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : i = j
      · subst h; rw [ite_eq_left hi] at h1; simpa using h1
      · rw [Function.update_of_ne h]; exact h2 i ⟨h, hi⟩
  rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, Finset.mul_prod_erase s (fun i => μ i (t i)) hj]
  · rw [ite_eq_right hj, measure_univ, one_mul, Finset.erase_eq_of_notMem hj]

theorem lev_zero : (Ty.root.law).map (fun k : HField => fun _ : Idx 0 => k) = lev 0 := by
  have hm : Measurable fun k : HField => fun _ : Idx 0 => k := measurable_pi_iff.2 fun _ => measurable_id
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have : Unique (Idx 0) := inferInstanceAs (Unique Unit)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h : IsProbabilityMeasure Ty.root.law := inferInstance
    simp
  · obtain ⟨x, hx⟩ := hs
    have e : s = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y _ => Subsingleton.elim _ _⟩
    subst e
    rw [Finset.prod_singleton]
    congr 1
    ext k; simp

/-- Almost sure properties of a random layer are almost sure for its law, without a measurable property. -/
theorem ae_img {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {G : X → Layer} (hG : Measurable G)
    {P : Layer → Prop} (h : ∀ᵐ t ∂μ, P (G t)) : ∀ᵐ A ∂μ.map G, P A := by
  let cd : Layer → ℕ → ℝ × ℝ := fun A n => (if (A.trace ∩ (P201.bl n : Set ℂ)).Nonempty then 1 else 0, A.label n)
  have hcd : Measurable cd := measurable_pi_iff.2 fun n =>
    (Measurable.ite (P201.meas_hit (P201.bl n).isOpen) measurable_const measurable_const).prodMk (P201.meas_lab n)
  have hinj : Function.Injective cd := fun A B hAB => P212.code_inj (by
    refine Prod.ext (funext fun n => ?_) (funext fun n => congrArg Prod.snd (congrFun hAB n))
    have h1 := congrArg Prod.fst (congrFun hAB n)
    simp only [cd] at h1
    refine propext ?_
    show (A.trace ∩ (P201.bl n : Set ℂ)).Nonempty ↔ (B.trace ∩ (P201.bl n : Set ℂ)).Nonempty
    by_cases h2 : (A.trace ∩ (P201.bl n : Set ℂ)).Nonempty <;> by_cases h3 : (B.trace ∩ (P201.bl n : Set ℂ)).Nonempty <;> simp [h2, h3] at h1 ⊢)
  obtain ⟨S, hS, hSP, hSa⟩ := N5_3Fin.ae_measurable_set h
  have hY : Measurable (cd ∘ G) := hcd.comp hG
  have hZ := hS.analyticSet_image hY
  have hp : IsProbabilityMeasure (μ.map (cd ∘ G)) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hN := InteractingSLE.analyticSet_nullMeasurableSet hZ (μ.map (cd ∘ G))
  have h2 : ∀ᵐ y ∂μ.map (cd ∘ G), y ∈ (cd ∘ G) '' S := by
    show μ.map (cd ∘ G) ((cd ∘ G) '' S)ᶜ = 0
    rw [Measure.map_apply₀ hY.aemeasurable hN.compl]
    exact measure_mono_null (fun t ht hts => ht ⟨t, hts, rfl⟩) hSa
  rw [← Measure.map_map hcd hG] at h2
  filter_upwards [ae_of_ae_map hcd.aemeasurable h2] with A hA
  obtain ⟨t, ht, e⟩ := hA
  rw [← hinj e]; exact hSP t ht

variable {U : Window}

/-- The noise with the field of the pair at the root. -/
def up (c : ℝ) (p : (Fld U × Ends U) × Smp) : Smp := Function.update p.2 0 (fun _ => pe c p.1)

variable (hU : IsJordanWindow U) (c : ℝ)
include hU

theorem meas_up : Measurable (up (U := U) c) := by
  refine measurable_pi_iff.2 fun n => ?_
  by_cases h : n = 0
  · subst h
    have h1 : Measurable fun p : (Fld U × Ends U) × Smp => pe c p.1 := (meas_pe hU c).comp measurable_fst
    have e : (fun p : (Fld U × Ends U) × Smp => up c p 0) = fun p _ => pe c p.1 := by
      funext p; unfold up; rw [Function.update_self]
    rw [e]
    exact measurable_pi_iff.2 fun _ => h1
  · have e : (fun p : (Fld U × Ends U) × Smp => up c p n) = fun p => p.2 n := by
      funext p; unfold up; rw [Function.update_of_ne h]
    rw [e]
    exact (measurable_pi_apply n).comp measurable_snd

theorem prob_gff : IsProbabilityMeasure (gffLaw U fun _ => c * heightGap) := P202.isProbability_gff (adm hU) _

theorem up_law (e : Ends U) : ((gffLaw U fun _ => c * heightGap).prod smp).map (fun p => up c ((p.1, e), p.2)) = smp := by
  have := prob_gff hU c
  have hp : Measurable fun h : Fld U => pe c (h, e) := (meas_pe hU c).comp measurable_prodMk_right
  have hk : Measurable fun h : Fld U => fun _ : Idx 0 => pe c (h, e) := measurable_pi_iff.2 fun _ => hp
  have h1 : (gffLaw U fun _ => c * heightGap).map (fun h => fun _ : Idx 0 => pe c (h, e)) = lev 0 := by
    rw [← lev_zero, ← pe_law hU c e]
    exact (Measure.map_map (g := fun k : HField => fun _ : Idx 0 => k) (measurable_pi_iff.2 fun _ => measurable_id) hp).symm
  have h2 := upd_law lev 0
  have h3 : Measurable fun p : (Idx 0 → HField) × Smp => (Function.update p.2 0 p.1 : Smp) := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i = 0
    · subst h; simpa using measurable_fst
    · simp only [Function.update_of_ne h]; exact (measurable_pi_apply i).comp measurable_snd
  have h4 : ((lev 0).prod smp).map (fun p => (Function.update p.2 0 p.1 : Smp)) = smp := h2
  have h5 : (lev 0).prod smp = ((gffLaw U fun _ => c * heightGap).prod smp).map (Prod.map (fun h => fun _ : Idx 0 => pe c (h, e)) id) := by
    rw [← h1, ← Measure.map_prod_map _ _ hk measurable_id, Measure.map_id]
  rw [h5, Measure.map_map h3 (hk.prodMap measurable_id)] at h4
  exact h4

/-- What is known of almost every tree. -/
structure Gd (z : Cvs) : Prop where
  sa : z ∈ SA
  nice : Nice z
  bar : Bar z

omit hU in
theorem ae_gd : ∀ᵐ ω ∂smp, Gd (cv ω) := by
  have h1 : ∀ᵐ ω ∂smp, ∀ n i, Touch (ty n i) (cv ω n i) ∧ ((ty n i).live → Slim (cv ω n i)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun i => by
      refine ae_of_ae_map (p := fun c => Touch (ty n i) c ∧ ((ty n i).live → Slim c)) ((measurable_pi_apply i).comp (measurable_cv n)).aemeasurable ?_
      show ∀ᵐ c ∂smp.map (fun ω => cv ω n i), _
      rw [cv_law]
      by_cases hl : (ty n i).live
      · filter_upwards [ae_touch (ty n i), ae_slim hl] with c a b using ⟨a, fun _ => b⟩
      · filter_upwards [ae_touch (ty n i)] with c a using ⟨a, fun h => absurd h hl⟩
  filter_upwards [h1, ae_Sm, ae_thin, ae_bar] with ω a b d f
  exact ⟨b, ⟨d, fun n i => (a n i).1, fun n i => (a n i).2⟩, f⟩

/-- The layer of the field, with noise. -/
def ly {U : Window} (c : ℝ) (p : (Fld U × Ends U) × Smp) : Layer := lay c (p.1.2, cv (up c p))

theorem meas_ly : Measurable (ly (U := U) c) :=
  (meas_lay hU c).comp ((measurable_fst.snd).prodMk ((measurable_pi_iff.2 measurable_cv).comp (meas_up hU c)))

/-- **The coupling.** -/
theorem ly_coupling (e : Ends U) : TwoValuedCoupling U (c * heightGap) heightGap heightGap
    (((gffLaw U fun _ => c * heightGap).prod smp).map fun p => (p.1, ly c ((p.1, e), p.2))) := by
  have := prob_gff hU c
  set Q := (gffLaw U fun _ => c * heightGap).prod smp with hQ
  have hi : Measurable fun p : Fld U × Smp => ((p.1, e), p.2) := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hG : Measurable fun p : Fld U × Smp => ly c ((p.1, e), p.2) := (meas_ly hU c).comp hi
  have hr : Measurable fun p : Fld U × Smp => (p.1, ly c ((p.1, e), p.2)) := measurable_fst.prodMk hG
  have hu : Measurable fun p : Fld U × Smp => up c ((p.1, e), p.2) := (meas_up hU c).comp hi
  have hcv : Measurable fun ω : Smp => cv ω := measurable_pi_iff.2 measurable_cv
  have hgd : ∀ᵐ p ∂Q, Gd (cv (up c ((p.1, e), p.2))) := ae_of_ae_map hu.aemeasurable (by rw [up_law hU c e]; exact ae_gd)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance, ?_, ?_, fun B hB φ => ?_⟩
  · rw [Measure.map_map measurable_fst hr]
    show Q.map (fun p => p.1) = _
    rw [hQ]
    exact Measure.map_fst_prod.trans (by rw [measure_univ, one_smul])
  · have h1 : ∀ᵐ A ∂Q.map (fun p => ly c ((p.1, e), p.2)), ValidLayer U A ∧ volume (A.trace ∩ points U) = 0 ∧ IsConnected (A.trace ∪ (points U)ᶜ) ∧
        ∀ n, CellIndex U A n → A.label n = c * heightGap - heightGap ∨ A.label n = c * heightGap + heightGap :=
      ae_img hG (hgd.mono fun p h => ⟨lay_valid hU c e h.sa, lay_null hU c e h.sa h.nice.thin, lay_conn hU c e h.sa h.nice, fun n hn => lay_two hU c e h.sa hn⟩)
    refine ae_of_ae_map (μ := Q.map fun p => (p.1, ly c ((p.1, e), p.2))) (p := fun A : Layer => ValidLayer U A ∧ volume (A.trace ∩ points U) = 0 ∧
      IsConnected (A.trace ∪ (points U)ᶜ) ∧ ∀ n, CellIndex U A n → A.label n = c * heightGap - heightGap ∨ A.label n = c * heightGap + heightGap)
      measurable_snd.aemeasurable ?_
    rw [Measure.map_map measurable_snd hr]
    exact h1
  · set ψ := psh hU e φ with hψ
    set C : ℝ := c * heightGap * ∫ v, ψ v with hC
    let T : Set Cvs := {z | lay c (e, z) ∈ B}
    have hT : MeasurableSet T := ((meas_lay hU c).comp measurable_prodMk_left) hB
    let g : Smp → ℂ := fun ω => cis (ω 0 () ψ + C)
    have hev : Measurable fun ω : Smp => ω 0 () ψ := (LQGMetric.measurable_distOn_apply ψ).comp ((measurable_pi_apply (() : Idx 0)).comp (measurable_pi_apply 0))
    have hg : Measurable g := N27_1Fin.cis_cont.measurable.comp (hev.add_const _)
    have l1 : ∫ x in Prod.snd ⁻¹' B, cis (x.1 φ) ∂Q.map (fun p => (p.1, ly c ((p.1, e), p.2))) =
        ∫ p in (fun p : Fld U × Smp => up c ((p.1, e), p.2)) ⁻¹' (cv ⁻¹' T), g (up c ((p.1, e), p.2)) ∂Q := by
      rw [setIntegral_map (f := fun x : Fld U × Layer => cis (x.1 φ)) (measurable_snd hB)
        ((P214.meas_ch U φ).comp measurable_fst).aestronglyMeasurable hr.aemeasurable]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      show cis (p.1 φ) = cis (up c ((p.1, e), p.2) 0 () ψ + C)
      rw [(psh_rule hU c e φ).1 p.1]
      unfold up; rw [Function.update_self]
    have l2 : ∫ p in (fun p : Fld U × Smp => up c ((p.1, e), p.2)) ⁻¹' (cv ⁻¹' T), g (up c ((p.1, e), p.2)) ∂Q =
        ∫ ω in cv ⁻¹' T, g ω ∂smp := by
      have h := setIntegral_map (μ := Q) (f := g) (hcv hT) hg.aestronglyMeasurable hu.aemeasurable
      rw [up_law hU c e] at h
      exact h.symm
    have l3 : ∫ ω in cv ⁻¹' T, g ω ∂smp = ∫ ω in cv ⁻¹' T, P214.cf U φ (lay c (e, cv ω)) ∂smp := by
      have h1 : ∀ ω, g ω = Complex.exp (Complex.I * (C : ℂ)) * Complex.exp (Complex.I * (ω 0 () ψ : ℂ)) := fun ω => by
        show Complex.exp _ = _
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [h1]
      rw [integral_const_mul, all_char ψ hT, ← integral_const_mul]
      refine integral_congr_ae (ae_restrict_of_ae (ae_gd.mono fun ω h => ?_))
      exact (cf_lay hU c e h.sa h.nice.thin φ).symm
    have hcf : AEStronglyMeasurable (fun ω : Smp => P214.cf U φ (lay c (e, cv ω))) smp :=
      (P214.aesm_cf U _ φ).comp_measurable (((meas_lay hU c).comp measurable_prodMk_left).comp hcv)
    have l4 : ∫ ω in cv ⁻¹' T, P214.cf U φ (lay c (e, cv ω)) ∂smp =
        ∫ p in (fun p : Fld U × Smp => up c ((p.1, e), p.2)) ⁻¹' (cv ⁻¹' T), P214.cf U φ (ly c ((p.1, e), p.2)) ∂Q := by
      have h := setIntegral_map (μ := Q) (f := fun ω => P214.cf U φ (lay c (e, cv ω))) (hcv hT) (by rw [up_law hU c e]; exact hcf) hu.aemeasurable
      rw [up_law hU c e] at h
      exact h
    have l5 : ∫ x in Prod.snd ⁻¹' B, P214.cf U φ x.2 ∂Q.map (fun p => (p.1, ly c ((p.1, e), p.2))) =
        ∫ p in (fun p : Fld U × Smp => up c ((p.1, e), p.2)) ⁻¹' (cv ⁻¹' T), P214.cf U φ (ly c ((p.1, e), p.2)) ∂Q :=
      setIntegral_map (f := fun x : Fld U × Layer => P214.cf U φ x.2) (measurable_snd hB)
        ((P214.aesm_cf U _ _).comp_measurable measurable_snd) hr.aemeasurable
    exact l1.trans (l2.trans (l3.trans (l4.trans l5.symm)))

end CriticalFK.P210
