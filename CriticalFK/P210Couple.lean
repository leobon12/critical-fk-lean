import CriticalFK.P210Mean
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N5_3FinCore
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.CondDistrib

/-! P210 (Lemma 6.5): given the curves of depth smaller than `n`, the root field has the Gaussian
law of the layer of depth `n`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5K (gCF)

theorem cht_congr {z y : Cvs} : ∀ {n : ℕ}, (∀ j < n, z j = y j) → cht z n = cht y n ∧ ok z n = ok y n
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := cht_congr (n := n) fun j hj => h j (by omega)
    have h3 := h n (by omega)
    constructor
    · funext i; show cht z n i.1 ∘ _ = cht y n i.1 ∘ _; rw [h1, h3]
    · funext i; show (ok z n i.1 ∧ _) = (ok y n i.1 ∧ _); rw [h2, h3]

theorem fine_congr {z y : Cvs} {n : ℕ} (h : ∀ j < n, z j = y j) : Fine z n ↔ Fine y n :=
  forall₂_congr fun j hj => by rw [h j hj]

theorem mn_congr {z y : Cvs} {n : ℕ} (h : ∀ j < n, z j = y j) : mn z n = mn y n := by
  funext w
  have key : ∀ (C D : Idx n → SphereMap) (p q : Idx n → Prop), C = D → p = q →
      (if h : ∃ i v, p i ∧ v ∈ H ∧ localCoord (C i) v = w then (ty n h.choose).mean h.choose_spec.choose else 0) =
      if h : ∃ i v, q i ∧ v ∈ H ∧ localCoord (D i) v = w then (ty n h.choose).mean h.choose_spec.choose else 0 := by
    rintro C _ p _ rfl rfl; rfl
  exact key _ _ _ _ (cht_congr h).1 (cht_congr h).2

theorem out_congr {z y : Cvs} {n : ℕ} (h : ∀ j < n, z j = y j) : out z n = out y n := by
  unfold out pc
  rw [(cht_congr h).1, (cht_congr h).2]

theorem past_at (ω : Smp) {n j : ℕ} (h : j < n) : past n ω j = cv ω j := by unfold past; rw [ite_eq_left h]

/-- Conditioning on a map. -/
theorem fiber {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → X} (hf : Measurable f) {g : Ω → Y} (hg : Measurable g) {ν : Measure Y} [IsProbabilityMeasure ν]
    (hprod : P.map (fun ω => (f ω, g ω)) = (P.map f).prod ν) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∃ κ : Kernel X Ω, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map f, (∀ᵐ ω ∂κ x, f ω = x ∧ p ω) ∧ (κ x).map g = ν) ∧
      ∀ B, MeasurableSet B → ∀ F : Ω → ℂ, Integrable F P → ∫ ω in f ⁻¹' B, F ω ∂P = ∫ x in B, ∫ ω, F ω ∂κ x ∂P.map f := by
  have hPf : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  let κ : Kernel X Ω := condDistrib (id : Ω → Ω) f P
  have hj : Measurable fun ω => (f ω, ω) := hf.prodMk measurable_id
  have hd : (P.map f) ⊗ₘ κ = P.map fun ω => (f ω, ω) :=
    compProd_map_condDistrib hf.aemeasurable aemeasurable_id
  have hq : P.map (fun ω => (f ω, ω)) = (P.map f) ⊗ₘ κ := hd.symm
  refine ⟨κ, inferInstance, ?_, fun B hB F hF => ?_⟩
  · have a1 : ∀ᵐ x ∂P.map f, ∀ᵐ ω ∂κ x, f ω = x := by
      refine Measure.ae_ae_of_ae_compProd (p := fun q => f q.2 = q.1) ?_
      rw [hd]
      exact (ae_map_iff hj.aemeasurable (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).2 (ae_of_all _ fun _ => rfl)
    have a2 : ∀ᵐ x ∂P.map f, ∀ᵐ ω ∂κ x, p ω := by
      obtain ⟨G, g1, g2, g3⟩ := N5_3Fin.ae_measurable_set hp
      have : ∀ᵐ x ∂P.map f, ∀ᵐ ω ∂κ x, ω ∈ G := by
        refine Measure.ae_ae_of_ae_compProd (p := fun q => q.2 ∈ G) ?_
        rw [hd]
        exact (ae_map_iff hj.aemeasurable (measurable_snd g1)).2 g3
      exact this.mono fun x hx => hx.mono g2
    have a3 : κ.map g =ᵐ[P.map f] Kernel.const X ν := by
      have hM : IsMarkovKernel (κ.map g) := Kernel.IsMarkovKernel.map κ hg
      refine Kernel.ae_eq_of_compProd_eq ?_
      rw [Measure.compProd_const, ← hprod, Measure.compProd_map hg, hd, Measure.map_map (measurable_id.prodMap hg) hj]
      rfl
    filter_upwards [a1, a2, a3] with x x1 x2 x3
    refine ⟨x1.and x2, ?_⟩
    rw [← Kernel.map_apply κ hg, x3, Kernel.const_apply]
  · have hi : Integrable (fun q : X × Ω => F q.2) ((P.map f) ⊗ₘ κ) := by
      rw [hd]
      have hF2 : AEStronglyMeasurable (fun q : X × Ω => F q.2) (P.map fun ω => (f ω, ω)) := by
        have hs : (P.map fun ω => (f ω, ω)).map Prod.snd = P := by rw [Measure.map_map measurable_snd hj]; exact Measure.map_id
        exact (show AEStronglyMeasurable F ((P.map fun ω => (f ω, ω)).map Prod.snd) by rw [hs]; exact hF.1).comp_measurable measurable_snd
      exact (integrable_map_measure hF2 hj.aemeasurable).2 hF
    have h1 := Measure.setIntegral_compProd (μ := P.map f) (κ := κ) hB MeasurableSet.univ (f := fun q : X × Ω => F q.2) hi.integrableOn
    simp only [Measure.restrict_univ] at h1
    rw [← h1, hd, setIntegral_map (hB.prod MeasurableSet.univ) (hd ▸ hi.1) hj.aemeasurable]
    congr 2
    ext ω; simp

instance : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
instance : StandardBorelSpace Curve := inferInstance

/-- The fields with the Sobolev bound. -/
theorem sob_set : ∃ S : Set HField, MeasurableSet S ∧ (∀ u ∈ S, NegSobolev (1 / 8) u) ∧ ∀ᵐ ω ∂smp, ω 0 () ∈ S := by
  obtain ⟨S, h1, h2, h3⟩ := N5_3Fin.exists_sobolev_set (k := 4) (w := Ty.root.word) Ty.ordinary_four Ty.root.word_legal (s := 1 / 8) (by norm_num)
  refine ⟨S, h1, h2, ?_⟩
  rw [Ty.word_field (τ := .root) trivial] at h3
  have h4 : smp.map (fun ω : Smp => ω 0 ()) = Ty.root.law := fd_law 0 ()
  rw [← h4] at h3
  exact ae_of_ae_map ((measurable_pi_apply _).comp (measurable_pi_apply 0)).aemeasurable h3

/-- The conditional characteristic function at depth `n`. -/
def chr (n : ℕ) (Φ : HTest) (ω : Smp) : ℂ := gCF (outW (cv ω) n) (mn (cv ω) n) Φ

/-- **The coupling at depth `n`.** -/
theorem depth_char (n : ℕ) (Φ : HTest) : AEStronglyMeasurable (chr n Φ) smp ∧ ∀ {B : Set Cvs}, MeasurableSet B →
    ∫ ω in past n ⁻¹' B, Complex.exp (Complex.I * (ω 0 () Φ : ℂ)) ∂smp = ∫ ω in past n ⁻¹' B, chr n Φ ω ∂smp := by
  obtain ⟨S, s1, s2, s3⟩ := sob_set
  have hX : Measurable fun ω : Smp => ω 0 () := (measurable_pi_apply _).comp (measurable_pi_apply 0)
  have hF : Measurable fun ω : Smp => Complex.exp (Complex.I * (ω 0 () Φ : ℂ)) := (ev_meas Φ).comp hX
  obtain ⟨κ, k1, k2, k3⟩ := fiber (P := smp) (measurable_past n) (measurable_fd n) (tree_law n) (p := fun ω => (∀ n, Fine (cv ω) n) ∧ ω 0 () ∈ S) (ae_fine.and s3)
  have h1 : ∀ᵐ x ∂smp.map (past n), (∫ ω, Complex.exp (Complex.I * (ω 0 () Φ : ℂ)) ∂κ x) = gCF (outW x n) (mn x n) Φ := by
    filter_upwards [k2] with x hx
    obtain ⟨x1, x2⟩ := hx
    have hfin : Fine x n := by
      obtain ⟨ω, h1, h2, -⟩ := x1.exists
      refine (fine_congr fun j hj => ?_).1 (h2 n)
      rw [← h1, past_at ω hj]
    refine couple hfin hX (measurable_fd n) x2 ?_ s1 s2 (x1.mono fun ω h => h.2.2) Φ
    filter_upwards [x1] with ω hω i hi
    have hc : ∀ j < n, x j = cv ω j := fun j hj => by rw [← hω.1, past_at ω hj]
    rw [(cht_congr hc).2] at hi
    rw [(cht_congr hc).1]
    exact fd_pul (hω.2.1 n) hi
  have hi : Integrable (fun ω : Smp => Complex.exp (Complex.I * (ω 0 () Φ : ℂ))) smp :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun ω => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have h2 : ∀ ω, chr n Φ ω = gCF (outW (past n ω) n) (mn (past n ω) n) Φ := fun ω => by
    have hc : ∀ j < n, cv ω j = past n ω j := fun j hj => (past_at ω hj).symm
    unfold chr outW
    rw [out_congr hc, mn_congr hc]
  have h3 : AEStronglyMeasurable (fun x => gCF (outW x n) (mn x n) Φ) (smp.map (past n)) := by
    have : AEStronglyMeasurable (fun x => ∫ ω, Complex.exp (Complex.I * (ω 0 () Φ : ℂ)) ∂κ x) (smp.map (past n)) :=
      (StronglyMeasurable.integral_kernel (κ := κ) hF.stronglyMeasurable).aestronglyMeasurable
    exact this.congr h1
  refine ⟨(h3.comp_measurable (measurable_past n)).congr (ae_of_all _ fun ω => (h2 ω).symm), fun {B} hB => ?_⟩
  rw [k3 B hB _ hi, setIntegral_congr_ae hB (h1.mono fun x hx _ => hx)]
  simp only [h2]
  exact setIntegral_map hB h3 (measurable_past n).aemeasurable

end CriticalFK.P210
