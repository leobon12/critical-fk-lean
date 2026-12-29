import CriticalFK.P341Variance
import CriticalFK.S16DefsSurvey

/-! P556: a reading of points of the plane, whose values at two points are functions of the profiles in two disjoint balls,
is a function of the input at almost every point (p. 144, the variance argument). Abstract measure theory. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace CriticalFK.P556

/-- Product rule for two coordinates, integrated. -/
theorem mul_of_products {Y : Type*} [MeasurableSpace Y] {K : Measure (ℕ → Y)} {i j : ℕ} (hij : i ≠ j)
    (h : ∀ A : ℕ → Set Y, (∀ i, MeasurableSet (A i)) →
      K {z | ∀ l ∈ ({i, j} : Finset ℕ), z l ∈ A l} = ∏ l ∈ ({i, j} : Finset ℕ), K {z | z l ∈ A l})
    {g g' : Y → ℝ} (hg : Measurable g) (hg' : Measurable g') :
    ∫ z, g (z i) * g' (z j) ∂K = (∫ z, g (z i) ∂K) * ∫ z, g' (z j) ∂K := by
  have hI : IndepFun (fun z : ℕ → Y => z i) (fun z : ℕ → Y => z j) K := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    classical
    have h1 := h (fun l => if l = i then s else t) fun l => by
      by_cases hl : l = i <;> simp [hl, hs, ht]
    rw [Finset.prod_pair hij] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, ite_true, ite_eq_right hij.symm] at h1
    exact h1
  exact (hI.comp hg hg').integral_fun_mul_eq_mul_integral
    (hg.comp (measurable_pi_apply i)).aestronglyMeasurable (hg'.comp (measurable_pi_apply j)).aestronglyMeasurable

variable {Ω E F Y : Type} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  [MeasurableSpace F] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- The mean of the reading at the point z given the input v. -/
def meanOf (P : Measure Ω) [IsFiniteMeasure P] (S : Ω → E) (V : Ω → F) (R : ℂ × E → ℝ) (p : ℂ × F) : ℝ :=
  ∫ s, R (p.1,s) ∂condDistrib S V P p.2

theorem meanOf_measurable (P : Measure Ω) [IsFiniteMeasure P] (S : Ω → E) (V : Ω → F) {R : ℂ × E → ℝ}
    (hR : Measurable R) : Measurable (meanOf P S V R) := by
  let κ : Kernel (ℂ × F) E := (condDistrib S V P).comap Prod.snd measurable_snd
  have h : StronglyMeasurable fun q : (ℂ × F) × E => R (q.1.1,q.2) :=
    (hR.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
  exact (h.integral_kernel_prod_right' (κ := κ)).measurable

theorem determined (P : Measure Ω) [IsProbabilityMeasure P] {S : Ω → E} (hS : Measurable S) {V : Ω → F}
    (hV : AEMeasurable V P) {R : ℂ × E → ℝ} (hR : Measurable R) (hb : ∃ B : ℝ, ∀ p, |R p| ≤ B) {Z : Ω → ℕ → Y}
    (hZ : Measurable Z) {sep : Finset ℕ → Prop} (hp : S16.ProductsGiven P V Z sep)
    (hl : ∀ z w : ℂ, z ≠ w → ∃ i j, i ≠ j ∧ sep {i, j} ∧ ∃ g g' : Y → ℝ, Measurable g ∧ Measurable g' ∧
      (∀ ω, R (z,S ω) = g (Z ω i)) ∧ ∀ ω, R (w,S ω) = g' (Z ω j)) :
    ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ ω ∂P, R (z,S ω) = meanOf P S V R (z,V ω) := by
  obtain ⟨B, hB⟩ := hb
  let V' := hV.mk V
  have hV' : Measurable V' := hV.measurable_mk
  have hVe : V =ᵐ[P] V' := hV.ae_eq_mk
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0,Classical.arbitrary E))
  have hM := meanOf_measurable P S V hR
  have hMb : ∀ p, |meanOf P S V R p| ≤ B := fun p => by
    have := norm_integral_le_of_norm_le_const (μ := condDistrib S V P p.2) (f := fun s => R (p.1,s)) (C := B)
      (ae_of_all _ fun s => hB _)
    simpa [meanOf] using this
  have hRz (z : ℂ) : Measurable fun s => R (z,s) := hR.comp measurable_prodMk_left
  have int {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ ω, |f ω| ≤ C) : Integrable f P :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ h)
  have m1 (z : ℂ) : (fun ω => meanOf P S V R (z,V' ω)) =ᵐ[P]
      P[fun ω => R (z,S ω) | MeasurableSpace.comap V' inferInstance] := by
    have h := condExp_ae_eq_integral_condDistrib (μ := P) hV' hS.aemeasurable (hRz z).stronglyMeasurable
      (int ((hRz z).comp hS) fun ω => hB _)
    rw [← condDistrib_congr_right hVe] at h
    exact h.symm
  have main (n : ℕ) : ∀ᵐ p ∂P.prod (volume.restrict (Metric.ball (0:ℂ) n)),
      R (p.2,S p.1) = meanOf P S V R (p.2,V' p.1) := by
    refine P341.variance (MeasurableSpace.comap V' inferInstance) P _ (fun ω z => R (z,S ω))
      (fun ω z => meanOf P S V R (z,V' ω)) hV'.comap_le Metric.isBounded_ball
      (hR.comp (measurable_snd.prodMk (hS.comp measurable_fst))) ⟨B, fun ω z => hB _⟩
      ⟨hM.comp (measurable_snd.prodMk (hV'.comp measurable_fst)), ⟨B, fun ω z => hMb _⟩, ae_of_all _ m1,
        ae_of_all _ fun p hne => ?_⟩
    obtain ⟨i, j, hij, hs, g, g', hg, hg', e1, e2⟩ := hl _ _ hne
    have bz : ∀ ω, |g (Z ω i)| ≤ B := fun ω => e1 ω ▸ hB _
    have bw : ∀ ω, |g' (Z ω j)| ≤ B := fun ω => e2 ω ▸ hB _
    have hi : Measurable fun z : ℕ → Y => z i := measurable_pi_apply i
    have hj : Measurable fun z : ℕ → Y => z j := measurable_pi_apply j
    have c1 := condExp_ae_eq_integral_condDistrib (μ := P) hV' hZ.aemeasurable (hg.comp hi).stronglyMeasurable
      (int ((hg.comp hi).comp hZ) bz)
    have c2 := condExp_ae_eq_integral_condDistrib (μ := P) hV' hZ.aemeasurable (hg'.comp hj).stronglyMeasurable
      (int ((hg'.comp hj).comp hZ) bw)
    have c3 := condExp_ae_eq_integral_condDistrib (μ := P) hV' hZ.aemeasurable
      ((hg.comp hi).mul (hg'.comp hj)).stronglyMeasurable (int (((hg.comp hi).mul (hg'.comp hj)).comp hZ) (C := B * B)
        fun ω => by
          change |g (Z ω i) * g' (Z ω j)| ≤ _
          rw [abs_mul]
          exact mul_le_mul (bz ω) (bw ω) (abs_nonneg _) hB0)
    rw [← condDistrib_congr_right hVe] at c1 c2 c3
    have hp' := ae_of_ae_map hV hp
    simp only [e1, e2] at m1 ⊢
    have m1' := m1 p.1
    have m2' := m1 p.2
    simp only [e1] at m1'
    simp only [e2] at m2'
    filter_upwards [c1, c2, c3, m1', m2', hp', hVe] with ω a1 a2 a3 b1 b2 hω hv
    rw [b1, b2]
    refine Eq.trans a3 ?_
    refine Eq.trans ?_ (congrArg₂ (· * ·) a1.symm a2.symm)
    have := mul_of_products hij (hω _ hs) hg hg'
    rw [hv] at this
    exact this
  have hm : MeasurableSet {q : ℂ × Ω | R (q.1,S q.2) = meanOf P S V R (q.1,V' q.2)} :=
    measurableSet_eq_fun (hR.comp (measurable_fst.prodMk (hS.comp measurable_snd)))
      (hM.comp (measurable_fst.prodMk (hV'.comp measurable_snd)))
  have hn (n : ℕ) : ∀ᵐ z ∂volume.restrict (Metric.ball (0:ℂ) n), ∀ᵐ ω ∂P,
      R (z,S ω) = meanOf P S V R (z,V' ω) := by
    refine (Measure.ae_prod_iff_ae_ae hm).1 ?_
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae (main n)
  have hall : ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ ω ∂P, R (z,S ω) = meanOf P S V R (z,V' ω) := by
    have := (ae_restrict_iUnion_iff (μ := (volume : Measure ℂ)) (fun n : ℕ => Metric.ball (0:ℂ) n) _).2 hn
    rwa [Metric.iUnion_ball_nat, Measure.restrict_univ] at this
  filter_upwards [hall] with z hz
  filter_upwards [hz, hVe] with ω h1 h2
  rw [h1, h2]

/-- What a random variable which is a function of Z says about the conditional laws of Z: they sit on one value. -/
theorem kernel_value {W : Type} [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W] (P : Measure Ω) [IsFiniteMeasure P]
    {V : Ω → F} (hV : AEMeasurable V P) {Z : Ω → W} (hZ : AEMeasurable Z P) {G : W → ℝ} (hG : Measurable G) {M : F → ℝ}
    (hM : Measurable M) (h : ∀ᵐ ω ∂P, G (Z ω) = M (V ω)) :
    ∀ᵐ v ∂P.map V, ∀ᵐ w ∂condDistrib Z V P v, G w = M v := by
  have hm : MeasurableSet {p : F × W | G p.2 = M p.1} :=
    measurableSet_eq_fun (hG.comp measurable_snd) (hM.comp measurable_fst)
  refine Measure.ae_ae_of_ae_compProd (p := fun p : F × W => G p.2 = M p.1) ?_
  rw [compProd_map_condDistrib hV hZ]
  exact (ae_map_iff (hV.prodMk hZ) hm).2 h

end CriticalFK.P556
