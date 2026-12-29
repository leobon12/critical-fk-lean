import CriticalFK.P25Tree

/-! P25, existence: splitting finitely many nodes of the tree does not change the mean of the
characters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open QuantumZipper (zeroGFFTestCov)
open InteractingSLE.LocalSets (zeroGFFTestCov_self_nonneg)
open scoped ENNReal Classical
namespace CriticalFK.P25

/-- The exponent of a cell. -/
def ee (f : SphereMap) (x : ℝ × ℝ) (Φ : HTest) : ℂ :=
  Complex.I * ((∫ z in V f, two x.1 x.2 (iv f z) * Φ z : ℝ) : ℂ) -
    ((1 / 2 * zeroGFFTestCov (V f) Φ Φ : ℝ) : ℂ)

theorem exp_ee (f : SphereMap) (x : ℝ × ℝ) (Φ : HTest) :
    Complex.exp (ee f x Φ) = gc (V f) (fun z => two x.1 x.2 (iv f z)) Φ := rfl

theorem ee_re (f : SphereMap) (x : ℝ × ℝ) (Φ : HTest) :
    (ee f x Φ).re = -(1 / 2 * zeroGFFTestCov (V f) Φ Φ) := by
  simp [ee]

theorem ee_re_nonpos {f : SphereMap} (hf : Gd f) (x : ℝ × ℝ) (Φ : HTest) : (ee f x Φ).re ≤ 0 := by
  rw [ee_re]
  have := zeroGFFTestCov_self_nonneg hf.V_open hf.V_sub Φ
  linarith

theorem Gd.disj {f : SphereMap} (hf : Gd f) {A A' : Set ℂ} (hA : A ⊆ H) (hA' : A' ⊆ H)
    (h : Disjoint A A') : Disjoint (localCoord f '' A) (localCoord f '' A') := by
  refine disjoint_left.2 ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  exact disjoint_left.1 h ha (hf.injOn (hA' hb) (hA ha) e ▸ hb)

/-- The exponent of the union of the cells of a splitting is the sum of the exponents. -/
theorem split_sum {S : Spl} {x : ℝ × ℝ} {B : ℝ} (hS : S.Ok x B) {f : SphereMap} (hf : Gd f) {c : Curve}
    (hc : ∀ i, c ∈ S.ok i → ∀ z ∈ H, S.M c (localCoord (S.kid i c) z) = two (S.lr i).1 (S.lr i).2 z)
    (Φ : HTest) :
    ∃ t : ℂ, HasSum (fun i => if c ∈ S.ok i then ee (f ∘ S.kid i c) (S.lr i) Φ else 0) t ∧
      Complex.exp t = gc (localCoord f '' S.reg c) (fun z => S.M c (iv f z)) Φ := by
  set D : Ix → Set ℂ := fun i => if c ∈ S.ok i then V (f ∘ S.kid i c) else ∅ with hD
  have hg : ∀ i, Gd (f ∘ S.kid i c) := fun i => hf.comp (hS.gd i c)
  have hDo : ∀ i, IsOpen (D i) := fun i => by
    simp only [hD]; split_ifs
    · exact (hg i).V_open
    · exact isOpen_empty
  have hDH : ∀ i, D i ⊆ H := fun i => by
    simp only [hD]; split_ifs
    · exact (hg i).V_sub
    · exact empty_subset _
  have hDd : Pairwise fun i j => Disjoint (D i) (D j) := fun i j hij => by
    by_cases hi : c ∈ S.ok i <;> by_cases hj : c ∈ S.ok j <;> simp only [hD, hi, hj, if_true, if_false,
      disjoint_empty, empty_disjoint]
    rw [V_comp (hS.gd i c), V_comp (hS.gd j c)]
    exact hf.disj (hS.gd i c).V_sub (hS.gd j c).V_sub
      (hS.disj c i j hij hi hj)
  have hU : ⋃ i, D i = localCoord f '' S.reg c := by
    unfold Spl.reg
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    by_cases hi : c ∈ S.ok i
    · simp only [hD, hi, if_true, iUnion_true]; exact V_comp (hS.gd i c)
    · simp only [hD, hi, if_false, iUnion_false, image_empty]
  have hUo : IsOpen (⋃ i, D i) := isOpen_iUnion hDo
  have hUH : (⋃ i, D i) ⊆ H := iUnion_subset hDH
  have hval : ∀ i, c ∈ S.ok i → ∀ z ∈ V (f ∘ S.kid i c),
      S.M c (iv f z) = two (S.lr i).1 (S.lr i).2 (iv (f ∘ S.kid i c) z) := by
    rintro i hi _ ⟨w, hw, rfl⟩
    rw [(hg i).iv_coord hw, comp_coord (hS.gd i c) hw,
      hf.iv_coord ((hS.gd i c).coe hw).1, hc i hi w hw]
  have hint : IntegrableOn (fun z => S.M c (iv f z) * Φ z) (⋃ i, D i) := by
    have hΦi : Integrable (Φ : ℂ → ℝ) :=
      Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport
    have hsub : (⋃ i, D i) ⊆ V f := by
      rw [hU]; refine image_mono ?_
      exact iUnion_subset fun i => iUnion_subset fun _ => (hS.gd i c).V_sub
    have hm : AEStronglyMeasurable (fun z => S.M c (iv f z)) (volume.restrict (⋃ i, D i)) :=
      ((hS.mM c).comp_aemeasurable
        ((hf.cont_iv.mono hsub).aemeasurable hUo.measurableSet)).aestronglyMeasurable
    refine Integrable.mono' (g := fun z => B * |Φ z|) (hΦi.abs.const_mul B).integrableOn
      (hm.mul Φ.continuous.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' hUo.measurableSet).2 (ae_of_all _ fun z hz => ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    by_cases hci : c ∈ S.ok i
    · simp only [hD, hci, if_true] at hi
      rw [Real.norm_eq_abs, abs_mul, hval i hci z hi]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]
      exact two_mem (iv_mem hi).1 (abs_le.1 (hS.bd i).1) (abs_le.1 (hS.bd i).2)
    · simp [hD, hci] at hi
  have h1 := mean_hasSum hDo hDd hint
  have h2 := green_hasSum hDo hDH hDd Φ
  have h3 := ((Complex.hasSum_ofReal.2 h1).mul_left Complex.I).sub
    (Complex.hasSum_ofReal.2 (h2.mul_left (1 / 2)))
  refine ⟨_, h3.congr_fun fun i => ?_, ?_⟩
  · by_cases hi : c ∈ S.ok i
    · simp only [hD, hi, if_true, ee]
      rw [setIntegral_congr_fun (g := fun z => S.M c (iv f z) * Φ z) (hg i).V_open.measurableSet
        fun z hz => by simp only [hval i hi z hz]]
    · simp only [hD, hi, if_false, Measure.restrict_empty, integral_zero_measure, green_empty]
      simp
  · rw [hU]; rfl

/-- **One splitting inside a cell.** -/
theorem split_id {S : Spl} {x : ℝ × ℝ} {B : ℝ} (hS : S.Ok x B) {f : SphereMap} (hf : Gd f)
    (Φ : HTest) : ∫ c, Complex.exp (∑' i, if c ∈ S.ok i then ee (f ∘ S.kid i c) (S.lr i) Φ else 0)
      ∂S.law = Complex.exp (ee f x Φ) := by
  have := hS.prob
  have hv := hS.val
  have h := push hf (μ := S.law) (D := S.reg) (m := S.M) (m0 := two x.1 x.2) (B := B) (by
    filter_upwards [hv] with c hc
    refine ⟨isOpen_iUnion fun i => isOpen_iUnion fun _ => (hS.gd i c).V_open,
      iUnion_subset fun i => iUnion_subset fun _ => (hS.gd i c).V_sub, hS.mM c, fun z hz => ?_⟩
    simp only [Spl.reg, mem_iUnion] at hz
    obtain ⟨i, hi, w, hw, rfl⟩ := hz
    rw [hc i hi w hw, abs_le]
    exact two_mem hw (abs_le.1 (hS.bd i).1) (abs_le.1 (hS.bd i).2)) (measurable_two _ _)
    (fun z hz => abs_le.2 (two_mem hz (abs_le.1 hS.bx.1) (abs_le.1 hS.bx.2))) hS.id Φ
  rw [exp_ee, ← h.2]
  refine integral_congr_ae ?_
  filter_upwards [hv] with c hc
  obtain ⟨t, ht, he⟩ := split_sum hS hf hc Φ
  rw [ht.tsum_eq, he]

end CriticalFK.P25
