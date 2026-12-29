import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! P467, part 2: conditional independence as identities of integrals, and its composition. `CI μ Λ R κ`: given `Λ` the elements `R i` are independent with the
laws `κ i (Λ ω)`. If every law `κ i l` has the same property for a second family `r i j`, with data `lam i`, then so has the family `r i j (R i)` given
`Λ` and all `lam i (R i)`. This is the induction over the levels. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467

variable {Ω L L' Y Y' ι J : Type} [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSpace L'] [MeasurableSpace Y] [MeasurableSpace Y']

/-- One test of conditional independence. -/
def Test (μ : Measure Ω) (Λ : Ω → L) (R : ι → Ω → Y) (κ : ι → L → Measure Y) (S : Finset ι) (F : ι → Y → ℝ≥0∞) (g : L → ℝ≥0∞) : Prop :=
  ∫⁻ ω, g (Λ ω) * ∏ i ∈ S, F i (R i ω) ∂μ = ∫⁻ ω, g (Λ ω) * ∏ i ∈ S, ∫⁻ y, F i y ∂κ i (Λ ω) ∂μ

/-- **Given `Λ` the `R i` are independent with the laws `κ i Λ`.** -/
def CI (μ : Measure Ω) (Λ : Ω → L) (R : ι → Ω → Y) (κ : ι → L → Measure Y) : Prop :=
  ∀ (S : Finset ι) (F : ι → Y → ℝ≥0∞) (g : L → ℝ≥0∞), Measurable g → (∀ i, Measurable (F i)) → Test μ Λ R κ S F g

theorem meas_int {κ : L → Measure Y} (hκ : Measurable κ) {F : Y → ℝ≥0∞} (hF : Measurable F) : Measurable fun l => ∫⁻ y, F y ∂κ l :=
  (Measure.measurable_lintegral hF).comp hκ

theorem wd {μ : Measure Ω} {w f : Ω → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f) : ∫⁻ ω, f ω ∂(μ.withDensity w) = ∫⁻ ω, w ω * f ω ∂μ :=
  lintegral_withDensity_eq_lintegral_mul _ hw hf

/-- Two finite measures on `L × (ι → L')` which agree on boxes. -/
theorem ext_box {ν ν' : Measure (L × (ι → L'))} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (h : ∀ (A : Set L) (I : Finset ι) (B : ι → Set L'), MeasurableSet A → (∀ i, MeasurableSet (B i)) →
      ν (A ×ˢ (I : Set ι).pi B) = ν' (A ×ˢ (I : Set ι).pi B)) : ν = ν' := by
  have h1 : ∀ A, MeasurableSet A → (ν.restrict (A ×ˢ univ)).map Prod.snd = (ν'.restrict (A ×ˢ univ)).map Prod.snd := fun A hA => by
    have e : ∀ (ρ : Measure (L × (ι → L'))) {T : Set (ι → L')}, MeasurableSet T → (ρ.restrict (A ×ˢ univ)).map Prod.snd T = ρ (A ×ˢ T) := fun ρ T hT => by
      rw [Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT)]
      congr 1; ext x; simp [and_comm]
    refine ext_of_generate_finite _ (generateFrom_squareCylinders (α := fun _ : ι => L')).symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) fun _ => MeasurableSet.univ) ?_ ?_
    · rintro T ⟨I, B, hB, rfl⟩
      have hB' : ∀ i, MeasurableSet (B i) := fun i => hB i (mem_univ i)
      have hT : MeasurableSet ((I : Set ι).pi B) := MeasurableSet.pi I.countable_toSet fun i _ => hB' i
      rw [e ν hT, e ν' hT, h A I B hA hB']
    · have := h A ∅ (fun _ => univ) hA fun _ => MeasurableSet.univ
      rw [e ν MeasurableSet.univ, e ν' MeasurableSet.univ]
      simpa using this
  refine Measure.ext_prod_iff.2 fun {A T} hA hT => ?_
  have h2 := congrArg (fun ρ : Measure (ι → L') => ρ T) (h1 A hA)
  simp only [Measure.map_apply measurable_snd hT, Measure.restrict_apply (measurable_snd hT)] at h2
  have e : (Prod.snd ⁻¹' T ∩ A ×ˢ univ : Set (L × (ι → L'))) = A ×ˢ T := by ext x; simp [and_comm]
  rwa [e] at h2

theorem iSup_mul_iSup_aux {f g : ℕ → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) : (⨆ n, f n) * ⨆ n, g n = ⨆ n, f n * g n := by
  refine le_antisymm ?_ (iSup_le fun n => mul_le_mul' (le_iSup f n) (le_iSup g n))
  simp only [ENNReal.iSup_mul, ENNReal.mul_iSup]
  exact iSup_le fun m => iSup_le fun n => (mul_le_mul' (hf (le_max_left n m)) (hg (le_max_right n m))).trans (le_iSup (fun n => f n * g n) (max n m))

theorem prod_iSup {S : Finset ι} {f : ι → ℕ → ℝ≥0∞} (hf : ∀ i, Monotone (f i)) : ∏ i ∈ S, ⨆ n, f i n = ⨆ n, ∏ i ∈ S, f i n := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha, ih]
    exact iSup_mul_iSup_aux (hf a) fun m n h => Finset.prod_le_prod fun i _ => hf i h

/-- It is enough to test with functions `≤ 1`. -/
theorem test_of_le {μ : Measure Ω} {Λ : Ω → L} {R : ι → Ω → Y} {κ : ι → L → Measure Y} {S : Finset ι} {g : L → ℝ≥0∞} (hΛ : Measurable Λ) (hR : ∀ i, Measurable (R i))
    (hκ : ∀ i, Measurable (κ i)) (hg : Measurable g)
    (h : ∀ F : ι → Y → ℝ≥0∞, (∀ i, Measurable (F i)) → (∀ i y, F i y ≤ 1) → Test μ Λ R κ S F g) {F : ι → Y → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    Test μ Λ R κ S F g := by
  let T : ℕ → ι → Y → ℝ≥0∞ := fun n i y => min (F i y) (n + 1)
  have hT : ∀ n i, Measurable (T n i) := fun n i => (hF i).min measurable_const
  have mono : ∀ i y, Monotone fun n => T n i y := fun i y m n hmn => min_le_min_left _ (by gcongr)
  have sup : ∀ i y, ⨆ n, T n i y = F i y := fun i y => by
    refine le_antisymm (iSup_le fun n => min_le_left _ _) (le_of_forall_lt fun c hc => ?_)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hc)
    exact lt_iSup_iff.2 ⟨n, lt_min hc (hn.trans_le (le_add_right le_rfl))⟩
  have h1 : ∀ n, Test μ Λ R κ S (T n) g := fun n => by
    have c0 : ((n : ℝ≥0∞) + 1) ≠ 0 := by simp
    have c1 : ((n : ℝ≥0∞) + 1) ≠ ⊤ := by finiteness
    have e : ∀ i y, T n i y = (n + 1) * ((n + 1 : ℝ≥0∞)⁻¹ * T n i y) := fun i y => by rw [← mul_assoc, ENNReal.mul_inv_cancel c0 c1, one_mul]
    have h2 := h (fun i y => (n + 1 : ℝ≥0∞)⁻¹ * T n i y) (fun i => (hT n i).const_mul _) fun i y => by
      rw [mul_comm, ← div_eq_mul_inv]; exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_right _ _)
    unfold Test at h2 ⊢
    simp only [lintegral_const_mul _ (hT n _), Finset.prod_mul_distrib, Finset.prod_const] at h2
    have a : ∀ x y : ℝ≥0∞, x * ((n + 1 : ℝ≥0∞)⁻¹ ^ S.card * y) = (n + 1 : ℝ≥0∞)⁻¹ ^ S.card * (x * y) := fun x y => by ring
    simp only [a] at h2
    rw [lintegral_const_mul, lintegral_const_mul] at h2
    · exact (ENNReal.mul_right_inj (by simp [c1]) (by simp)).1 h2
    · exact (hg.comp hΛ).mul (Finset.measurable_fun_prod _ fun i _ => (meas_int (hκ i) (hT n i)).comp hΛ)
    · exact (hg.comp hΛ).mul (Finset.measurable_fun_prod _ fun i _ => (hT n i).comp (hR i))
  have mc : ∀ (X : Ω → ℕ → ι → ℝ≥0∞) (Z : Ω → ι → ℝ≥0∞), (∀ n i, Measurable fun ω => X ω n i) → (∀ ω i, Monotone fun n => X ω n i) → (∀ ω i, ⨆ n, X ω n i = Z ω i) →
      ∫⁻ ω, g (Λ ω) * ∏ i ∈ S, Z ω i ∂μ = ⨆ n, ∫⁻ ω, g (Λ ω) * ∏ i ∈ S, X ω n i ∂μ := fun X Z hX hm hs => by
    rw [← lintegral_iSup]
    · refine lintegral_congr fun ω => ?_
      rw [← ENNReal.mul_iSup]
      congr 1
      rw [← prod_iSup fun i => hm ω i]
      exact Finset.prod_congr rfl fun i _ => (hs ω i).symm
    · exact fun n => (hg.comp hΛ).mul (Finset.measurable_fun_prod _ fun i _ => hX n i)
    · exact fun m n hmn ω => mul_le_mul_right (Finset.prod_le_prod fun i _ => hm ω i hmn) _
  unfold Test
  rw [mc (fun ω n i => T n i (R i ω)) _ (fun n i => (hT n i).comp (hR i)) (fun ω i => mono i _) fun ω i => sup i _,
    mc (fun ω n i => ∫⁻ y, T n i y ∂κ i (Λ ω)) _ (fun n i => (meas_int (hκ i) (hT n i)).comp hΛ)
      (fun ω i m n hmn => lintegral_mono fun y => mono i y hmn) fun ω i => ?_]
  · exact iSup_congr h1
  · rw [← lintegral_iSup (hT · i) fun m n hmn y => mono i y hmn]
    exact lintegral_congr fun y => sup i y

/-- **Composition.** -/
theorem CI.comp {μ : Measure Ω} [IsFiniteMeasure μ] {Λ : Ω → L} {R : ι → Ω → Y} {κ : ι → L → Measure Y} (hΛ : Measurable Λ) (hR : ∀ i, Measurable (R i))
    (hκ : ∀ i, Measurable (κ i)) (h : CI μ Λ R κ) {lam : ι → Y → L'} {r : ι → J → Y → Y'} {κ' : ι → J → L' → Measure Y'} (hl : ∀ i, Measurable (lam i))
    (hr : ∀ i j, Measurable (r i j)) (hκ' : ∀ i j, Measurable (κ' i j)) (hp : ∀ i j l, κ' i j l univ ≤ 1)
    (h' : ∀ (i : ι) (S : Finset J) (F : J → Y' → ℝ≥0∞) (g : L' → ℝ≥0∞), Measurable g → (∀ j, Measurable (F j)) →
      ∀ᵐ ω ∂μ, Test (κ i (Λ ω)) (lam i) (r i) (κ' i) S F g) :
    CI μ (fun ω => (Λ ω, fun i => lam i (R i ω))) (fun (q : ι × J) ω => r q.1 q.2 (R q.1 ω)) fun q l => κ' q.1 q.2 (l.2 q.1) := by
  intro S F₀ g hg hF₀
  have hΛ' : Measurable fun ω => (Λ ω, fun i => lam i (R i ω)) := hΛ.prodMk (measurable_pi_iff.2 fun i => (hl i).comp (hR i))
  have hκ₂ : ∀ q : ι × J, Measurable fun l : L × (ι → L') => κ' q.1 q.2 (l.2 q.1) := fun q => (hκ' _ _).comp ((measurable_pi_apply _).comp measurable_snd)
  refine test_of_le hΛ' (fun q => (hr _ _).comp (hR _)) hκ₂ hg (fun F hF hF1 => ?_) hF₀
  -- the two densities
  let u : Ω → ℝ≥0∞ := fun ω => ∏ q ∈ S, F q (r q.1 q.2 (R q.1 ω))
  let v : Ω → ℝ≥0∞ := fun ω => ∏ q ∈ S, ∫⁻ y, F q y ∂κ' q.1 q.2 (lam q.1 (R q.1 ω))
  have hu : Measurable u := Finset.measurable_fun_prod _ fun q _ => (hF q).comp ((hr _ _).comp (hR _))
  have hv : Measurable v := Finset.measurable_fun_prod _ fun q _ => (meas_int (hκ' _ _) (hF q)).comp ((hl _).comp (hR _))
  have u1 : ∀ ω, u ω ≤ 1 := fun ω => Finset.prod_le_one fun q _ => hF1 _ _
  have v1 : ∀ ω, v ω ≤ 1 := fun ω => Finset.prod_le_one fun q _ =>
    (lintegral_mono fun y => hF1 q y).trans (by rw [lintegral_const, one_mul]; exact hp _ _ _)
  have fin : ∀ w : Ω → ℝ≥0∞, (∀ ω, w ω ≤ 1) → IsFiniteMeasure (μ.withDensity w) := fun w h1 => isFiniteMeasure_withDensity
    (((lintegral_mono h1).trans_lt (by rw [lintegral_const, one_mul]; exact measure_lt_top μ univ)).ne)
  have := fin u u1; have := fin v v1
  have key : (μ.withDensity u).map (fun ω => (Λ ω, fun i => lam i (R i ω))) = (μ.withDensity v).map fun ω => (Λ ω, fun i => lam i (R i ω)) := by
    refine ext_box fun A I B hA hB => ?_
    have hbox : MeasurableSet (A ×ˢ (I : Set ι).pi B) := hA.prod (MeasurableSet.pi I.countable_toSet fun i _ => hB i)
    let K : Finset ι := I ∪ S.image Prod.fst
    let D : ι → L' → ℝ≥0∞ := fun i l => if i ∈ I then (B i).indicator 1 l else 1
    have hD : ∀ i, Measurable (D i) := fun i => by
      by_cases hi : i ∈ I
      · simp only [D, hi, ite_true]; exact measurable_one.indicator (hB i)
      · simp only [D, hi, ite_false]; exact measurable_const
    let P : ι → Finset J := fun i => (S.filter fun q => q.1 = i).image Prod.snd
    -- a product over `S` by groups
    have grp : ∀ f : ι × J → ℝ≥0∞, ∏ q ∈ S, f q = ∏ i ∈ K, ∏ j ∈ P i, f (i, j) := fun f => by
      rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.fst) (t := K) fun q hq => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_image fun a ha b hb hab => Prod.ext (((Finset.mem_filter.1 ha).2).trans (Finset.mem_filter.1 hb).2.symm) hab]
      exact Finset.prod_congr rfl fun q hq => by rw [← (Finset.mem_filter.1 hq).2]
    have ind : ∀ ω, (A ×ˢ (I : Set ι).pi B).indicator (1 : L × (ι → L') → ℝ≥0∞) (Λ ω, fun i => lam i (R i ω)) =
        A.indicator 1 (Λ ω) * ∏ i ∈ K, D i (lam i (R i ω)) := fun ω => by
      have e : ∏ i ∈ K, D i (lam i (R i ω)) = ∏ i ∈ I, (B i).indicator 1 (lam i (R i ω)) := by
        rw [← Finset.prod_subset (Finset.subset_union_left : I ⊆ K) fun i _ hi => by simp only [D, hi, ite_false]]
        exact Finset.prod_congr rfl fun i hi => by simp only [D, hi, ite_true]
      rw [e]
      by_cases h1 : Λ ω ∈ A
      · by_cases h2 : ∀ i ∈ I, lam i (R i ω) ∈ B i
        · rw [indicator_of_mem (show _ ∈ A ×ˢ (I : Set ι).pi B from ⟨h1, fun i hi => h2 i hi⟩), indicator_of_mem h1, Finset.prod_congr rfl fun i hi => indicator_of_mem (h2 i hi) _]; simp
        · push Not at h2
          obtain ⟨i, hi, h3⟩ := h2
          rw [indicator_of_notMem fun h4 => h3 (h4.2 i hi), Finset.prod_eq_zero hi (indicator_of_notMem h3 _), mul_zero]
      · rw [indicator_of_notMem fun h4 => h1 h4.1, indicator_of_notMem h1, zero_mul]
    have val : ∀ w : Ω → ℝ≥0∞, Measurable w → (μ.withDensity w).map (fun ω => (Λ ω, fun i => lam i (R i ω))) (A ×ˢ (I : Set ι).pi B) =
        ∫⁻ ω, A.indicator 1 (Λ ω) * (∏ i ∈ K, D i (lam i (R i ω))) * w ω ∂μ := fun w hw => by
      rw [← lintegral_indicator_one hbox, lintegral_map (measurable_one.indicator hbox) hΛ']
      refine (wd (f := fun ω => (A ×ˢ (I : Set ι).pi B).indicator 1 (Λ ω, fun i => lam i (R i ω))) hw ((measurable_one.indicator hbox).comp hΛ')).trans ?_
      exact lintegral_congr fun ω => by rw [ind, mul_comm]
    let Φ : ι → Y → ℝ≥0∞ := fun i y => D i (lam i y) * ∏ j ∈ P i, F (i, j) (r i j y)
    let Ψ : ι → Y → ℝ≥0∞ := fun i y => D i (lam i y) * ∏ j ∈ P i, ∫⁻ z, F (i, j) z ∂κ' i j (lam i y)
    have hΦ : ∀ i, Measurable (Φ i) := fun i => ((hD i).comp (hl i)).mul (Finset.measurable_fun_prod _ fun j _ => (hF _).comp (hr i j))
    have hΨ : ∀ i, Measurable (Ψ i) := fun i => ((hD i).comp (hl i)).mul (Finset.measurable_fun_prod _ fun j _ => (meas_int (hκ' i j) (hF _)).comp (hl i))
    have hA' : Measurable (A.indicator (1 : L → ℝ≥0∞)) := measurable_one.indicator hA
    calc _ = ∫⁻ ω, A.indicator 1 (Λ ω) * ∏ i ∈ K, Φ i (R i ω) ∂μ := by
          rw [val u hu]
          refine lintegral_congr fun ω => ?_
          rw [show u ω = _ from grp fun q => F q (r q.1 q.2 (R q.1 ω)), mul_assoc, ← Finset.prod_mul_distrib]
      _ = ∫⁻ ω, A.indicator 1 (Λ ω) * ∏ i ∈ K, ∫⁻ y, Φ i y ∂κ i (Λ ω) ∂μ := h K Φ _ hA' hΦ
      _ = ∫⁻ ω, A.indicator 1 (Λ ω) * ∏ i ∈ K, ∫⁻ y, Ψ i y ∂κ i (Λ ω) ∂μ := by
          have h1 : ∀ᵐ ω ∂μ, ∀ i ∈ K, ∫⁻ y, Φ i y ∂κ i (Λ ω) = ∫⁻ y, Ψ i y ∂κ i (Λ ω) :=
            (Finset.eventually_all K).2 fun i _ => h' i (P i) (fun j => F (i, j)) (D i) (hD i) fun j => hF _
          exact lintegral_congr_ae (h1.mono fun ω hω => congrArg (fun x => A.indicator (1 : L → ℝ≥0∞) (Λ ω) * x) (Finset.prod_congr rfl hω))
      _ = ∫⁻ ω, A.indicator 1 (Λ ω) * ∏ i ∈ K, Ψ i (R i ω) ∂μ := (h K Ψ _ hA' hΨ).symm
      _ = _ := by
          rw [val v hv]
          refine lintegral_congr fun ω => ?_
          rw [show v ω = _ from grp fun q => ∫⁻ y, F q y ∂κ' q.1 q.2 (lam q.1 (R q.1 ω)), mul_assoc, ← Finset.prod_mul_distrib]
  have val : ∀ w : Ω → ℝ≥0∞, Measurable w → ∫⁻ l, g l ∂(μ.withDensity w).map (fun ω => (Λ ω, fun i => lam i (R i ω))) =
      ∫⁻ ω, g (Λ ω, fun i => lam i (R i ω)) * w ω ∂μ := fun w hw => by
    rw [lintegral_map hg hΛ']
    refine (wd (f := fun ω => g (Λ ω, fun i => lam i (R i ω))) hw (hg.comp hΛ')).trans ?_
    exact lintegral_congr fun ω => mul_comm _ _
  have := val u hu
  rw [key, val v hv] at this
  exact this.symm

/-! ## Simple operations -/

/-- Fewer elements, less information. -/
theorem CI.sub {μ : Measure Ω} {Λ : Ω → L} {R : ι → Ω → Y} {κ : ι → L → Measure Y} (h : CI μ Λ R κ) {φ : J → ι} (hφ : Function.Injective φ) {p : L → L'}
    (hp : Measurable p) {κ' : J → L' → Measure Y} (hk : ∀ j, ∀ᵐ ω ∂μ, κ (φ j) (Λ ω) = κ' j (p (Λ ω))) : CI μ (fun ω => p (Λ ω)) (fun j => R (φ j)) κ' := by
  intro S F g hg hF
  have h1 := h (S.map ⟨φ, hφ⟩) (fun i => if H : ∃ j, φ j = i then F H.choose else 0) (g ∘ p) (hg.comp hp) fun i => by
    split_ifs with H
    · exact hF _
    · exact measurable_const
  have e : ∀ j, (if H : ∃ j', φ j' = φ j then F H.choose else 0) = F j := fun j => by
    have H : ∃ j', φ j' = φ j := ⟨j, rfl⟩
    rw [dite_eq_left H, hφ H.choose_spec]
  unfold Test at h1 ⊢
  simp only [Finset.prod_map, Function.Embedding.coeFn_mk, e] at h1
  refine h1.trans (lintegral_congr_ae ?_)
  filter_upwards [(Finset.eventually_all S).2 fun j _ => hk j] with ω hω
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by rw [hω j hj])

/-- Everything may be changed on a null set. -/
theorem CI.congr {μ : Measure Ω} {Λ Λ' : Ω → L} {R R' : ι → Ω → Y} {κ : ι → L → Measure Y} (h : CI μ Λ R κ) (h1 : ∀ᵐ ω ∂μ, Λ' ω = Λ ω)
    (h2 : ∀ i, ∀ᵐ ω ∂μ, R' i ω = R i ω) : CI μ Λ' R' κ := by
  intro S F g hg hF
  have h3 := h S F g hg hF
  unfold Test at h3 ⊢
  rw [lintegral_congr_ae (g := fun ω => g (Λ ω) * ∏ i ∈ S, F i (R i ω)), h3]
  · exact lintegral_congr_ae (h1.mono fun ω hω => by simp only [hω])
  · filter_upwards [h1, (Finset.eventually_all S).2 fun i _ => h2 i] with ω e hω
    rw [e]
    exact congrArg _ (Finset.prod_congr rfl fun i hi => by rw [hω i hi])

/-- A weight which is a function of the data. -/
theorem CI.weight {μ : Measure Ω} {Λ : Ω → L} {R : ι → Ω → Y} {κ : ι → L → Measure Y} {w : L → ℝ≥0∞} (hw : Measurable w) (hΛ : Measurable Λ)
    (hR : ∀ i, Measurable (R i)) (hκ : ∀ i, Measurable (κ i)) (h : CI μ Λ R κ) : CI (μ.withDensity fun ω => w (Λ ω)) Λ R κ := by
  intro S F g hg hF
  have h1 := h S F (fun l => w l * g l) (hw.mul hg) hF
  unfold Test at h1 ⊢
  refine (wd (f := fun ω => g (Λ ω) * ∏ i ∈ S, F i (R i ω)) (hw.comp hΛ) ((hg.comp hΛ).mul (Finset.measurable_fun_prod _ fun i _ => (hF i).comp (hR i)))).trans
    (Eq.trans ?_ (wd (f := fun ω => g (Λ ω) * ∏ i ∈ S, ∫⁻ y, F i y ∂κ i (Λ ω)) (hw.comp hΛ)
      ((hg.comp hΛ).mul (Finset.measurable_fun_prod _ fun i _ => (meas_int (hκ i) (hF i)).comp hΛ))).symm)
  simpa only [← mul_assoc, Function.comp_apply] using h1

/-- Almost sure properties: a set which is null for the laws is almost surely not met. -/
theorem CI.null {μ : Measure Ω} {Λ : Ω → L} {R : ι → Ω → Y} {κ : ι → L → Measure Y} (h : CI μ Λ R κ) (hR : ∀ i, Measurable (R i)) {i : ι} {N : Set Y}
    (hN : MeasurableSet N) (h0 : ∀ᵐ ω ∂μ, κ i (Λ ω) N = 0) : ∀ᵐ ω ∂μ, R i ω ∉ N := by
  have h1 := h {i} (fun _ => N.indicator 1) 1 measurable_one fun _ => measurable_one.indicator hN
  unfold Test at h1
  simp only [Pi.one_apply, one_mul, Finset.prod_singleton, lintegral_indicator_one hN] at h1
  rw [show ∫⁻ ω, κ i (Λ ω) N ∂μ = 0 from (lintegral_congr_ae h0).trans lintegral_zero] at h1
  replace h1 := (lintegral_eq_zero_iff ((measurable_one.indicator hN).comp (hR i))).1 h1
  filter_upwards [h1] with ω hω hmem
  simp [indicator_of_mem hmem] at hω

end CriticalFK.P467
