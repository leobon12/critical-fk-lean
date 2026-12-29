import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Separation.CompletelyRegular

/-! P91, part E: spaces with a countable network of measurable sets (`Net`), and the extended continuous
mapping theorem on such spaces (`weak_ext`). Used for the weak-* topology of distributions, which is not metrizable. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace CriticalFK.P91

/-- A countable network of measurable sets. -/
def Net (X : Type*) [TopologicalSpace X] [MeasurableSpace X] : Prop :=
  ∃ A : ℕ → Set X, (∀ n, MeasurableSet (A n)) ∧ ∀ x, ∀ O, IsOpen O → x ∈ O → ∃ n, x ∈ A n ∧ A n ⊆ O

section Net
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]

theorem Net.of_countable {ι : Type*} [Countable ι] (A : ι → Set X) (mA : ∀ i, MeasurableSet (A i))
    (h : ∀ x, ∀ O, IsOpen O → x ∈ O → ∃ i, x ∈ A i ∧ A i ⊆ O) : Net X := by
  rcases isEmpty_or_nonempty ι with h0 | h0
  · refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun x _ _ _ => ?_⟩
    obtain ⟨i, -⟩ := h x univ isOpen_univ trivial
    exact h0.elim i
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine ⟨fun n => A (e n), fun n => mA _, fun x O hO hx => ?_⟩
    obtain ⟨i, hi⟩ := h x O hO hx
    obtain ⟨n, rfl⟩ := he i
    exact ⟨n, hi⟩

/-- It is enough that the filter of the countably many sets which contain `x` is finer than the neighbourhoods. -/
theorem Net.of_family {ι : Type*} [Countable ι] (G : ι → Set X) (mG : ∀ i, MeasurableSet (G i))
    (h : ∀ x, (⨅ i : {i // x ∈ G i}, 𝓟 (G i)) ≤ 𝓝 x) : Net X := by
  refine Net.of_countable (fun F : Finset ι => ⋂ i ∈ F, G i) (fun F => Finset.measurableSet_biInter F fun i _ => mG i)
    fun x O hO hx => ?_
  obtain ⟨t, ht, hO'⟩ := (hasBasis_iInf_principal_finite fun i : {i // x ∈ G i} => G i).mem_iff.1 (h x (hO.mem_nhds hx))
  refine ⟨ht.toFinset.map (Function.Embedding.subtype _), ?_, fun y hy => hO' ?_⟩
  · simp only [mem_iInter, Finset.mem_map]
    rintro i ⟨j, -, rfl⟩
    exact j.2
  · simp only [mem_iInter] at hy ⊢
    exact fun j hj => hy j (Finset.mem_map_of_mem _ (ht.mem_toFinset.2 hj))

theorem Net.prod (hX : Net X) (hY : Net Y) : Net (X × Y) := by
  obtain ⟨A, mA, hA⟩ := hX
  obtain ⟨B, mB, hB⟩ := hY
  refine Net.of_countable (fun p : ℕ × ℕ => A p.1 ×ˢ B p.2) (fun p => (mA _).prod (mB _)) fun x O hO hx => ?_
  obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := isOpen_prod_iff.1 hO x.1 x.2 hx
  obtain ⟨n, hn, hn'⟩ := hA _ U hU h1
  obtain ⟨m, hm, hm'⟩ := hB _ V hV h2
  exact ⟨(n, m), ⟨hn, hm⟩, (prod_mono hn' hm').trans h3⟩

theorem Net.of_secondCountable [SecondCountableTopology X] [OpensMeasurableSpace X] : Net X := by
  have hb := TopologicalSpace.isBasis_countableBasis X
  refine Net.of_countable (fun b : TopologicalSpace.countableBasis X => (b : Set X)) (fun b => (hb.isOpen b.2).measurableSet)
    fun x O hO hx => ?_
  obtain ⟨b, hbm, h1, h2⟩ := hb.exists_subset_of_mem_open hx hO
  exact ⟨⟨b, hbm⟩, h1, h2⟩

theorem Net.opens (hX : Net X) : OpensMeasurableSpace X := by
  obtain ⟨A, mA, hA⟩ := hX
  refine ⟨MeasurableSpace.generateFrom_le fun O (hO : IsOpen O) => ?_⟩
  have e : O = ⋃ n ∈ {n | A n ⊆ O}, A n := by
    ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun hx => (hA x O hO hx).imp fun n h => ⟨h.2, h.1⟩, fun ⟨n, h1, h2⟩ => h1 h2⟩
  rw [e]
  exact MeasurableSet.biUnion (to_countable _) fun n _ => mA n

end Net

/-! ## The extended continuous mapping theorem -/

section Weak
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] {l : Filter ι}
  {P : ι → Measure X} {R : Measure X} {S : Set X} {F : ι → X → ℝ} {F₀ : X → ℝ} {M : ℝ}

open BoundedContinuousFunction

omit [MeasurableSpace X] in
/-- The function below: continuous test functions under a jointly continuous family. -/
theorem exists_below [CompletelyRegularSpace X] {x : X} (h0 : ∀ i y, 0 ≤ F i y)
    (hF : Tendsto (fun p : X × ι => F p.2 p.1) (𝓝[S] x ×ˢ l) (𝓝 (F₀ x))) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < F₀ x) :
    ∃ φ : X →ᵇ ℝ, (∀ y, 0 ≤ φ y) ∧ (∀ᶠ i in l, ∀ y ∈ S, φ y ≤ F i y) ∧ c < φ x := by
  obtain ⟨c', h1, h2⟩ := exists_between hc
  have h3 := hF.eventually (lt_mem_nhds h2)
  rw [eventually_prod_iff] at h3
  obtain ⟨p, hp, q, hq, h4⟩ := h3
  obtain ⟨O, hO, hxO, hOp⟩ := mem_nhdsWithin.1 hp
  obtain ⟨g, cg, gx, gK⟩ := CompletelyRegularSpace.completely_regular_isOpen x O hO hxO
  have hc' : 0 ≤ c' := hc0.trans h1.le
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun y => c' * (1 - (g y : ℝ))) (by fun_prop) c' fun y => ?_, fun y => ?_, ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc' (sub_nonneg.2 (g y).2.2))]
    exact mul_le_of_le_one_right hc' (by linarith [(g y).2.1])
  · exact mul_nonneg hc' (sub_nonneg.2 (g y).2.2)
  · filter_upwards [hq] with i hi y hy
    show c' * (1 - (g y : ℝ)) ≤ F i y
    by_cases hyO : y ∈ O
    · exact (mul_le_of_le_one_right hc' (by linarith [(g y).2.1])).trans (h4 (hOp ⟨hyO, hy⟩) hi).le
    · rw [gK hyO]; simpa using h0 i y
  · show c < c' * (1 - (g x : ℝ))
    rw [gx]; simpa using h1

omit [TopologicalSpace X] in
theorem integrable_of_bdd [IsFiniteMeasure R] {f : X → ℝ} (mf : Measurable f) (hb : ∀ x, |f x| ≤ M) : Integrable f R :=
  Integrable.of_bound mf.aestronglyMeasurable M (Eventually.of_forall hb)

/-- The lower half. -/
theorem weak_lower [CompletelyRegularSpace X] (hN : Net X) [∀ i, IsFiniteMeasure (P i)] [IsFiniteMeasure R]
    (hS : ∀ᶠ i in l, ∀ᵐ x ∂P i, x ∈ S) (hS₀ : ∀ᵐ x ∂R, x ∈ S)
    (hw : ∀ f : X →ᵇ ℝ, Tendsto (fun i => ∫ x, f x ∂P i) l (𝓝 (∫ x, f x ∂R)))
    (mF : ∀ i, Measurable (F i)) (mF₀ : Measurable F₀) (h0 : ∀ i x, 0 ≤ F i x) (h0' : ∀ x, 0 ≤ F₀ x)
    (hb : ∀ i x, F i x ≤ M) (hb' : ∀ x, F₀ x ≤ M)
    (hF : ∀ x ∈ S, Tendsto (fun p : X × ι => F p.2 p.1) (𝓝[S] x ×ˢ l) (𝓝 (F₀ x))) {a : ℝ} (ha : a < ∫ x, F₀ x ∂R) :
    ∀ᶠ i in l, a < ∫ x, F i x ∂P i := by
  have : OpensMeasurableSpace X := hN.opens
  obtain ⟨A, -, hA⟩ := hN
  -- one test function for each set of the network and each rational level
  have key : ∀ k : ℕ × ℚ, ∃ φ : X →ᵇ ℝ, (∀ y, 0 ≤ φ y) ∧ (∀ᶠ i in l, ∀ y ∈ S, φ y ≤ F i y) ∧
      ((∃ ψ : X →ᵇ ℝ, (∀ y, 0 ≤ ψ y) ∧ (∀ᶠ i in l, ∀ y ∈ S, ψ y ≤ F i y) ∧ ∀ y ∈ A k.1, (k.2 : ℝ) < ψ y) →
        ∀ y ∈ A k.1, (k.2 : ℝ) < φ y) := by
    intro k
    by_cases h : ∃ ψ : X →ᵇ ℝ, (∀ y, 0 ≤ ψ y) ∧ (∀ᶠ i in l, ∀ y ∈ S, ψ y ≤ F i y) ∧ ∀ y ∈ A k.1, (k.2 : ℝ) < ψ y
    · obtain ⟨ψ, h1, h2, h3⟩ := h
      exact ⟨ψ, h1, h2, fun _ => h3⟩
    · exact ⟨0, fun _ => le_rfl, Eventually.of_forall fun i y _ => h0 i y, fun h' => absurd h' h⟩
  choose φ φ0 φF φA using key
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℚ)
  let Φ : ℕ → X →ᵇ ℝ := fun N => Nat.rec 0 (fun n g => g ⊔ φ (e n)) N
  have Φs : ∀ N, Φ (N + 1) = Φ N ⊔ φ (e N) := fun N => rfl
  have Φ0 : ∀ N y, 0 ≤ Φ N y := by
    intro N y
    induction N with
    | zero => exact le_rfl
    | succ n ih => rw [Φs]; exact ih.trans le_sup_left
  have ΦF : ∀ N, ∀ᶠ i in l, ∀ y ∈ S, Φ N y ≤ F i y := by
    intro N
    induction N with
    | zero => exact Eventually.of_forall fun i y _ => h0 i y
    | succ n ih =>
      filter_upwards [ih, φF (e n)] with i h1 h2 y hy
      rw [Φs]; exact sup_le (h1 y hy) (h2 y hy)
  have Φm : Monotone Φ := monotone_nat_of_le_succ fun N => by rw [Φs]; exact le_sup_left
  have hsup : ∀ x ∈ S, ENNReal.ofReal (F₀ x) ≤ ⨆ N, ENNReal.ofReal (Φ N x) := by
    intro x hx
    refine le_of_forall_lt fun b hb => ?_
    have hbt : b ≠ ⊤ := hb.ne_top
    have hb1 : b.toReal < F₀ x := (ENNReal.lt_ofReal_iff_toReal_lt hbt).1 hb
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn hb1
    have hc0 : (0 : ℝ) ≤ c := ENNReal.toReal_nonneg.trans hc1.le
    obtain ⟨ψ, h1, h2, h3⟩ := exists_below h0 (hF x hx) hc0 hc2
    obtain ⟨n, hn1, hn2⟩ := hA x {y | (c : ℝ) < ψ y} (isOpen_lt continuous_const ψ.continuous) h3
    obtain ⟨N, hNe⟩ := he (n, c)
    have h4 : (c : ℝ) < φ (n, c) x := φA (n, c) ⟨ψ, h1, h2, fun y hy => hn2 hy⟩ x hn1
    have h5 : (c : ℝ) < Φ (N + 1) x := by
      rw [Φs, hNe]; exact h4.trans_le le_sup_right
    refine lt_of_lt_of_le ?_ (le_iSup (fun N => ENNReal.ofReal (Φ N x)) (N + 1))
    exact (ENNReal.lt_ofReal_iff_toReal_lt hbt).2 (hc1.trans h5)
  have hint : ∫⁻ x, ENNReal.ofReal (F₀ x) ∂R ≤ ⨆ N, ∫⁻ x, ENNReal.ofReal (Φ N x) ∂R := by
    rw [← lintegral_iSup (fun N => (Φ N).continuous.measurable.ennreal_ofReal) fun i j hij x => ENNReal.ofReal_le_ofReal (Φm hij x)]
    exact lintegral_mono_ae (hS₀.mono hsup)
  have iF₀ : Integrable F₀ R := integrable_of_bdd (M := M) mF₀ fun x => by rw [abs_of_nonneg (h0' x)]; exact hb' x
  have hex : ∃ N, a < ∫ x, Φ N x ∂R := by
    by_cases ha0 : a < 0
    · exact ⟨0, ha0.trans_le (integral_nonneg fun x => Φ0 0 x)⟩
    have h1 : ENNReal.ofReal a < ∫⁻ x, ENNReal.ofReal (F₀ x) ∂R := by
      rw [← ofReal_integral_eq_lintegral_ofReal iF₀ (Eventually.of_forall h0')]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.1 ha0)).2 ha
    obtain ⟨N, hN⟩ := lt_iSup_iff.1 (h1.trans_le hint)
    refine ⟨N, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal ((Φ N).integrable R) (Eventually.of_forall (Φ0 N))] at hN
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.1 ha0)).1 hN
  obtain ⟨N, hN⟩ := hex
  filter_upwards [(hw (Φ N)).eventually (lt_mem_nhds hN), ΦF N, hS] with i h1 h2 h3
  refine h1.trans_le (integral_mono_ae ((Φ N).integrable _) ?_ (h3.mono h2))
  exact integrable_of_bdd (M := M) (mF i) fun x => by rw [abs_of_nonneg (h0 i x)]; exact hb i x

/-- **Extended continuous mapping theorem.** `F i → F₀` jointly continuously on a set `S` of full measure. -/
theorem weak_ext [CompletelyRegularSpace X] (hN : Net X) [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure R]
    (hS : ∀ᶠ i in l, ∀ᵐ x ∂P i, x ∈ S) (hS₀ : ∀ᵐ x ∂R, x ∈ S)
    (hw : ∀ f : X →ᵇ ℝ, Tendsto (fun i => ∫ x, f x ∂P i) l (𝓝 (∫ x, f x ∂R)))
    (mF : ∀ i, Measurable (F i)) (mF₀ : Measurable F₀) (hb : ∀ i x, |F i x| ≤ M) (hb' : ∀ x, |F₀ x| ≤ M)
    (hF : ∀ x ∈ S, Tendsto (fun p : X × ι => F p.2 p.1) (𝓝[S] x ×ˢ l) (𝓝 (F₀ x))) :
    Tendsto (fun i => ∫ x, F i x ∂P i) l (𝓝 (∫ x, F₀ x ∂R)) := by
  have iF : ∀ i, Integrable (F i) (P i) := fun i => integrable_of_bdd (mF i) (hb i)
  have iF₀ : Integrable F₀ R := integrable_of_bdd mF₀ hb'
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 := weak_lower (F := fun i x => F i x + M) (F₀ := fun x => F₀ x + M) (M := 2 * M) hN hS hS₀ hw
      (fun i => (mF i).add_const M) (mF₀.add_const M) (fun i x => by linarith [(abs_le.1 (hb i x)).1])
      (fun x => by linarith [(abs_le.1 (hb' x)).1]) (fun i x => by linarith [(abs_le.1 (hb i x)).2])
      (fun x => by linarith [(abs_le.1 (hb' x)).2]) (fun x hx => (hF x hx).add_const M) (a := a + M)
      (by rw [integral_add iF₀ (integrable_const _)]; simpa using ha)
    filter_upwards [h1] with i hi
    rw [integral_add (iF i) (integrable_const _)] at hi
    simpa using hi
  · have h1 := weak_lower (F := fun i x => M - F i x) (F₀ := fun x => M - F₀ x) (M := 2 * M) hN hS hS₀ hw
      (fun i => (mF i).const_sub M) (mF₀.const_sub M) (fun i x => by linarith [(abs_le.1 (hb i x)).2])
      (fun x => by linarith [(abs_le.1 (hb' x)).2]) (fun i x => by linarith [(abs_le.1 (hb i x)).1])
      (fun x => by linarith [(abs_le.1 (hb' x)).1]) (fun x hx => (hF x hx).const_sub M) (a := M - a)
      (by rw [integral_sub (integrable_const _) iF₀]; simpa using ha)
    filter_upwards [h1] with i hi
    rw [integral_sub (integrable_const _) (iF i)] at hi
    simpa using hi

end Weak

end CriticalFK.P91
