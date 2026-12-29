import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Prod

/-! P1854, a general lemma: **independent marks stay independent when they are handed out along a tree.** Every node A has a mark `z (inl A)`; it is handed to
the number `c z A`, turned by `g (θ z A)`. Number and turn read the marks of shorter nodes only, and different nodes have different numbers.
Numbers without a node get a spare mark. Then the marks by number are again independent with the same law (`relabel`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1854.Relabel

section general
variable {ι M : Type*} [MeasurableSpace M] (l : Measure M) [IsProbabilityMeasure l]

/-- A copy with new values off I has the same law. -/
theorem merge_law (I : Set ι) : ((Measure.infinitePi fun _ : ι => l).prod (Measure.infinitePi fun _ : ι => l)).map
    (fun p i => if i ∈ I then p.1 i else p.2 i) = Measure.infinitePi fun _ : ι => l := by
  have hm : Measurable fun (p : (ι → M) × (ι → M)) i => if i ∈ I then p.1 i else p.2 i := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ∈ I
    · simp only [h, ite_true]; fun_prop
    · simp only [h, ite_false]; fun_prop
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun (p : (ι → M) × (ι → M)) i => if i ∈ I then p.1 i else p.2 i) ⁻¹' (Set.pi (s : Set ι) t) =
      (Set.pi ((s.filter (· ∈ I) : Finset ι) : Set ι) t) ×ˢ (Set.pi ((s.filter (· ∉ I) : Finset ι) : Set ι) t) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · exact fun h => ⟨fun i hi => by simpa [hi.2] using h i hi.1, fun i hi => by simpa [hi.2] using h i hi.1⟩
    · intro h i hi
      by_cases hI : i ∈ I
      · simpa [hI] using h.1 i ⟨hi, hI⟩
      · simpa [hI] using h.2 i ⟨hi, hI⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i, Measure.infinitePi_pi _ fun i _ => ht i]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ I) fun i => l (t i)

/-- Different coordinates, each changed by an own map. -/
theorem pick_law {j : ℕ → ι} (hj : Function.Injective j) {F : ℕ → M → M} (hF : ∀ n, Measurable (F n)) :
    (Measure.infinitePi fun _ : ι => l).map (fun z n => F n (z (j n))) = Measure.infinitePi fun n => l.map (F n) := by
  have hm : ∀ n, Measurable fun z : ι → M => F n (z (j n)) := fun n => (hF n).comp (measurable_pi_apply _)
  have h1 : iIndepFun (fun (i : ι) (z : ι → M) => z i) (Measure.infinitePi fun _ : ι => l) :=
    iIndepFun_infinitePi (P := fun _ : ι => l) (X := fun _ x => x) fun _ => measurable_id
  have h2 := (h1.precomp hj).comp F hF
  have h3 := h2.map_fun_eq_infinitePi_map (fun n => hm n)
  refine h3.trans (congrArg _ (funext fun n => ?_))
  have := (measurePreserving_eval_infinitePi (fun _ : ι => l) (j n)).map_eq
  conv_rhs => rw [← this]
  rw [Measure.map_map (hF n) (measurable_pi_apply _)]
  rfl

end general

section main
variable {𝔸 M : Type} [Countable 𝔸] [MeasurableSpace M] {l : Measure M} [IsProbabilityMeasure l]

/-- The marks by number, for the nodes in S. -/
def out (g : ℝ → M → M) (c : (𝔸 ⊕ ℕ → M) → 𝔸 → Option ℕ) (θ : (𝔸 ⊕ ℕ → M) → 𝔸 → ℝ) (S : Set 𝔸) (z : 𝔸 ⊕ ℕ → M) (n : ℕ) : M :=
  if h : ∃ A ∈ S, c z A = some n then g (θ z h.choose) (z (.inl h.choose)) else z (.inr n)

variable {g : ℝ → M → M} {c : (𝔸 ⊕ ℕ → M) → 𝔸 → Option ℕ} {θ : (𝔸 ⊕ ℕ → M) → 𝔸 → ℝ}

/-- Different nodes have different numbers. -/
def Single (c : 𝔸 → Option ℕ) : Prop := ∀ A B n, c A = some n → c B = some n → A = B

theorem out_hit {S : Set 𝔸} {z : 𝔸 ⊕ ℕ → M} (h1 : Single (c z)) {A : 𝔸} (hA : A ∈ S) {n : ℕ} (hn : c z A = some n) :
    out g c θ S z n = g (θ z A) (z (.inl A)) := by
  have h : ∃ A ∈ S, c z A = some n := ⟨A, hA, hn⟩
  unfold out
  rw [dite_eq_left h, h1 _ _ n h.choose_spec.2 hn]

theorem out_miss {S : Set 𝔸} {z : 𝔸 ⊕ ℕ → M} {n : ℕ} (hn : ∀ A ∈ S, c z A ≠ some n) : out g c θ S z n = z (.inr n) := by
  unfold out
  rw [dite_eq_right]
  rintro ⟨A, hA, h⟩
  exact hn A hA h

/-- The marks by number are random variables, with any measurable parameter. -/
theorem out_meas {W : Type*} [MeasurableSpace W] {ρ : Measure W} (hg : Measurable (Function.uncurry g)) {z : W → 𝔸 ⊕ ℕ → M} (hz : AEMeasurable z ρ)
    {C : W → (𝔸 ⊕ ℕ → M) → 𝔸 → Option ℕ} {Θ : W → (𝔸 ⊕ ℕ → M) → 𝔸 → ℝ}
    (hc : ∀ A n, NullMeasurableSet {w | C w (z w) A = some n} ρ) (hθ : ∀ A, AEMeasurable (fun w => Θ w (z w) A) ρ)
    (h1 : ∀ᵐ w ∂ρ, Single (C w (z w))) (S : Set 𝔸) : AEMeasurable (fun w => out g (C w) (Θ w) S (z w)) ρ := by
  refine aemeasurable_pi_iff.2 fun n => ?_
  let E : Option S → Set W := fun a => match a with
    | some A => {w | C w (z w) A.1 = some n}
    | none => {w | ∀ A ∈ S, C w (z w) A ≠ some n}
  have hE : ⋃ a, E a = univ := eq_univ_of_forall fun w => by
    by_cases h : ∃ A ∈ S, C w (z w) A = some n
    · obtain ⟨A, hA, h⟩ := h; exact mem_iUnion.2 ⟨some ⟨A, hA⟩, h⟩
    · exact mem_iUnion.2 ⟨none, fun A hA h' => h ⟨A, hA, h'⟩⟩
  have nA : ∀ A, NullMeasurableSet {w | C w (z w) A = some n} ρ := fun A => hc A n
  rw [← Measure.restrict_univ (μ := ρ), ← hE, aemeasurable_iUnion_iff]
  rintro (_ | ⟨A, hA⟩)
  · have nE : NullMeasurableSet (E none) ρ := by
      have : E none = ⋂ A : S, {w | C w (z w) A.1 = some n}ᶜ := by
        ext w; simp only [E, mem_iInter, mem_compl_iff, mem_ofPred_eq, Subtype.forall]
      rw [this]; exact NullMeasurableSet.iInter fun A => (nA _).compl
    refine AEMeasurable.congr (f := fun w => z w (.inr n)) ((aemeasurable_pi_iff.1 hz _).mono_measure Measure.restrict_le_self) ?_
    exact (ae_restrict_iff'₀ nE).2 (ae_of_all _ fun w hw => (out_miss hw).symm)
  · refine AEMeasurable.congr (f := fun w => g (Θ w (z w) A) (z w (.inl A)))
      ((hg.comp_aemeasurable ((hθ A).prodMk (aemeasurable_pi_iff.1 hz (.inl A)))).mono_measure Measure.restrict_le_self) ?_
    exact (ae_restrict_iff'₀ (nA A)).2 (h1.mono fun w hw h => (out_hit hw hA h).symm)

variable (l) in
/-- The marks of nodes and the spare marks. -/
def marks : Measure (𝔸 ⊕ ℕ → M) := Measure.infinitePi fun _ => l
instance : IsProbabilityMeasure (marks l : Measure (𝔸 ⊕ ℕ → M)) := by unfold marks; infer_instance

/-- The hypotheses for one value of the parameter. -/
structure Handed (l : Measure M) (g : ℝ → M → M) (len : 𝔸 → ℕ) (c : (𝔸 ⊕ ℕ → M) → 𝔸 → Option ℕ) (θ : (𝔸 ⊕ ℕ → M) → 𝔸 → ℝ) : Prop where
  number : ∀ A n, NullMeasurableSet {z | c z A = some n} (marks l)
  turn : ∀ A, AEMeasurable (fun z => θ z A) (marks l)
  single : ∀ᵐ z ∂(marks l : Measure (𝔸 ⊕ ℕ → M)), Single (c z)
  past : ∀ (z z' : 𝔸 ⊕ ℕ → M) A, (∀ B, len B < len A → z (.inl B) = z' (.inl B)) → c z A = c z' A ∧ θ z A = θ z' A

variable {len : 𝔸 → ℕ}

theorem outs_meas (hg : Measurable (Function.uncurry g)) (h : Handed l g len c θ) (S : Set 𝔸) : AEMeasurable (out g c θ S) (marks l) :=
  out_meas (C := fun _ => c) (Θ := fun _ => θ) hg aemeasurable_id h.number h.turn h.single S

/-- One more generation does not change the law. -/
theorem step (hg : Measurable (Function.uncurry g)) (hp : ∀ r, l.map (g r) = l) (h : Handed l g len c θ) (d : ℕ) :
    (marks l).map (out g c θ {A | len A < d + 1}) = (marks l).map (out g c θ {A | len A < d}) := by
  let I : Set (𝔸 ⊕ ℕ) := {i | ∃ A, i = .inl A ∧ len A < d}
  let mg : (𝔸 ⊕ ℕ → M) × (𝔸 ⊕ ℕ → M) → 𝔸 ⊕ ℕ → M := fun p i => if i ∈ I then p.1 i else p.2 i
  have hmg : Measurable mg := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ∈ I
    · simp only [mg, h, ite_true]; fun_prop
    · simp only [mg, h, ite_false]; fun_prop
  have pmg : MeasurePreserving mg ((marks l).prod (marks l)) (marks l) := ⟨hmg, merge_law l I⟩
  have low : ∀ p A, len A < d → mg p (.inl A) = p.1 (.inl A) := fun p A hA => ite_eq_left ⟨A, rfl, hA⟩
  have high : ∀ p A, ¬len A < d → mg p (.inl A) = p.2 (.inl A) := fun p A hA => ite_eq_right (by rintro ⟨B, hB, h'⟩; cases hB; exact hA h')
  have spare : ∀ p n, mg p (.inr n) = p.2 (.inr n) := fun p n => ite_eq_right (by rintro ⟨B, hB, -⟩; cases hB)
  have pst : ∀ p A, len A ≤ d → c (mg p) A = c p.1 A ∧ θ (mg p) A = θ p.1 A := fun p A hA =>
    h.past _ _ A fun B hB => low p B (hB.trans_le hA)
  ext E hE
  have key : ∀ e, (marks l).map (out g c θ {A | len A < e}) E = ∫⁻ z, ∫⁻ y, E.indicator 1 (out g c θ {A | len A < e} (mg (z,y))) ∂marks l ∂marks l := by
    intro e
    have m1 := outs_meas hg h {A | len A < e}
    rw [← lintegral_indicator_one hE, lintegral_map' (measurable_one.indicator hE).aemeasurable m1]
    have m2 : AEMeasurable (fun z => E.indicator (1 : (ℕ → M) → ℝ≥0∞) (out g c θ {A | len A < e} z)) (marks l) :=
      (measurable_one.indicator hE).comp_aemeasurable m1
    conv_lhs => rw [← pmg.map_eq]
    rw [lintegral_map' (by rw [pmg.map_eq]; exact m2) hmg.aemeasurable]
    exact lintegral_prod _ (m2.comp_quasiMeasurePreserving pmg.quasiMeasurePreserving)
  rw [key, key]
  refine lintegral_congr_ae (h.single.mono fun z hz => ?_)
  -- the law for a fixed past
  let hitLow : ℕ → Prop := fun n => ∃ A, len A < d ∧ c z A = some n
  let hitNew : ℕ → Prop := fun n => ∃ A, len A = d ∧ c z A = some n
  let v : ℕ → M := fun n => if h : hitLow n then g (θ z h.choose) (z (.inl h.choose)) else z (.inr n)
  let j : ℕ → 𝔸 ⊕ ℕ := fun n => if hitLow n then .inr n else if h : hitNew n then .inl h.choose else .inr n
  let F : ℕ → M → M := fun n x => if hitLow n then v n else if h : hitNew n then g (θ z h.choose) x else x
  let G : ℕ → M → M := fun n x => if hitLow n then v n else x
  have hj : Function.Injective j := by
    intro n n' e
    simp only [j] at e
    by_cases a : hitLow n <;> by_cases a' : hitLow n' <;> by_cases b : hitNew n <;> by_cases b' : hitNew n' <;>
      simp only [a, a', b, b', ite_true, ite_false, dite_true, dite_false] at e <;>
      first
      | exact Sum.inr.inj e
      | cases e; done
      | exact (by
          have h1 := b.choose_spec.2
          rw [Sum.inl.inj e, b'.choose_spec.2] at h1
          exact (Option.some.inj h1).symm)
  have mF : ∀ n, Measurable (F n) := fun n => by
    by_cases a : hitLow n
    · simp only [F, a, ite_true]; fun_prop
    · by_cases b : hitNew n
      · simp only [F, a, ite_false, b, dite_eq_left]; exact hg.comp (measurable_const.prodMk measurable_id)
      · simp only [F, a, ite_false, b, dite_eq_right, not_false_eq_true]; exact measurable_id
  have mG : ∀ n, Measurable (G n) := fun n => by
    by_cases a : hitLow n
    · simp only [G, a, ite_true]; fun_prop
    · simp only [G, a, ite_false]; exact measurable_id
  have eF : ∀ y, out g c θ {A | len A < d + 1} (mg (z,y)) = fun n => F n (y (j n)) := by
    intro y; funext n
    have val : ∀ A, len A < d + 1 → c z A = some n → out g c θ {A | len A < d + 1} (mg (z,y)) n = g (θ z A) (mg (z,y) (.inl A)) := by
      intro A hA hn
      have hx : ∃ B ∈ {A | len A < d + 1}, c (mg (z,y)) B = some n := ⟨A, hA, by rw [(pst (z,y) A (Nat.lt_succ_iff.1 hA)).1]; exact hn⟩
      unfold out
      rw [dite_eq_left hx]
      have e1 : hx.choose = A := hz _ _ n (by rw [← (pst (z,y) _ (Nat.lt_succ_iff.1 hx.choose_spec.1)).1]; exact hx.choose_spec.2) hn
      rw [e1, (pst (z,y) A (Nat.lt_succ_iff.1 hA)).2]
    by_cases a : hitLow n
    · have := val _ (a.choose_spec.1.trans (Nat.lt_succ_self d)) a.choose_spec.2
      rw [this, low _ _ a.choose_spec.1]
      simp only [F, v, a, ite_true, dite_eq_left]
    · by_cases b : hitNew n
      · have hl := b.choose_spec.1
        have := val _ (by omega) b.choose_spec.2
        rw [this, high _ _ (by omega)]
        simp only [F, j, a, ite_false, b, dite_eq_left]
      · rw [out_miss, spare]
        · simp only [F, j, a, ite_false, b, dite_eq_right, not_false_eq_true]
        · intro A hA hn
          rw [(pst (z,y) A (Nat.lt_succ_iff.1 hA)).1] at hn
          rcases Nat.lt_succ_iff_lt_or_eq.1 hA with h' | h'
          · exact a ⟨A, h', hn⟩
          · exact b ⟨A, h', hn⟩
  have eG : ∀ y, out g c θ {A | len A < d} (mg (z,y)) = fun n => G n (y (.inr n)) := by
    intro y; funext n
    by_cases a : hitLow n
    · have hx : ∃ B ∈ {A | len A < d}, c (mg (z,y)) B = some n :=
        ⟨_, a.choose_spec.1, by rw [(pst (z,y) _ a.choose_spec.1.le).1]; exact a.choose_spec.2⟩
      unfold out
      rw [dite_eq_left hx]
      have e1 : hx.choose = a.choose := hz _ _ n (by rw [← (pst (z,y) _ (le_of_lt hx.choose_spec.1)).1]; exact hx.choose_spec.2) a.choose_spec.2
      rw [e1, (pst (z,y) _ a.choose_spec.1.le).2, low _ _ a.choose_spec.1]
      simp only [G, v, a, ite_true, dite_eq_left]
    · rw [out_miss, spare]
      · simp only [G, a, ite_false]
      · intro A hA hn
        rw [(pst (z,y) A (le_of_lt hA)).1] at hn
        exact a ⟨A, hA, hn⟩
  have law : (marks l).map (fun (y : 𝔸 ⊕ ℕ → M) n => F n (y (j n))) = (marks l).map fun (y : 𝔸 ⊕ ℕ → M) n => G n (y (.inr n)) := by
    unfold marks
    rw [pick_law l hj mF, pick_law l Sum.inr_injective mG]
    refine congrArg _ (funext fun n => ?_)
    by_cases a : hitLow n
    · simp only [F, G, a, ite_true]
    · by_cases b : hitNew n
      · simp only [F, G, a, ite_false, b, dite_eq_left]
        rw [hp, Measure.map_id']
      · simp only [F, G, a, ite_false, b, dite_eq_right, not_false_eq_true]
  simp only [eF, eG]
  have mE : Measurable (E.indicator (1 : (ℕ → M) → ℝ≥0∞)) := (measurable_const (a := (1 : ℝ≥0∞))).indicator hE
  have m1 : Measurable fun (y : 𝔸 ⊕ ℕ → M) n => F n (y (j n)) := measurable_pi_iff.2 fun n => (mF n).comp (measurable_pi_apply _)
  have m2 : Measurable fun (y : 𝔸 ⊕ ℕ → M) n => G n (y (.inr n)) := measurable_pi_iff.2 fun n => (mG n).comp (measurable_pi_apply _)
  exact (lintegral_map mE m1).symm.trans ((congrArg (fun ν => ∫⁻ x, E.indicator 1 x ∂ν) law).trans (lintegral_map mE m2))

theorem finite_law (hg : Measurable (Function.uncurry g)) (hp : ∀ r, l.map (g r) = l) (h : Handed l g len c θ) (d : ℕ) :
    (marks l).map (out g c θ {A | len A < d}) = Measure.infinitePi fun _ : ℕ => l := by
  induction d with
  | zero =>
    have e : out g c θ {A | len A < 0} = fun z n => z (.inr n) := funext fun z => funext fun n => out_miss fun A hA => absurd hA (Nat.not_lt_zero _)
    rw [e]
    have := pick_law l (ι := 𝔸 ⊕ ℕ) (j := .inr) Sum.inr_injective (F := fun _ x => x) fun _ => measurable_id
    exact this.trans (congrArg _ (funext fun n => Measure.map_id'))
  | succ d ih => rw [step hg hp h, ih]

/-- **The law of the marks by number.** -/
theorem relabel_one (hg : Measurable (Function.uncurry g)) (hp : ∀ r, l.map (g r) = l) (h : Handed l g len c θ) :
    (marks l).map (out g c θ univ) = Measure.infinitePi fun _ : ℕ => l := by
  have m0 := outs_meas hg h univ
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hE : MeasurableSet (Set.pi (s : Set ℕ) t) := MeasurableSet.pi s.countable_toSet fun i _ => ht i
  set E := Set.pi (s : Set ℕ) t
  have mE : Measurable (E.indicator (1 : (ℕ → M) → ℝ≥0∞)) := (measurable_const (a := (1 : ℝ≥0∞))).indicator hE
  have val : ∀ {S : Set 𝔸}, (marks l).map (out g c θ S) E = ∫⁻ z, E.indicator 1 (out g c θ S z) ∂marks l := fun {S} => by
    rw [← lintegral_indicator_one hE, lintegral_map' mE.aemeasurable (outs_meas hg h S)]
  rw [← Measure.infinitePi_pi (μ := fun _ : ℕ => l) (s := s) (t := t) fun i _ => ht i, val]
  have lim : Tendsto (fun d => ∫⁻ z, E.indicator (1 : (ℕ → M) → ℝ≥0∞) (out g c θ {A | len A < d} z) ∂marks l) atTop
      (𝓝 (∫⁻ z, E.indicator 1 (out g c θ univ z) ∂marks l)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1) (fun d => mE.comp_aemeasurable (outs_meas hg h _))
      (fun d => ae_of_all _ fun z => indicator_le_self _ _ _) (by simp) (h.single.mono fun z hz => ?_)
    refine tendsto_const_nhds.congr' ?_
    have ev : ∀ᶠ d in atTop, ∀ n ∈ s, out g c θ {A | len A < d} z n = out g c θ univ z n := by
      refine (Filter.eventually_all_finset s).2 fun n _ => ?_
      by_cases a : ∃ A, c z A = some n
      · obtain ⟨A, hA⟩ := a
        filter_upwards [eventually_gt_atTop (len A)] with d hd
        rw [out_hit hz (S := {A | len A < d}) hd hA, out_hit hz (mem_univ A) hA]
      · refine Eventually.of_forall fun d => ?_
        rw [out_miss fun A _ h' => a ⟨A, h'⟩, out_miss fun A _ h' => a ⟨A, h'⟩]
    filter_upwards [ev] with d hd
    have : out g c θ {A | len A < d} z ∈ E ↔ out g c θ univ z ∈ E := by
      simp only [E, Set.mem_pi, Finset.mem_coe]
      exact forall₂_congr fun n hn => by rw [hd n hn]
    by_cases b : out g c θ univ z ∈ E
    · rw [indicator_of_mem b, indicator_of_mem (this.2 b)]; rfl
    · rw [indicator_of_notMem b, indicator_of_notMem fun h' => b (this.1 h')]
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr fun d => ?_)
  rw [← val, finite_law hg hp h d]

/-- **With a parameter x**: the marks by number are independent of x. -/
theorem relabel {X : Type} [MeasurableSpace X] {κ : Measure X} [IsProbabilityMeasure κ] (hg : Measurable (Function.uncurry g)) (hp : ∀ r, l.map (g r) = l)
    {C : X → (𝔸 ⊕ ℕ → M) → 𝔸 → Option ℕ} {Θ : X → (𝔸 ⊕ ℕ → M) → 𝔸 → ℝ}
    (hc : ∀ A n, NullMeasurableSet {w : X × (𝔸 ⊕ ℕ → M) | C w.1 w.2 A = some n} (κ.prod (marks l)))
    (hθ : ∀ A, AEMeasurable (fun w : X × (𝔸 ⊕ ℕ → M) => Θ w.1 w.2 A) (κ.prod (marks l)))
    (h1 : ∀ᵐ w ∂κ.prod (marks l : Measure (𝔸 ⊕ ℕ → M)), Single (C w.1 w.2))
    (past : ∀ x (z z' : 𝔸 ⊕ ℕ → M) A, (∀ B, len B < len A → z (.inl B) = z' (.inl B)) → C x z A = C x z' A ∧ Θ x z A = Θ x z' A) :
    AEMeasurable (fun w : X × (𝔸 ⊕ ℕ → M) => out g (C w.1) (Θ w.1) univ w.2) (κ.prod (marks l)) ∧
    (κ.prod (marks l)).map (fun w : X × (𝔸 ⊕ ℕ → M) => (w.1,out g (C w.1) (Θ w.1) univ w.2)) = κ.prod (Measure.infinitePi fun _ : ℕ => l) := by
  have m0 : AEMeasurable (fun w : X × (𝔸 ⊕ ℕ → M) => out g (C w.1) (Θ w.1) univ w.2) (κ.prod (marks l)) :=
    out_meas (C := fun w : X × (𝔸 ⊕ ℕ → M) => C w.1) (Θ := fun w => Θ w.1) hg measurable_snd.aemeasurable hc hθ h1 univ
  refine ⟨m0, ?_⟩
  have sec : ∀ {N : Type} [MeasurableSpace N] {f : X × (𝔸 ⊕ ℕ → M) → N}, AEMeasurable f (κ.prod (marks l)) →
      ∀ᵐ x ∂κ, AEMeasurable (fun z => f (x,z)) (marks l) := fun {N} _ {f} hf =>
    (Measure.ae_ae_of_ae_prod hf.ae_eq_mk).mono fun x hx => ⟨fun z => hf.mk f (x,z), hf.measurable_mk.comp measurable_prodMk_left, hx⟩
  have secS : ∀ {S : Set (X × (𝔸 ⊕ ℕ → M))}, NullMeasurableSet S (κ.prod (marks l)) → ∀ᵐ x ∂κ, NullMeasurableSet (Prod.mk x ⁻¹' S) (marks l) := by
    intro S hS
    obtain ⟨S', h', e⟩ := hS
    refine (Measure.ae_ae_of_ae_prod e).mono fun x hx => ⟨Prod.mk x ⁻¹' S', measurable_prodMk_left h', ?_⟩
    exact hx.mono fun z hz => hz
  have good : ∀ᵐ x ∂κ, Handed l g len (C x) (Θ x) := by
    filter_upwards [ae_all_iff.2 fun A => ae_all_iff.2 fun n => secS (hc A n), ae_all_iff.2 fun A => sec (hθ A), Measure.ae_ae_of_ae_prod h1] with x a b d
    exact ⟨a, b, d, past x⟩
  ext E hE
  have mE : Measurable (E.indicator (1 : X × (ℕ → M) → ℝ≥0∞)) := (measurable_const (a := (1 : ℝ≥0∞))).indicator hE
  have m1 : AEMeasurable (fun w : X × (𝔸 ⊕ ℕ → M) => (w.1,out g (C w.1) (Θ w.1) univ w.2)) (κ.prod (marks l)) := measurable_fst.aemeasurable.prodMk m0
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE, lintegral_map' mE.aemeasurable m1, lintegral_prod _ mE.aemeasurable]
  refine (lintegral_prod _ (mE.comp_aemeasurable m1)).trans ?_
  refine lintegral_congr_ae (good.mono fun x hx => ?_)
  have := relabel_one hg hp hx
  show ∫⁻ z, E.indicator 1 (x,out g (C x) (Θ x) univ z) ∂marks l = ∫⁻ y, E.indicator 1 (x,y) ∂Measure.infinitePi fun _ : ℕ => l
  rw [← this]
  exact (lintegral_map' (f := fun y : ℕ → M => E.indicator 1 (x,y)) (mE.comp measurable_prodMk_left).aemeasurable (outs_meas hg hx univ)).symm

end main
end CriticalFK.P1854.Relabel
#print axioms CriticalFK.P1854.Relabel.relabel
