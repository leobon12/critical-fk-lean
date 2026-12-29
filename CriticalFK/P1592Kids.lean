import CriticalFK.P1592Node
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! P1592: the children of an inherited entry for a fixed word, and their joint limit with the root. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1592
open I01 P564 P1193

instance word_countable : Countable P1193.Word := by
  have := P163.countable_step
  have := P163.countable_lengths
  infer_instance

instance word_discrete : DiscreteMeasurableSpace P1193.Word := by
  have := P163.countable_step
  have := P163.countable_lengths
  infer_instance

theorem pick_inj {q : P1193.Word} {i j : ℕ} (hi : i < q.2.length) (hj : j < q.2.length) (h : P909.pick q i = P909.pick q j) : i = j := by
  unfold P909.pick at h
  set A := (List.range q.2.length).mergeSort fun a b => decide (P909.sizeAt q a ≥ P909.sizeAt q b) with hA
  have hl : A.length = q.2.length := by simp [hA]
  have hn : A.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 List.nodup_range
  rw [List.getElem?_eq_getElem (hl ▸ hi), List.getElem?_eq_getElem (hl ▸ hj)] at h
  exact hn.getElem_inj_iff.1 h

/-- Finitely many different coordinates of a product, with readings. -/
theorem reindex {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : ℕ → Measure X} (hμ : ∀ i, IsProbabilityMeasure (μ i))
    {k : ℕ} {σ : Fin k → ℕ} (hσ : Function.Injective σ) {φ : Fin k → X → Y} (hφ : ∀ i, Measurable (φ i)) :
    (Measure.infinitePi μ).map (fun y i => φ i (y (σ i))) = Measure.pi fun i => (μ (σ i)).map (φ i) := by
  have h1 : iIndepFun (fun (i : ℕ) (y : ℕ → X) => y i) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun _ x => x) fun _ => measurable_id
  have h2 := (h1.precomp hσ).comp φ hφ
  have m : ∀ i, Measurable fun y : ℕ → X => φ i (y (σ i)) := fun i => (hφ i).comp (measurable_pi_apply _)
  have h3 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (m i).aemeasurable).1 h2
  refine h3.trans ?_
  congr 1
  funext i
  change (Measure.infinitePi μ).map (φ i ∘ fun y => y (σ i)) = _
  rw [← Measure.map_map (hφ i) (measurable_pi_apply _)]
  congr 1
  exact Measure.infinitePi_map_eval μ (σ i)

theorem pair_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ] :
    (μ.bind fun q => (κ q).map (Prod.mk q)) = μ ⊗ₘ κ := by
  rw [Measure.compProd_eq_comp_prod]
  congr 1
  funext q
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]

/-- Area of the first `k` children, root, and trees of the first `k₀` children. -/
def pack (k k₀ : ℕ) (z : RootData × (ℕ → Pair)) : ℝ≥0∞ × (RootData × (ℕ → S12.PrimaryInput)) :=
  (∑ i ∈ Finset.range k, (z.2 i).1, (z.1, fun i => if i < k₀ then (z.2 i).2 else S12.emptyPrimary))

theorem trunc_continuous (k₀ : ℕ) : Continuous fun (t : ℕ → Pair) (i : ℕ) => if i < k₀ then (t i).2 else S12.emptyPrimary :=
  continuous_pi fun i => by
    split_ifs
    · exact continuous_snd.comp (continuous_apply i)
    · exact continuous_const

theorem pack_continuous (k k₀ : ℕ) : Continuous (pack k k₀) := by
  have h1 : Continuous fun z : RootData × (ℕ → Pair) => ∑ i ∈ Finset.range k, (z.2 i).1 :=
    continuous_finsetSum _ fun i _ => continuous_fst.comp ((continuous_apply i).comp continuous_snd)
  exact h1.prodMk (continuous_fst.prodMk ((trunc_continuous k₀).comp continuous_snd))

def extend (k : ℕ) (t : Fin k → Pair) (i : ℕ) : Pair := if h : i < k then t ⟨i, h⟩ else (0, S12.emptyPrimary)

theorem extend_continuous (k : ℕ) : Continuous (extend k) := continuous_pi fun i => by
  unfold extend
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem pack_extend {k k₀ : ℕ} (hk : k₀ ≤ k) (ρ : RootData) (t : ℕ → Pair) : pack k k₀ (ρ, t) = pack k k₀ (ρ, extend k fun i => t i) := by
  have h : ∀ i < k, extend k (fun i => t i) i = t i := fun i hi => dite_eq_left hi
  refine Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_))
  · change ∑ i ∈ Finset.range k, (t i).1 = ∑ i ∈ Finset.range k, (extend k (fun i => t i) i).1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i (Finset.mem_range.1 hi)]
  · simp only [pack]
    split_ifs with hi
    · rw [h i (hi.trans_le hk)]
    · rfl

/-- Area and cut tree of the detached disk of rank `i`. -/
def childPair (d : ℕ) (P : ℝ) (n : ℕ) (m : EntryMode) (q : P1193.Word) (y : ℕ → S08.Filling × Seeds) (i : ℕ) : Pair :=
  if i < q.2.length then readE d P (childMode n m q (P909.pick q i)) (y (P909.pick q i)) else (0, S12.emptyPrimary)

theorem childPair_measurable (d : ℕ) (P : ℝ) (n : ℕ) (m : EntryMode) (q : P1193.Word) (i : ℕ) :
    Measurable fun y => childPair d P n m q y i := by
  unfold childPair
  split_ifs
  · exact (readE_measurable d P _).comp (measurable_pi_apply _)
  · exact measurable_const

theorem childPair_joint (d : ℕ) (P : ℝ) (n : ℕ) (m : EntryMode) :
    Measurable fun z : P1193.Word × (ℕ → S08.Filling × Seeds) => (rootData P n m z.1, childPair d P n m z.1 z.2) := by
  refine measurable_from_prod_countable_right fun q => ?_
  have h : Measurable fun y => childPair d P n m q y := measurable_pi_iff.2 fun i => childPair_measurable d P n m q i
  exact (measurable_const (a := rootData P n m q)).prodMk h

/-- The private disks of a word. -/
def kidsLaw : Kernel P1193.Word (ℕ → S08.Filling × Seeds) :=
  ⟨fun q => Measure.infinitePi fun i => freshDisk (some (P909.sizeAt q i)), .of_discrete⟩

instance fresh_prob (o : Option ℕ) : IsProbabilityMeasure (freshDisk o) := freshDisk_probability o

instance kidsLaw_markov : IsMarkovKernel kidsLaw := ⟨fun q => by
  change IsProbabilityMeasure (Measure.infinitePi fun i => freshDisk (some (P909.sizeAt q i)))
  infer_instance⟩

/-- **Root and children for a fixed sequence of words.** -/
theorem kids_tendsto {d k k₀ : ℕ} (hk : k₀ ≤ k) {P : ℕ → ℝ} {n : ℕ → ℕ} {m : ℕ → EntryMode} {q : ℕ → P1193.Word} {ρ : RootData}
    {ν : ℕ → Measure Pair} (hν : ∀ i, IsProbabilityMeasure (ν i)) (hl : ∀ i < k, ∀ᶠ j in atTop, i < (q j).2.length)
    (hρ : Tendsto (fun j => rootData (P j) (n j) (m j) (q j)) atTop (𝓝 ρ))
    (hc : ∀ i < k, ∀ g : Pair →ᵇ ℝ, Tendsto (fun j => ∫ t, g t ∂cutLaw d (P j) (P909.sizeAt (q j) (P909.pick (q j) i))
      (childMode (n j) (m j) (q j) (P909.pick (q j) i))) atTop (𝓝 (∫ t, g t ∂ν i)))
    (f : (ℝ≥0∞ × (RootData × (ℕ → S12.PrimaryInput))) →ᵇ ℝ) :
    Tendsto (fun j => ∫ y, f (pack k k₀ (rootData (P j) (n j) (m j) (q j), childPair d (P j) (n j) (m j) (q j) y)) ∂kidsLaw (q j)) atTop
      (𝓝 (∫ t, f (pack k k₀ (ρ, t)) ∂Measure.infinitePi ν)) := by
  obtain ⟨_, _, _⟩ := good_pair
  obtain ⟨_, _, _⟩ := good_root
  obtain ⟨_, _, _⟩ := good_input
  have cF : Continuous fun z : RootData × (Fin k → Pair) => pack k k₀ (z.1, extend k z.2) :=
    (pack_continuous k k₀).comp (continuous_fst.prodMk ((extend_continuous k).comp continuous_snd))
  let F : (RootData × (Fin k → Pair)) →ᵇ ℝ := f.compContinuous ⟨_, cF⟩
  have h1 := joint good_root good_pair hρ (μ := fun j (i : Fin k) => cutLaw d (P j) (P909.sizeAt (q j) (P909.pick (q j) i))
    (childMode (n j) (m j) (q j) (P909.pick (q j) i))) (ν := fun i : Fin k => ν i) (fun j i => inferInstance) (fun i => hν i)
    (fun i g => hc i i.2 g) F
  have mF : ∀ ρ, Measurable fun t : Fin k → Pair => F (ρ, t) := fun ρ => F.continuous.measurable.comp measurable_prodMk_left
  have e1 : ∫ t, f (pack k k₀ (ρ, t)) ∂Measure.infinitePi ν = ∫ t, F (ρ, t) ∂Measure.pi fun i : Fin k => ν i := by
    have a := reindex hν (σ := fun i : Fin k => (i : ℕ)) Fin.val_injective (φ := fun _ x => x) fun _ => measurable_id
    simp only [Measure.map_id'] at a
    rw [← a, im (measurable_pi_iff.2 fun i => measurable_pi_apply _) (mF ρ)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change f (pack k k₀ (ρ, t)) = f (pack k k₀ (ρ, extend k _))
    rw [pack_extend hk]
  rw [e1]
  refine h1.congr' ?_
  have hl' : ∀ᶠ j in atTop, ∀ i ∈ Finset.range k, i < (q j).2.length :=
    (Filter.eventually_all_finset _).2 fun i hi => hl i (Finset.mem_range.1 hi)
  filter_upwards [hl'] with j hj
  have hj' : ∀ i : Fin k, (i : ℕ) < (q j).2.length := fun i => hj i (Finset.mem_range.2 i.2)
  have a := reindex (μ := fun i => freshDisk (some (P909.sizeAt (q j) i))) (fun i => inferInstance)
    (σ := fun i : Fin k => P909.pick (q j) i) (fun i i' h => Fin.ext (pick_inj (hj' i) (hj' i') h))
    (φ := fun i => readE d (P j) (childMode (n j) (m j) (q j) (P909.pick (q j) i))) fun i => readE_measurable d _ _
  have b := im (μ := Measure.infinitePi fun i => freshDisk (some (P909.sizeAt (q j) i)))
    (f := fun y (i : Fin k) => readE d (P j) (childMode (n j) (m j) (q j) (P909.pick (q j) i)) (y (P909.pick (q j) i)))
    (measurable_pi_iff.2 fun i => (readE_measurable d _ _).comp (measurable_pi_apply _)) (mF (rootData (P j) (n j) (m j) (q j)))
  rw [a] at b
  refine b.trans (integral_congr_ae (.of_forall fun y => ?_))
  change f (pack k k₀ (_, extend k _)) = f (pack k k₀ (_, _))
  rw [pack_extend hk _ (childPair d (P j) (n j) (m j) (q j) y)]
  congr 4
  funext i
  exact (ite_eq_left (hj' i)).symm

end CriticalFK.P1592
