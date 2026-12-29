import CriticalFK.P1295Limit

/-! P1163: soft tools. A relation which determines the output and holds almost surely for two
laws gives one Borel map for both. A limit in law is almost surely an accumulation point of
values at good finite samples. -/
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P1163

/-- One Borel map g with g ∘ a = b for the first law and g ∘ a' = b' for the second. -/
def Common {S S' A B : Type*} [MeasurableSpace S] [MeasurableSpace S'] [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure S) (ν : Measure S') (a : S → A) (b : S → B)
    (a' : S' → A) (b' : S' → B) : Prop :=
  ∃ g : A → B, Measurable g ∧ (∀ᵐ z ∂μ, g (a z) = b z) ∧ ∀ᵐ z ∂ν, g (a' z) = b' z

section Common
variable {S S' A B C : Type*} [MeasurableSpace S] [MeasurableSpace S'] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace C] {μ : Measure S} {ν : Measure S'}
  {a : S → A} {b : S → B} {a' : S' → A} {b' : S' → B}

theorem Common.of_eq {f : A → B} (hf : Measurable f) :
    Common μ ν a (fun z => f (a z)) a' (fun z => f (a' z)) :=
  ⟨f, hf, .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩

/-- The output may use an earlier output. -/
theorem Common.trans {c : S → C} {c' : S' → C} (h : Common μ ν a b a' b')
    (h' : Common μ ν (fun z => (a z, b z)) c (fun z => (a' z, b' z)) c') :
    Common μ ν a c a' c' := by
  obtain ⟨g, hg, g1, g2⟩ := h
  obtain ⟨f, hf, f1, f2⟩ := h'
  refine ⟨fun x => f (x, g x), hf.comp (measurable_id.prodMk hg), ?_, ?_⟩
  · filter_upwards [g1, f1] with z h1 h2
    rw [h1, h2]
  · filter_upwards [g2, f2] with z h1 h2
    rw [h1, h2]

theorem Common.map {f : B → C} (hf : Measurable f) (h : Common μ ν a b a' b') :
    Common μ ν a (fun z => f (b z)) a' (fun z => f (b' z)) := by
  obtain ⟨g, hg, g1, g2⟩ := h
  exact ⟨f ∘ g, hf.comp hg, g1.mono fun z h => congrArg f h, g2.mono fun z h => congrArg f h⟩

theorem Common.prod {c : S → C} {c' : S' → C} (h : Common μ ν a b a' b')
    (h' : Common μ ν a c a' c') :
    Common μ ν a (fun z => (b z, c z)) a' (fun z => (b' z, c' z)) := by
  obtain ⟨g, hg, g1, g2⟩ := h
  obtain ⟨f, hf, f1, f2⟩ := h'
  exact ⟨fun x => (g x, f x), hg.prodMk hf, by filter_upwards [g1, f1] with z h1 h2; rw [h1, h2],
    by filter_upwards [g2, f2] with z h1 h2; rw [h1, h2]⟩

theorem Common.pi {ι : Type*} [Countable ι] {D : ι → Type*} [∀ i, MeasurableSpace (D i)]
    {b : S → ∀ i, D i} {b' : S' → ∀ i, D i}
    (h : ∀ i, Common μ ν a (fun z => b z i) a' (fun z => b' z i)) : Common μ ν a b a' b' := by
  choose g hg g1 g2 using h
  refine ⟨fun x i => g i x, measurable_pi_iff.2 hg, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 g1] with z hz using funext hz
  · filter_upwards [ae_all_iff.2 g2] with z hz using funext hz

theorem Common.congr {c : S → B} {c' : S' → B} (h : Common μ ν a b a' b')
    (h1 : ∀ᵐ z ∂μ, b z = c z) (h2 : ∀ᵐ z ∂ν, b' z = c' z) : Common μ ν a c a' c' := by
  obtain ⟨g, hg, g1, g2⟩ := h
  exact ⟨g, hg, by filter_upwards [g1, h1] with z e1 e2; rw [e1, e2],
    by filter_upwards [g2, h2] with z e1 e2; rw [e1, e2]⟩

/-- A Borel relation G which determines the output. -/
theorem common_of_relation [StandardBorelSpace A] [StandardBorelSpace B] [Nonempty B]
    {G : Set (A × B)} (hG : MeasurableSet G) (hf : ∀ x y y', (x, y) ∈ G → (x, y') ∈ G → y = y')
    (h1 : ∀ᵐ z ∂μ, (a z, b z) ∈ G) (h2 : ∀ᵐ z ∂ν, (a' z, b' z) ∈ G) : Common μ ν a b a' b' := by
  classical
  have hi : Function.Injective fun p : G => p.1.1 := fun p q h => by
    obtain ⟨⟨x, y⟩, hp⟩ := p
    obtain ⟨⟨x', y'⟩, hq⟩ := q
    obtain rfl : x = x' := h
    obtain rfl := hf _ _ _ hp hq
    rfl
  have := hG.standardBorel
  have he : MeasurableEmbedding fun p : G => p.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hi
  have hm : Measurable (Function.extend (fun p : G => p.1.1) (fun p => p.1.2)
      fun _ => Classical.arbitrary B) :=
    he.measurable_extend (measurable_snd.comp measurable_subtype_coe) measurable_const
  exact ⟨_, hm, h1.mono fun z hz => hi.extend_apply (fun p : G => p.1.2) _ ⟨_, hz⟩,
    h2.mono fun z hz => hi.extend_apply (fun p : G => p.1.2) _ ⟨_, hz⟩⟩

end Common

section Samples
variable {X : Type} [TopologicalSpace X] {S : Type*}

/-- Limits of values f j z at samples z which are good at their stage, along stages j → ∞. -/
def Acc (f : ℕ → S → X) (G : ℕ → Set S) : Set X :=
  {x | ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : ℕ → S, (∀ k, z k ∈ G (φ k)) ∧
    Tendsto (fun k => f (φ k) (z k)) atTop (𝓝 x)}

theorem mem_acc_of [FirstCountableTopology X] {f : ℕ → S → X} {G : ℕ → Set S} {x : X}
    (h : ∀ U ∈ 𝓝 x, ∃ᶠ j in atTop, ∃ z ∈ G j, f j z ∈ U) : x ∈ Acc f G := by
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨φ, hφ, hz⟩ := extraction_forall_of_frequently fun k => h _ (hU.mem k)
  choose z hz1 hz2 using hz
  exact ⟨φ, hφ, z, hz1, hU.tendsto hz2⟩

theorem of_mem_acc {f : ℕ → S → X} {G : ℕ → Set S} {x : X} (h : x ∈ Acc f G) :
    ∀ U ∈ 𝓝 x, ∃ᶠ j in atTop, ∃ z ∈ G j, f j z ∈ U := by
  obtain ⟨φ, hφ, z, hz, ht⟩ := h
  intro U hU
  exact hφ.tendsto_atTop.frequently
    (((ht.eventually_mem hU).mono fun k hk => ⟨z k, hz k, hk⟩).frequently)

theorem isClosed_acc [FirstCountableTopology X] (f : ℕ → S → X) (G : ℕ → Set S) :
    IsClosed (Acc f G) := by
  refine isClosed_of_closure_subset fun x hx => mem_acc_of fun U hU => ?_
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hx V hV hxV
  exact (of_mem_acc hy V (hV.mem_nhds hyV)).mono fun j ⟨z, h1, h2⟩ => ⟨z, h1, hVU h2⟩

/-- Almost every point of a weak limit is the limit of values at good samples, when the bad
samples have small mass: for every ε there is a quality r such that the bad sets of quality r
have mass at most ε from some stage on. -/
theorem weakLimit_acc [MeasurableSpace X] [MeasurableSpace S] [SecondCountableTopology X]
    [TopologicalSpace.PseudoMetrizableSpace X] [BorelSpace X] {μ : ℕ → Measure S}
    {ν : Measure X} {f : ℕ → S → X} (hf : ∀ j, AEMeasurable (f j) (μ j))
    (h : S03.WeakLimit (fun j => (μ j).map (f j)) ν) {G : ℕ → ℕ → Set S}
    (hG : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r, ∀ᶠ j in atTop, μ j (G r j)ᶜ ≤ ε) :
    ν (⋃ r, Acc f (G r))ᶜ = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  obtain ⟨r, hr⟩ := hG ε (by exact_mod_cast hε)
  refine (measure_mono (compl_subset_compl.2 (subset_iUnion _ r))).trans ?_
  -- an open set around every point which is not reached
  have hx : ∀ x : ↥(Acc f (G r))ᶜ, ∃ U : Set X, IsOpen U ∧ x.1 ∈ U ∧
      ∀ᶠ j in atTop, ∀ z ∈ G r j, f j z ∉ U := by
    intro ⟨x, hx⟩
    by_contra hc
    push Not at hc
    refine hx (mem_acc_of fun U hU => ?_)
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
    exact (hc V hV hxV).mono fun j ⟨z, h1, h2⟩ => ⟨z, h1, hVU h2⟩
  choose U hU hxU hbad using hx
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have hsub : (Acc f (G r))ᶜ ⊆ ⋃ i ∈ T, U i := by
    rw [hTU]
    exact fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxU _⟩
  refine (measure_mono hsub).trans ?_
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨e, rfl⟩ := hT.exists_eq_range hne
  rw [biUnion_range, measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun n => ?_
  have hopen : IsOpen (accumulate (fun i => U (e i)) n) :=
    isOpen_biUnion fun i _ => hU (e i)
  refine P1295.open_le h hopen ENNReal.coe_ne_top ?_
  have hall : ∀ᶠ j in atTop, ∀ i ≤ n, ∀ z ∈ G r j, f j z ∉ U (e i) :=
    (finite_le_nat n).eventually_all.2 fun i _ => hbad (e i)
  filter_upwards [hr, hall] with j h1 h2
  rw [Measure.map_apply_of_aemeasurable (hf j) hopen.measurableSet]
  refine (measure_mono fun z hz hg => ?_).trans h1
  obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hz
  exact h2 i hi z hg hz

end Samples

section Pair
variable {A B : Type} [TopologicalSpace A] [MeasurableSpace A] [StandardBorelSpace A]
  [TopologicalSpace B] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [SecondCountableTopology A] [TopologicalSpace.PseudoMetrizableSpace A] [BorelSpace A]
  [SecondCountableTopology B] [TopologicalSpace.PseudoMetrizableSpace B] [BorelSpace B]
  {S S' : Type*} [MeasurableSpace S] [MeasurableSpace S']

/-- The tool for the pieces of the plan. Finite readings f of two sources converge in law to
(a,b) and (a',b'). If along good samples the limit of the first coordinate determines the
limit of the second, also between the two sources, then one Borel map reads b from a.
`Acc f (G r)`: the limits of readings along samples of quality r. -/
theorem common_of_samples {W W' ι ι' : Type*} [Countable ι] [Countable ι']
    [MeasurableSpace W] [MeasurableSpace W']
    {μ : ι → ℕ → Measure S} {ν : ι → Measure W} {f : ℕ → S → A × B} {g : W → A × B}
    {μ' : ι' → ℕ → Measure S'} {ν' : ι' → Measure W'} {f' : ℕ → S' → A × B} {g' : W' → A × B}
    {M : Measure W} {M' : Measure W'}
    (hM : ∀ q : W → Prop, (∀ i, ∀ᵐ z ∂ν i, q z) → ∀ᵐ z ∂M, q z)
    (hM' : ∀ q : W' → Prop, (∀ i, ∀ᵐ z ∂ν' i, q z) → ∀ᵐ z ∂M', q z)
    (hf : ∀ i j, AEMeasurable (f j) (μ i j)) (hg : ∀ i, AEMeasurable g (ν i))
    (hf' : ∀ i j, AEMeasurable (f' j) (μ' i j)) (hg' : ∀ i, AEMeasurable g' (ν' i))
    (h : ∀ i, S03.WeakLimit (fun j => (μ i j).map (f j)) ((ν i).map g))
    (h' : ∀ i, S03.WeakLimit (fun j => (μ' i j).map (f' j)) ((ν' i).map g'))
    {G : ℕ → ℕ → Set S} {G' : ℕ → ℕ → Set S'}
    (hG : ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ∃ r, ∀ᶠ j in atTop, μ i j (G r j)ᶜ ≤ ε)
    (hG' : ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ∃ r, ∀ᶠ j in atTop, μ' i j (G' r j)ᶜ ≤ ε)
    (hu : ∀ x y y', (x, y) ∈ (⋃ r, Acc f (G r)) ∪ ⋃ r, Acc f' (G' r) →
      (x, y') ∈ (⋃ r, Acc f (G r)) ∪ ⋃ r, Acc f' (G' r) → y = y') :
    Common M M' (fun z => (g z).1) (fun z => (g z).2) (fun z => (g' z).1)
      (fun z => (g' z).2) := by
  have b1 : MeasurableSet (⋃ r, Acc f (G r)) :=
    .iUnion fun r => (isClosed_acc f (G r)).measurableSet
  have b2 : MeasurableSet (⋃ r, Acc f' (G' r)) :=
    .iUnion fun r => (isClosed_acc f' (G' r)).measurableSet
  refine common_of_relation (b1.union b2) hu (hM _ fun i => ?_) (hM' _ fun i => ?_)
  · have h1 := weakLimit_acc (hf i) (h i) (hG i)
    exact (ae_of_ae_map (hg i) (mem_ae_iff.2 h1)).mono fun z hz => .inl hz
  · have h1 := weakLimit_acc (hf' i) (h' i) (hG' i)
    exact (ae_of_ae_map (hg' i) (mem_ae_iff.2 h1)).mono fun z hz => .inr hz

end Pair
end CriticalFK.P1163
