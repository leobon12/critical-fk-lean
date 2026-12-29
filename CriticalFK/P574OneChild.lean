import CriticalFK.P574Child

/-! The estimate for one offspring disk, given the word and all other children. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P574
open I01 S08

/-- The bound of `U10_3_helpers_actual` with its constants. -/
def Fresh (C : ℝ≥0∞) (p₀ : ℕ) : Prop :=
  ∀ (d p : ℕ) (t : Fin d → ℤ) (u : ℕ), 0 < p → ∀ k,
    ((helperKernels d p t u).augmentedWordJoint k).restrict
        {z | z.1.available = true ∧ p₀ ≤ z.1.startingPerimeter} ≤
      C • (((helperKernels d p t u).historyLaw k).restrict
        {h | h.available = true ∧ p₀ ≤ h.startingPerimeter} ⊗ₘ S20.helperRawKernel)

/-- Largest budget of a polygon below the threshold. -/
def smallBudget (p₀ : ℕ) : ℕ := (Finset.range p₀).sup F14.segmentBudget

instance helper_probability (d p : ℕ) [h : IsProbabilityMeasure (finiteBalancedLaw p)] :
    IsProbabilityMeasure (helperLaw d p) := by
  constructor
  rw [helperLaw_apply]
  simp

variable {C : ℝ≥0∞} {p₀ : ℕ} {d p : ℕ}

lemma aug_bound (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p)
    (t : Fin d → ℤ) (u : ℕ) (k : Fin (2*d))
    {η : S20.HelperHistory} (hη : η.available = true) (hη' : p₀ ≤ η.startingPerimeter)
    (S : Set (List RawMove)) :
    helperLaw d p {x | helperHistory x t u k = η ∧ helperAugmentedWord x t u k ∈ S} ≤
      C * (rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget η.startingPerimeter)
          {b | List.ofFn b ∈ S} * helperLaw d p {x | helperHistory x t u k = η}) := by
  have h := hF d p t u hp k ({η} ×ˢ S)
  have hm1 : Measurable (fun x : HelperSample => (helperHistory x t u k, helperAugmentedWord x t u k)) :=
    measurable_of_countable _
  have hm2 : Measurable (fun x : HelperSample => helperHistory x t u k) := measurable_of_countable _
  have hms : MeasurableSet (({η} : Set S20.HelperHistory) ×ˢ S) :=
    (measurableSet_singleton η).prod (MeasurableSpace.measurableSet_top)
  have hsub : ({η} : Set S20.HelperHistory) ×ˢ S ⊆
      {z | z.1.available = true ∧ p₀ ≤ z.1.startingPerimeter} := by
    rintro ⟨a,b⟩ ⟨rfl,-⟩; exact ⟨hη,hη'⟩
  rw [Measure.restrict_apply hms, inter_eq_self_of_subset_left hsub] at h
  have h1 : (helperKernels d p t u).augmentedWordJoint k ({η} ×ˢ S) =
      helperLaw d p {x | helperHistory x t u k = η ∧ helperAugmentedWord x t u k ∈ S} := by
    change (helperLaw d p).map _ _ = _
    rw [Measure.map_apply hm1 hms]
    rfl
  rw [h1] at h
  refine h.trans ?_
  have : IsProbabilityMeasure ((helperKernels d p t u).historyLaw k) :=
    (Measure.isProbabilityMeasure_map_iff hm2.aemeasurable).2 inferInstance
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_mul_right ?_ _
  have hker : S20.helperRawKernel η = (rawWordLaw S03.cStar S03.f S03.gTilde
      (F14.segmentBudget η.startingPerimeter)).map List.ofFn :=
    S13.kernelOrZero_apply _ (measurable_of_countable _) η
  by_cases hsf : IsSFiniteKernel S20.helperRawKernel
  swap
  · rw [Measure.compProd_of_not_isSFiniteKernel _ _ hsf]; simp
  rw [Measure.compProd_apply_prod (measurableSet_singleton η) MeasurableSpace.measurableSet_top,
    lintegral_singleton, hker, Measure.map_apply (measurable_of_countable _)
      MeasurableSpace.measurableSet_top]
  refine mul_le_mul_right ((Measure.restrict_apply_le _ _).trans ?_) _
  exact (Measure.map_apply hm2 (measurableSet_singleton η)).le

/-- `raw` does not see a finite prefix which an event does not read. -/
lemma raw_prefix {a T L : ℕ} (hL : L ≤ a) {V : Set (ℕ → RawMove)} (hV : MeasurableSet V)
    (hVd : Reads a T V) (b : Fin L → RawMove) : raw (splice (List.ofFn b) ⁻¹' V) = raw V := by
  rw [fresh_raw L hV hVd.below]
  have : ∀ b' : Fin L → RawMove, splice (List.ofFn b') ⁻¹' V = splice (List.ofFn b) ⁻¹' V := by
    intro b'
    ext y
    refine hVd _ _ fun i hi => ?_
    have h1 : ¬ i < L := not_lt.mpr (hL.trans hi.1)
    simp [splice, h1]
  have h1 : ∑' b : Fin L → RawMove, rawWordLaw S03.cStar S03.f S03.gTilde L {b} = 1 := by
    have := lintegral_countable' (μ := rawWordLaw S03.cStar S03.f S03.gTilde L)
      (fun _ => (1 : ℝ≥0∞))
    simpa using this.symm
  simp_rw [this, ENNReal.tsum_mul_right, h1, one_mul]

/-- The raw sequence and its first letters, for events which read only those. -/
lemma raw_seq {T L : ℕ} (hL : T ≤ L) {V : Set (ℕ → RawMove)} (hV : MeasurableSet V)
    (hVd : Dep (Iio T) V) :
    rawWordLaw S03.cStar S03.f S03.gTilde L
      {b | (fun i => (List.ofFn b)[i]?.getD (.left,0)) ∈ V} = raw V := by
  have hr : raw.map (fun (x : ℕ → RawMove) (i : Fin L) => x i.val) =
      rawWordLaw S03.cStar S03.f S03.gTilde L := by
    rw [iid_comp rho Fin.val_injective]
    exact Measure.infinitePi_eq_pi _
  rw [← hr, Measure.map_apply (by fun_prop) .of_discrete]
  congr 1
  ext x
  refine hVd _ _ fun i hi => ?_
  have : i < L := lt_of_lt_of_le hi hL
  simp [this]

/-- The augmented word in terms of the letters. -/
lemma augmented_eq (z : FiniteBalancedSample) (t : Fin d → ℤ) (ω : Tapes) {u k : ℕ}
    (hk : k < 2*d) (hu : u ≤ z.word.length) {r : HelperRun}
    (hr : scheduledRun (withTapes d z ω) t u k = some r) :
    helperAugmentedWord (withTapes d z ω) t u k =
      (List.range (F14.segmentBudget r.filling.1)).map
        (r.increment (List.ofFn fun l : Fin (tapeLength z) => tailAt ω (u*(2*d)+k) l)) := by
  simp only [helperAugmentedWord, hr, tape_withTapes z ω hk hu]

lemma hist_facts {x : HelperSample} {t : Fin d → ℤ} {u k : ℕ} {r : HelperRun}
    (h : scheduledRun x t u k = some r) :
    (helperHistory x t u k).available = true ∧
      (helperHistory x t u k).startingPerimeter = r.filling.1 := by
  simp [helperHistory, h]

lemma hist_word (z : FiniteBalancedSample) (t : Fin d → ℤ) (u k : ℕ) (ω : Tapes) :
    (helperHistory (withTapes d z ω) t u k).mainWord = z.word := main_word z

/-- One history. -/
lemma one_history (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p)
    (t : Fin d → ℤ) {u : ℕ} (k : Fin (2*d)) {η : S20.HelperHistory} (hu : u ≤ η.mainWord.length)
    {T : ℕ} (hT : T ≤ F14.segmentBudget p) (hbT : smallBudget p₀ ≤ T)
    {V : Set (ℕ → RawMove)} (hV : MeasurableSet V) (hVd : Reads (smallBudget p₀) T V) :
    ∫⁻ z, tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η} ∩ Hits t u k V z)
      ∂finiteBalancedLaw p ≤
      ((C+1) * raw V) * helperLaw d p {x | helperHistory x t u k = η} := by
  set L := F14.segmentBudget η.startingPerimeter with hLdef
  have hm : ∀ A : Set HelperSample, helperLaw d p A =
      ∫⁻ z, tapeLaw (withTapes d z ⁻¹' A) ∂finiteBalancedLaw p := helperLaw_apply d p
  have hword : ∀ {z : FiniteBalancedSample} {ω : Tapes},
      helperHistory (withTapes d z ω) t u k = η → u ≤ z.word.length := by
    intro z ω h
    rw [← hist_word z t u k ω, h]; exact hu
  by_cases hη : η.available = true
  swap
  · have : ∀ z, {ω | helperHistory (withTapes d z ω) t u k = η} ∩ Hits t u k V z = ∅ := by
      intro z
      refine eq_empty_of_forall_notMem ?_
      rintro ω ⟨h1,r,h2,-⟩
      exact hη (h1 ▸ (hist_facts h2).1)
    simp [this]
  -- events of the letters below the tape length are events of the augmented word
  have haug : ∀ (V' : Set (ℕ → RawMove)) (T' : ℕ), T' ≤ L → T' ≤ F14.segmentBudget p →
      Dep (Iio T') V' → p₀ ≤ η.startingPerimeter →
      ∫⁻ z, tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η} ∩ Hits t u k V' z)
        ∂finiteBalancedLaw p ≤ C * (rawWordLaw S03.cStar S03.f S03.gTilde L
          {b | (fun i => (List.ofFn b)[i]?.getD (.left,0)) ∈ V'} *
            helperLaw d p {x | helperHistory x t u k = η}) := by
    intro V' T' h1 h2 h3 h4
    refine le_trans ?_ (aug_bound hF hp t u k hη h4 {l | (fun i => l[i]?.getD (.left,0)) ∈ V'})
    rw [hm]
    refine lintegral_mono_ae ?_
    filter_upwards [finite_perimeter p] with z hz
    refine measure_mono ?_
    rintro ω ⟨hω,r,hr,hrV⟩
    refine ⟨hω,?_⟩
    have hq : F14.segmentBudget r.filling.1 = L := by
      rw [← (hist_facts hr).2, hω]
    simp only [mem_ofPred_eq, augmented_eq z t ω k.2 (hword hω) hr, hq]
    refine (h3 _ _ fun i hi => ?_).mpr hrV
    have hi' : i < T' := hi
    have hiL : i < L := by omega
    simp only [List.getElem?_map, List.getElem?_range hiL, Option.map_some, Option.getD_some]
    refine increment_eq r _ ?_
    have := tapeLength_le z
    rw [hz] at this
    omega
  by_cases hLT : L ≤ T
  · -- split according to the first `L` letters
    have hsplit : ∫⁻ z, tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η} ∩ Hits t u k V z)
        ∂finiteBalancedLaw p = ∑' b : Fin L → RawMove,
        (∫⁻ z, tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η} ∩
          Hits t u k {x | ∀ i, x i.val = b i} z) ∂finiteBalancedLaw p) *
            raw (splice (List.ofFn b) ⁻¹' V) := by
      have : ∀ z, tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η} ∩ Hits t u k V z) =
          ∑' b : Fin L → RawMove, tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η} ∩
            Hits t u k {x | ∀ i, x i.val = b i} z) * raw (splice (List.ofFn b) ⁻¹' V) := by
        intro z
        by_cases hz : u ≤ z.word.length
        · exact fresh_history z t k.2 hz η hV hVd.below
        · have he : {ω | helperHistory (withTapes d z ω) t u k = η} = ∅ :=
            eq_empty_of_forall_notMem fun ω hω => hz (hword hω)
          simp [he]
      simp_rw [this]
      rw [lintegral_tsum fun b => (measurable_of_countable _).aemeasurable]
      exact tsum_congr fun b => lintegral_mul_const _ (measurable_of_countable _)
    rw [hsplit]
    by_cases hq : p₀ ≤ η.startingPerimeter
    · calc _ ≤ ∑' b : Fin L → RawMove, C * (rawWordLaw S03.cStar S03.f S03.gTilde L {b} *
            helperLaw d p {x | helperHistory x t u k = η}) * raw (splice (List.ofFn b) ⁻¹' V) := by
            refine ENNReal.tsum_le_tsum fun b => mul_le_mul_left ?_ _
            refine (haug _ L le_rfl (hLT.trans hT) (fun x y hxy => ?_) hq).trans ?_
            · exact forall_congr' fun i => by rw [hxy i.val i.isLt]
            · refine mul_le_mul_right (mul_le_mul_left (measure_mono fun b' hb' => ?_) _) _
              refine funext fun i => ?_
              simpa using hb' i
        _ = C * helperLaw d p {x | helperHistory x t u k = η} *
            ∑' b : Fin L → RawMove, rawWordLaw S03.cStar S03.f S03.gTilde L {b} *
              raw (splice (List.ofFn b) ⁻¹' V) := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun b => by ring
        _ = C * raw V * helperLaw d p {x | helperHistory x t u k = η} := by
            rw [← fresh_raw L hV hVd.below]; ring
        _ ≤ _ := by gcongr; exact le_self_add
    · have hLb : L ≤ smallBudget p₀ :=
        Finset.le_sup (f := F14.segmentBudget) (Finset.mem_range.mpr (not_le.mp hq))
      simp_rw [raw_prefix hLb hV hVd, ENNReal.tsum_mul_right]
      have hsum : ∑' b : Fin L → RawMove, ∫⁻ z, tapeLaw
          ({ω | helperHistory (withTapes d z ω) t u k = η} ∩
            Hits t u k {x | ∀ i, x i.val = b i} z) ∂finiteBalancedLaw p ≤
          helperLaw d p {x | helperHistory x t u k = η} := by
        rw [← lintegral_tsum fun b => (measurable_of_countable _).aemeasurable, hm]
        refine lintegral_mono fun z => ?_
        by_cases hz : u ≤ z.word.length
        swap
        · have he : {ω | helperHistory (withTapes d z ω) t u k = η} = ∅ :=
            eq_empty_of_forall_notMem fun ω hω => hz (hword hω)
          simp [he]
        have hH := fresh_history z t k.2 hz η (V := univ) (T := 0) MeasurableSet.univ
          (fun _ _ _ => Iff.rfl)
        simp only [preimage_univ, measure_univ, mul_one] at hH
        rw [← hH]
        exact measure_mono inter_subset_left
      calc _ ≤ helperLaw d p {x | helperHistory x t u k = η} * raw V := mul_le_mul_left hsum _
        _ = 1 * raw V * helperLaw d p {x | helperHistory x t u k = η} := by ring
        _ ≤ _ := by gcongr; exact le_add_self
  · have hTL : T ≤ L := (not_le.mp hLT).le
    have hq : p₀ ≤ η.startingPerimeter := by
      by_contra hq
      have : L ≤ smallBudget p₀ :=
        Finset.le_sup (f := F14.segmentBudget) (Finset.mem_range.mpr (not_le.mp hq))
      omega
    refine (haug V T hTL hT hVd.below hq).trans ?_
    rw [raw_seq hTL hV hVd.below]
    calc _ = C * raw V * helperLaw d p {x | helperHistory x t u k = η} := by ring
      _ ≤ _ := by gcongr; exact le_self_add

/-- What a history says about the other children. -/
def othersOf (η : S20.HelperHistory) : Others :=
  (η.mainWord, (η.retainedMainBlocks.map fun b => b.moves.map fun m => (m.step,m.filling)).flatten)

lemma othersOf_history (z : FiniteBalancedSample) (t : Fin d → ℤ) (u k : ℕ) (ω : Tapes) :
    othersOf (helperHistory (withTapes d z ω) t u k) = others u z := by
  have h1 := hist_word z t u k ω
  unfold othersOf others
  rw [h1]
  simp [helperHistory, trace_withTapes, Function.comp_def]

/-- One child, given the word and all other children. -/
theorem one_child (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p)
    (t : Fin d → ℤ) {u : ℕ} (k : Fin (2*d)) (o : Others) (hu : u ≤ o.1.length)
    {T : ℕ} (hT : T ≤ F14.segmentBudget p) (hbT : smallBudget p₀ ≤ T)
    {V : Set (ℕ → RawMove)} (hV : MeasurableSet V) (hVd : Reads (smallBudget p₀) T V) :
    ∫⁻ z in {z | others u z = o}, tapeLaw (Hits t u k V z) ∂finiteBalancedLaw p ≤
      ((C+1) * raw V) * finiteBalancedLaw p {z | others u z = o} := by
  let H : S20.HelperHistory → FiniteBalancedSample → Set Tapes := fun η z =>
    {ω | helperHistory (withTapes d z ω) t u k = η}
  have hlen : ∀ {z}, others u z = o → u ≤ z.word.length := fun {z} h => by
    rw [show z.word = o.1 from congrArg Prod.fst h]; exact hu
  have hHm : ∀ η {z}, others u z = o → MeasurableSet (H η z) := fun η z hz =>
    (discrete_dep (I := startSites d u k (S03.diskLoops z.disk.1)) (n := S03.diskLoops z.disk.1)
      (fun s hs => by
        simp only [startSites, coinSites, Finset.mem_product, Finset.mem_range] at hs
        exact hs.2.2)
      (fun ω => helperHistory (withTapes d z ω) t u k)
      (fun x x' h => (history_congr z t k.2 (hlen hz) fun i hi c hc => h _ (mem_startSites hi hc)).1) η).1
  have hsum : ∀ (S : FiniteBalancedSample → Set Tapes) z, others u z = o →
      tapeLaw (S z) = ∑' η, tapeLaw (H η z ∩ S z) := by
    intro S z hz
    have hdis : Pairwise (Function.onFun Disjoint fun η => H η z) := by
      intro η η' h
      rw [Function.onFun, Set.disjoint_left]
      exact fun ω h1 h2 => h (h1.symm.trans h2)
    have hcov : ⋃ η, H η z = univ := eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨_,rfl⟩
    have h2 := measure_iUnion (μ := tapeLaw.restrict (S z)) hdis fun η => hHm η hz
    rw [hcov, Measure.restrict_apply_univ] at h2
    rw [h2]
    exact tsum_congr fun η => Measure.restrict_apply (hHm η hz)
  have hZ : MeasurableSet {z | others u z = o} := .of_discrete
  calc _ = ∫⁻ z in {z | others u z = o}, ∑' η, tapeLaw (H η z ∩ Hits t u k V z)
        ∂finiteBalancedLaw p := setLIntegral_congr_fun hZ fun z hz => hsum _ z hz
    _ = ∑' η, ∫⁻ z in {z | others u z = o}, tapeLaw (H η z ∩ Hits t u k V z)
        ∂finiteBalancedLaw p := lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable
    _ ≤ ∑' η, ((C+1) * raw V) * ∫⁻ z in {z | others u z = o}, tapeLaw (H η z)
        ∂finiteBalancedLaw p := by
        refine ENNReal.tsum_le_tsum fun η => ?_
        by_cases ho : othersOf η = o
        · have hw : u ≤ η.mainWord.length := by
            rw [show η.mainWord = o.1 from congrArg Prod.fst ho]; exact hu
          refine (setLIntegral_le_lintegral _ _).trans
            ((one_history hF hp t k hw hT hbT hV hVd).trans ?_)
          refine mul_le_mul_right ?_ _
          rw [helperLaw_apply, ← lintegral_add_compl _ hZ]
          have h0 : ∫⁻ z in {z | others u z = o}ᶜ, tapeLaw (withTapes d z ⁻¹'
              {x | helperHistory x t u k = η}) ∂finiteBalancedLaw p = 0 := by
            rw [setLIntegral_congr_fun (g := fun _ => 0) hZ.compl]
            · simp
            · intro z hz
              have : withTapes d z ⁻¹' {x | helperHistory x t u k = η} = ∅ := by
                refine eq_empty_of_forall_notMem fun ω hω => hz ?_
                have h3 : helperHistory (withTapes d z ω) t u k = η := hω
                have h4 := othersOf_history z t u k ω
                rw [h3, ho] at h4
                exact h4.symm
              simp only [this, measure_empty]
          rw [h0, add_zero]
          exact le_rfl
        · have h0 : ∀ z, others u z = o → H η z = ∅ := fun z hz =>
            eq_empty_of_forall_notMem fun ω hω => ho (by
              rw [← hz, ← othersOf_history z t u k ω]
              exact congrArg othersOf (Eq.symm hω))
          rw [setLIntegral_congr_fun (g := fun _ => 0) hZ fun z hz => by
            simp only [h0 z hz, empty_inter, measure_empty]]
          simp
    _ = ((C+1) * raw V) * ∫⁻ z in {z | others u z = o}, ∑' η, tapeLaw (H η z)
        ∂finiteBalancedLaw p := by
        rw [ENNReal.tsum_mul_left, lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable]
    _ = _ := by
        congr 1
        rw [setLIntegral_congr_fun (g := fun _ => 1) hZ fun z hz => ?_]
        · simp
        · have := hsum (fun _ => univ) z hz
          simp only [inter_univ, measure_univ] at this
          exact this.symm

end CriticalFK.P574
