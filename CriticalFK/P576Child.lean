import CriticalFK.P574SeenTypical

/-! Estimates for events of a helper run which read ALL its letters, given a bound which is
uniform in the first letters (adaptive form of `P574OneChild`, `P574Levels`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

variable {C : ℝ≥0∞} {p₀ : ℕ} {d p : ℕ}

/-- One history. -/
lemma one_history_adaptive (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p)
    (t : Fin d → ℤ) {u : ℕ} (k : Fin (2*d)) {η : S20.HelperHistory} (hu : u ≤ η.mainWord.length)
    {T : ℕ} (hT : T ≤ F14.segmentBudget p) (hbT : smallBudget p₀ ≤ T)
    {V : Set (ℕ → RawMove)} (hV : MeasurableSet V) (hVd : Dep (Iio T) V)
    {B : ℝ≥0∞} (hB : ∀ b : List RawMove, b.length ≤ smallBudget p₀ → raw (splice b ⁻¹' V) ≤ B) :
    ∫⁻ z, tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η} ∩ Hits t u k V z)
      ∂finiteBalancedLaw p ≤
      ((C+1) * B) * helperLaw d p {x | helperHistory x t u k = η} := by
  set L := F14.segmentBudget η.startingPerimeter with hLdef
  have hBV : raw V ≤ B := by
    have := hB [] (Nat.zero_le _)
    rwa [show splice [] ⁻¹' V = V from by ext y; simp [show splice [] y = y from by
      funext i; simp [splice]]] at this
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
    simp only [augmented_eq z t ω k.2 (hword hω) hr, hq]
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
        · exact fresh_history z t k.2 hz η hV hVd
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
            rw [← fresh_raw L hV hVd]; ring
        _ ≤ _ := by gcongr; exact le_self_add
    · have hLb : L ≤ smallBudget p₀ :=
        Finset.le_sup (f := F14.segmentBudget) (Finset.mem_range.mpr (not_le.mp hq))
      refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right
        (hB (List.ofFn b) ((List.length_ofFn (f := b)).trans_le hLb)) _).trans ?_
      rw [ENNReal.tsum_mul_right]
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
      calc _ ≤ helperLaw d p {x | helperHistory x t u k = η} * B := mul_le_mul_left hsum _
        _ = 1 * B * helperLaw d p {x | helperHistory x t u k = η} := by ring
        _ ≤ _ := by gcongr; exact le_add_self
  · have hTL : T ≤ L := (not_le.mp hLT).le
    have hq : p₀ ≤ η.startingPerimeter := by
      by_contra hq
      have : L ≤ smallBudget p₀ :=
        Finset.le_sup (f := F14.segmentBudget) (Finset.mem_range.mpr (not_le.mp hq))
      omega
    refine (haug V T hTL hT hVd hq).trans ?_
    rw [raw_seq hTL hV hVd]
    calc _ = C * raw V * helperLaw d p {x | helperHistory x t u k = η} := by ring
      _ ≤ _ := by gcongr; exact le_self_add

/-- One child, given the word and all other children. -/
theorem one_child_adaptive (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p)
    (t : Fin d → ℤ) {u : ℕ} (k : Fin (2*d)) (o : Others) (hu : u ≤ o.1.length)
    {T : ℕ} (hT : T ≤ F14.segmentBudget p) (hbT : smallBudget p₀ ≤ T)
    {V : Set (ℕ → RawMove)} (hV : MeasurableSet V) (hVd : Dep (Iio T) V)
    {B : ℝ≥0∞} (hB : ∀ b : List RawMove, b.length ≤ smallBudget p₀ → raw (splice b ⁻¹' V) ≤ B) :
    ∫⁻ z in {z | others u z = o}, tapeLaw (Hits t u k V z) ∂finiteBalancedLaw p ≤
      ((C+1) * B) * finiteBalancedLaw p {z | others u z = o} := by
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
    _ ≤ ∑' η, ((C+1) * B) * ∫⁻ z in {z | others u z = o}, tapeLaw (H η z)
        ∂finiteBalancedLaw p := by
        refine ENNReal.tsum_le_tsum fun η => ?_
        by_cases ho : othersOf η = o
        · have hw : u ≤ η.mainWord.length := by
            rw [show η.mainWord = o.1 from congrArg Prod.fst ho]; exact hu
          refine (setLIntegral_le_lintegral _ _).trans
            ((one_history_adaptive hF hp t k hw hT hbT hV hVd hB).trans ?_)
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
    _ = ((C+1) * B) * ∫⁻ z in {z | others u z = o}, ∑' η, tapeLaw (H η z)
        ∂finiteBalancedLaw p := by
        rw [ENNReal.tsum_mul_left, lintegral_tsum fun _ => (measurable_of_countable _).aemeasurable]
    _ = _ := by
        congr 1
        rw [setLIntegral_congr_fun (g := fun _ => 1) hZ fun z hz => ?_]
        · simp
        · have := hsum (fun _ => univ) z hz
          simp only [inter_univ, measure_univ] at this
          exact this.symm

theorem children_bound_adaptive (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p)
    (t : Fin d → ℤ) (k : Fin (2*d)) (w : F14.Word)
    {T : ℕ} (hT : T ≤ F14.segmentBudget p) (hbT : smallBudget p₀ ≤ T)
    (V : ℕ → Set (ℕ → RawMove)) (hV : ∀ u, MeasurableSet (V u))
    (hVd : ∀ u, Dep (Iio T) (V u))
    (B : ℕ → ℝ≥0∞) (hB : ∀ u, ∀ b : List RawMove, b.length ≤ smallBudget p₀ →
      raw (splice b ⁻¹' V u) ≤ B u) (U : Finset ℕ) :
    (∀ u ∈ U, u ≤ w.length) →
    ∫⁻ z in {z | z.word = w}, ∏ u ∈ U, tapeLaw (Hits t u k (V u) z) ∂finiteBalancedLaw p ≤
      (∏ u ∈ U, ((C+1) * B u)) * finiteBalancedLaw p {z | z.word = w} := by
  induction U using Finset.induction_on_max with
  | empty => intro _; simp
  | insert m U hm ih =>
    intro hU
    have hmU : m ∉ U := fun h => lt_irrefl _ (hm m h)
    have hmw : m ≤ w.length := hU m (Finset.mem_insert_self _ _)
    simp only [Finset.prod_insert hmU]
    set G : FiniteBalancedSample → ℝ≥0∞ := fun z => ∏ u ∈ U, tapeLaw (Hits t u k (V u) z)
    -- the other factors are functions of the other children
    let S : List (F14.Step × S08.Filling) → Set FiniteBalancedSample := fun l =>
      {z | others m z = (w,l)}
    have hS : {z : FiniteBalancedSample | z.word = w} = ⋃ l, S l := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, S, others, Prod.mk.injEq]
      exact ⟨fun h => ⟨_,h,rfl⟩, fun ⟨_,h,_⟩ => h⟩
    have hdis : Pairwise (Function.onFun Disjoint S) := by
      intro l l' h
      rw [Function.onFun, Set.disjoint_left]
      intro z h1 h2
      exact h (Prod.mk.inj (h1.symm.trans h2)).2
    have hSm : ∀ l, MeasurableSet (S l) := fun _ => .of_discrete
    have hone : ∀ l, ∫⁻ z in S l, tapeLaw (Hits t m k (V m) z) * G z ∂finiteBalancedLaw p ≤
        ((C+1) * B m) * ∫⁻ z in S l, G z ∂finiteBalancedLaw p := by
      intro l
      by_cases hne : ∃ z₀, z₀ ∈ S l ∧ z₀.1 = p
      · obtain ⟨z₀,h0,hp0⟩ := hne
        have hG : ∀ᵐ z ∂(finiteBalancedLaw p).restrict (S l), G z = G z₀ := by
          rw [ae_restrict_iff' (hSm l)]
          filter_upwards [finite_perimeter p] with z hz hzS
          refine Finset.prod_congr rfl fun u hu => ?_
          have hzo : others m z = others m z₀ := hzS.trans h0.symm
          have hzw : z.word = w := congrArg Prod.fst hzS
          rw [hits_congr (hz.trans hp0.symm) (congrArg Prod.fst hzo) t k.2
            (hzw ▸ hU u (Finset.mem_insert_of_mem hu))
            (filling_of_others hzo (hm u hu) (hzw ▸ hmw)) (V u)]
        rw [lintegral_congr_ae (hG.mono fun z hz => by
            change tapeLaw _ * G z = tapeLaw (Hits t m k (V m) z) * G z₀; rw [hz]),
          lintegral_congr_ae hG, lintegral_mul_const _ (measurable_of_countable _),
          lintegral_const, Measure.restrict_apply_univ]
        calc _ ≤ ((C+1) * B m) * finiteBalancedLaw p (S l) * G z₀ :=
              mul_le_mul_left (one_child_adaptive hF hp t k (w,l) hmw hT hbT (hV m) (hVd m) (hB m)) _
          _ = _ := by ring
      · have h0 : finiteBalancedLaw p (S l) = 0 := by
          refine measure_mono_null (fun z hz => ?_) (ae_iff.mp (finite_perimeter p))
          exact fun h => hne ⟨z,hz,h⟩
        rw [setLIntegral_measure_zero _ _ h0]
        exact zero_le
    have ih' := ih fun u hu => hU u (Finset.mem_insert_of_mem hu)
    calc _ = ∑' l, ∫⁻ z in S l, tapeLaw (Hits t m k (V m) z) * G z ∂finiteBalancedLaw p := by
          rw [hS, lintegral_iUnion hSm hdis]
      _ ≤ ∑' l, ((C+1) * B m) * ∫⁻ z in S l, G z ∂finiteBalancedLaw p :=
          ENNReal.tsum_le_tsum hone
      _ = ((C+1) * B m) * ∫⁻ z in {z | z.word = w}, G z ∂finiteBalancedLaw p := by
          rw [ENNReal.tsum_mul_left, hS, lintegral_iUnion hSm hdis]
      _ ≤ _ := by
          exact (mul_le_mul_right ih' _).trans (le_of_eq (by ring))

end CriticalFK.P576
