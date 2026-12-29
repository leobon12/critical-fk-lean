import CriticalFK.P574OneChild

/-! Several children and several scales: the runs which are seen from one label at many
scales are exceptional at all of them only with a product probability. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P574
open I01 S08

variable {C : ℝ≥0∞} {p₀ : ℕ} {d p : ℕ}

/-! ### Independence of the tapes of different children -/

def blockSites (d u k n T : ℕ) : Finset Site := startSites d u k n ∪ tailSites (u*(2*d)+k) 0 T

lemma hits_facts (z : FiniteBalancedSample) (t : Fin d → ℤ) {u k T : ℕ} (hk : k < 2*d)
    (hu : u ≤ z.word.length) {V : Set (ℕ → RawMove)} (hVd : Dep (Iio T) V) :
    MeasurableSet (Hits t u k V z) ∧
      Dep (blockSites d u k (S03.diskLoops z.disk.1) T : Set Site) (Hits t u k V z) := by
  have h := discrete_dep (I := blockSites d u k (S03.diskLoops z.disk.1) T)
    (n := S03.diskLoops z.disk.1 + T) (fun s hs => by
      simp only [blockSites, startSites, coinSites, tailSites, Finset.mem_union,
        Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hs
      omega)
    (fun ω => ω ∈ Hits t u k V z) (fun x x' h => propext ?_) True
  · simpa only [eq_iff_iff, iff_true, ofPred_mem_eq] using h
  · have h1 := (history_congr z t hk hu (ω := x) (ω' := x') fun i hi c hc =>
      h _ (Finset.mem_union_left _ (mem_startSites hi hc))).2
    simp only [Hits, mem_ofPred_eq, h1]
    refine exists_congr fun r => and_congr_right fun _ => splice_dep _ hVd _ _ fun l hl => ?_
    simp only [tailAt]
    rw [h (u*(2*d)+k,true,l) (Finset.mem_union_right _ (mem_tailSites hl))]

lemma block_index {e u u' i i' : ℕ} (hi : i < e) (hi' : i' < e) (h : u*e+i = u'*e+i') :
    u = u' := by
  rcases lt_trichotomy u u' with hlt | heq | hlt
  · have := Nat.mul_le_mul_right e (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this; omega
  · exact heq
  · have := Nat.mul_le_mul_right e (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this; omega

lemma blocks_disjoint {u u' k n T : ℕ} (hk : k < 2*d) (h : u ≠ u') :
    Disjoint (blockSites d u k n T) (blockSites d u' k n T) := by
  have hj : ∀ {v : ℕ} {s : Site}, s ∈ blockSites d v k n T → ∃ i < 2*d, s.1 = v*(2*d)+i := by
    intro v s hs
    simp only [blockSites, startSites, coinSites, tailSites, Finset.mem_union,
      Finset.mem_product, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hs
    rcases hs with ⟨⟨i,hi,he⟩,-⟩ | ⟨he,-⟩
    · exact ⟨i,by omega,he.symm⟩
    · exact ⟨k,hk,he⟩
  rw [Finset.disjoint_left]
  intro s h1 h2
  obtain ⟨i,hi,he⟩ := hj h1
  obtain ⟨i',hi',he'⟩ := hj h2
  exact h (block_index hi hi' (he.symm.trans he'))

/-! ### Several children -/

lemma hits_congr {z z' : FiniteBalancedSample} (hp : z.1 = z'.1) (hw : z.word = z'.word)
    (t : Fin d → ℤ) {u k : ℕ} (hk : k < 2*d) (hu : u ≤ z.word.length)
    (hF : (balancedTrace z.code).fillingAt u = (balancedTrace z'.code).fillingAt u)
    (V : Set (ℕ → RawMove)) : Hits t u k V z = Hits t u k V z' := by
  have hper : (balancedTrace z.code).perimeter = (balancedTrace z'.code).perimeter := by
    rw [main_perimeter, main_perimeter, hp]
  have hst : (balancedTrace z.code).steps.map Prod.fst = (balancedTrace z'.code).steps.map Prod.fst := by
    rw [main_word, main_word, hw]
  ext ω
  have hs : seedSlot (withTapes d z ω) t u = seedSlot (withTapes d z' ω) t u := by
    funext i
    simp only [seedSlot, trace_withTapes, slot_congr hper hst, (label_congr hper hst).2.2]
  simp only [Hits, mem_ofPred_eq]
  rw [run_withTapes z t ω hk hu ω, run_withTapes z' t ω hk (hw ▸ hu) ω, hF, hs]

lemma filling_of_others {z z' : FiniteBalancedSample} {m u : ℕ} (h : others m z = others m z')
    (hum : u < m) (hm : m ≤ z.word.length) :
    (balancedTrace z.code).fillingAt u = (balancedTrace z'.code).fillingAt u := by
  have h1 : (balancedTrace z.code).steps.eraseIdx m = (balancedTrace z'.code).steps.eraseIdx m :=
    congrArg Prod.snd h
  have hw : z.word = z'.word := congrArg Prod.fst h
  have h2 : (balancedTrace z.code).steps[u]? = (balancedTrace z'.code).steps[u]? := by
    rw [← List.getElem?_eraseIdx_of_lt hum, h1, List.getElem?_eraseIdx_of_lt hum]
  have hl : u < (balancedTrace z.code).steps.length := by
    have := congrArg List.length (main_word z)
    rw [List.length_map] at this
    omega
  have h3 : (balancedTrace z.code).steps[u]? = some (balancedTrace z.code).steps[u] :=
    List.getElem?_eq_getElem hl
  unfold SegmentTrace.fillingAt
  rw [← h2, h3]
  rfl

theorem children_bound (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p)
    (t : Fin d → ℤ) (k : Fin (2*d)) (w : F14.Word)
    {T : ℕ} (hT : T ≤ F14.segmentBudget p) (hbT : smallBudget p₀ ≤ T)
    (V : ℕ → Set (ℕ → RawMove)) (hV : ∀ u, MeasurableSet (V u))
    (hVd : ∀ u, Reads (smallBudget p₀) T (V u)) (U : Finset ℕ) :
    (∀ u ∈ U, u ≤ w.length) →
    ∫⁻ z in {z | z.word = w}, ∏ u ∈ U, tapeLaw (Hits t u k (V u) z) ∂finiteBalancedLaw p ≤
      (∏ u ∈ U, ((C+1) * raw (V u))) * finiteBalancedLaw p {z | z.word = w} := by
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
        ((C+1) * raw (V m)) * ∫⁻ z in S l, G z ∂finiteBalancedLaw p := by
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
        calc _ ≤ ((C+1) * raw (V m)) * finiteBalancedLaw p (S l) * G z₀ :=
              mul_le_mul_left (one_child hF hp t k (w,l) hmw hT hbT (hV m) (hVd m)) _
          _ = _ := by ring
      · have h0 : finiteBalancedLaw p (S l) = 0 := by
          refine measure_mono_null (fun z hz => ?_) (ae_iff.mp (finite_perimeter p))
          exact fun h => hne ⟨z,hz,h⟩
        rw [setLIntegral_measure_zero _ _ h0]
        exact zero_le
    have ih' := ih fun u hu => hU u (Finset.mem_insert_of_mem hu)
    calc _ = ∑' l, ∫⁻ z in S l, tapeLaw (Hits t m k (V m) z) * G z ∂finiteBalancedLaw p := by
          rw [hS, lintegral_iUnion hSm hdis]
      _ ≤ ∑' l, ((C+1) * raw (V m)) * ∫⁻ z in S l, G z ∂finiteBalancedLaw p :=
          ENNReal.tsum_le_tsum hone
      _ = ((C+1) * raw (V m)) * ∫⁻ z in {z | z.word = w}, G z ∂finiteBalancedLaw p := by
          rw [ENNReal.tsum_mul_left, hS, lintegral_iUnion hSm hdis]
      _ ≤ _ := by
          exact (mul_le_mul_right ih' _).trans (le_of_eq (by ring))

/-! ### Several scales -/

/-- The run which is seen from label `coordinate` of base `a` at distance `r` exists,
and its continued increments lie in `V`. -/
def Seen (t : Fin d → ℤ) (a : Fin d) (coordinate : Fin 2) (past : Bool) (k : ℕ) (r : ℝ)
    (V : Set (ℕ → RawMove)) : Set HelperSample :=
  {x | ∃ q, chargeAt x t r a coordinate past k = some q ∧ q.run.increment q.tail ∈ V}

/-- The child which is reached. -/
def reached (T : SegmentTrace) (t : Fin d → ℤ) (a : Fin d) (coordinate : Fin 2) (past : Bool)
    (r : ℝ) : ℕ :=
  (T.aperture (T.label (t a).toNat coordinate) past
    (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊)).step

lemma charge_some {x : HelperSample} {t : Fin d → ℤ} {a : Fin d} {coordinate : Fin 2}
    {past : Bool} {k : ℕ} {r : ℝ} {q : Charge} (h : chargeAt x t r a coordinate past k = some q) :
    let u := reached x.trace t a coordinate past r
    u ≤ x.trace.steps.length ∧ scheduledRun x t u k = some q.run ∧ q.tail = (runTape x d u k).tail := by
  unfold chargeAt at h
  simp only [Option.bind_eq_bind] at h
  set A := x.trace.aperture (x.trace.label (t a).toNat coordinate) past
    (if past then (t a).toNat - ⌈r⌉₊ else (t a).toNat + ⌈r⌉₊) with hA
  intro u
  have hu : u = A.step := rfl
  rw [hu]
  split_ifs at h with h1
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨y,hy,q',hq',s,hs,h2⟩ := h
  split_ifs at h2 with h3
  obtain rfl := Option.some.inj h2
  exact ⟨slot_le hy, hq', rfl⟩

lemma seen_hits (z : FiniteBalancedSample) (t : Fin d → ℤ) (a : Fin d) (coordinate : Fin 2)
    (past : Bool) {k : ℕ} (hk : k < 2*d) (r : ℝ) {T : ℕ} (hT : T ≤ tapeLength z)
    {V : Set (ℕ → RawMove)} (hVd : Dep (Iio T) V) {ω : Tapes}
    (h : withTapes d z ω ∈ Seen t a coordinate past k r V) :
    let u := reached (balancedTrace z.code) t a coordinate past r
    u ≤ z.word.length ∧ ω ∈ Hits t u k V z := by
  obtain ⟨q,hq,hqV⟩ := h
  obtain ⟨h1,h2,h3⟩ := charge_some hq
  have hu : reached (balancedTrace z.code) t a coordinate past r ≤ z.word.length := by
    have := congrArg List.length (main_word z)
    rw [List.length_map] at this
    rw [← this]; exact h1
  refine ⟨hu,q.run,h2,(hVd _ _ fun i hi => ?_).mp hqV⟩
  rw [h3, trace_withTapes, tape_withTapes z ω hk hu]
  exact increment_eq _ _ (by have : i < T := hi; omega)

theorem levels_bound (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p)
    (t : Fin d → ℤ) (a : Fin d) (coordinate : Fin 2) (past : Bool) (k : Fin (2*d))
    {T : ℕ} (hT : T ≤ F14.segmentBudget p) (hbT : smallBudget p₀ ≤ T)
    {I : Type*} (S : Finset I) (r : I → ℝ) (V : I → Set (ℕ → RawMove)) (lo hi : I → ℕ)
    (hV : ∀ i ∈ S, MeasurableSet (V i)) (hVd : ∀ i ∈ S, Reads (lo i) (hi i) (V i))
    (hlo : ∀ i ∈ S, smallBudget p₀ ≤ lo i) (hhi : ∀ i ∈ S, hi i ≤ T)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Finset.Ico (lo i) (hi i)) (Finset.Ico (lo j) (hi j)))
    {β : ℝ≥0∞} (hβ : ∀ i ∈ S, raw (V i) ≤ β) :
    helperLaw d p {x | ∀ i ∈ S, x ∈ Seen t a coordinate past k (r i) (V i)} ≤
      ((C+1) * β) ^ S.card := by
  have hVT : ∀ i ∈ S, Reads (smallBudget p₀) T (V i) := fun i hiS => (hVd i hiS).mono
    (Ico_subset_Ico (hlo i hiS) (hhi i hiS))
  rw [helperLaw_apply]
  -- decompose according to the main word
  have hW : (univ : Set FiniteBalancedSample) = ⋃ w : F14.Word, {z | z.word = w} := by
    ext z; simp
  have hWm : ∀ w : F14.Word, MeasurableSet {z : FiniteBalancedSample | z.word = w} :=
    fun _ => .of_discrete
  have hWd : Pairwise (Function.onFun Disjoint fun w : F14.Word =>
      {z : FiniteBalancedSample | z.word = w}) := by
    intro w w' h
    rw [Function.onFun, Set.disjoint_left]
    exact fun z h1 h2 => h (h1.symm.trans h2)
  have hone : ∀ w : F14.Word, ∫⁻ z in {z | z.word = w}, tapeLaw (withTapes d z ⁻¹'
      {x | ∀ i ∈ S, x ∈ Seen t a coordinate past k (r i) (V i)}) ∂finiteBalancedLaw p ≤
      ((C+1) * β) ^ S.card * finiteBalancedLaw p {z | z.word = w} := by
    intro w
    by_cases hne : ∃ z₀ : FiniteBalancedSample, z₀.word = w ∧ z₀.1 = p
    swap
    · have h0 : finiteBalancedLaw p {z | z.word = w} = 0 := by
        refine measure_mono_null (fun z hz => ?_) (ae_iff.mp (finite_perimeter p))
        exact fun h => hne ⟨z,hz,h⟩
      rw [setLIntegral_measure_zero _ _ h0]
      exact zero_le
    obtain ⟨z₀,hw0,hp0⟩ := hne
    let u : I → ℕ := fun i => reached (balancedTrace z₀.code) t a coordinate past (r i)
    have hu : ∀ z : FiniteBalancedSample, z.word = w → z.1 = p → ∀ i,
        reached (balancedTrace z.code) t a coordinate past (r i) = u i := by
      intro z hz hzp i
      have hper : (balancedTrace z.code).perimeter = (balancedTrace z₀.code).perimeter := by
        rw [main_perimeter, main_perimeter, hzp, hp0]
      have hst : (balancedTrace z.code).steps.map Prod.fst =
          (balancedTrace z₀.code).steps.map Prod.fst := by
        rw [main_word, main_word, hz, hw0]
      simp only [u, reached, aperture_congr hper hst, (label_congr hper hst).2.2]
    let U := S.image u
    let W : ℕ → Set (ℕ → RawMove) := fun v => ⋂ i ∈ S.filter (fun i => u i = v), V i
    have hWV : ∀ v, MeasurableSet (W v) := fun v => Finset.measurableSet_biInter _ fun i hiS =>
      hV i (Finset.mem_filter.mp hiS).1
    have hWr : ∀ v, Reads (smallBudget p₀) T (W v) := fun v => Dep.biInter fun i hiS =>
      hVT i (Finset.mem_filter.mp (Finset.mem_coe.mp hiS)).1
    by_cases hUw : ∀ v ∈ U, v ≤ w.length
    swap
    · -- some label leads to no child
      push Not at hUw
      obtain ⟨v,hvU,hvw⟩ := hUw
      obtain ⟨i,hiS,rfl⟩ := Finset.mem_image.mp hvU
      rw [lintegral_congr_ae (g := fun _ => 0)]
      · simp
      · rw [Filter.EventuallyEq, ae_restrict_iff' (hWm w)]
        filter_upwards [finite_perimeter p] with z hz hzw
        have : withTapes d z ⁻¹' {x | ∀ i ∈ S, x ∈ Seen t a coordinate past k (r i) (V i)} = ∅ := by
          refine eq_empty_of_forall_notMem fun ω hω => ?_
          have h1 := (seen_hits z t a coordinate past k.2 (r i)
            ((hT.trans (hz ▸ tapeLength_le z))) (hVT i hiS).below (hω i hiS)).1
          rw [hu z hzw hz i, show z.word = w from hzw] at h1
          omega
        rw [this, measure_empty]
    refine (lintegral_mono_ae (g := fun z => ∏ v ∈ U, tapeLaw (Hits t v k (W v) z)) ?_).trans
      ((children_bound hF hp t k w hT hbT W hWV hWr U hUw).trans (mul_le_mul_left ?_ _))
    · rw [ae_restrict_iff' (hWm w)]
      filter_upwards [finite_perimeter p] with z hz hzw
      have hzw' : z.word = w := hzw
      rw [← block_prod _ U (fun v => blockSites d v k (S03.diskLoops z.disk.1) T)
        (fun v => Hits t v k (W v) z) (fun v _ v' _ h => blocks_disjoint k.2 h)
        (fun v hv => (hits_facts z t k.2 (hzw' ▸ hUw v hv) (hWr v).below).1)
        (fun v hv => (hits_facts z t k.2 (hzw' ▸ hUw v hv) (hWr v).below).2)]
      refine measure_mono fun ω hω => mem_iInter₂.mpr fun v hv => ?_
      have hsi : ∀ i ∈ S, ω ∈ Hits t (u i) k (V i) z := fun i hiS => by
        have := (seen_hits z t a coordinate past k.2 (r i)
          (hT.trans (hz ▸ tapeLength_le z)) (hVT i hiS).below (hω i hiS)).2
        rwa [hu z hzw' hz i] at this
      obtain ⟨i,hiS,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨q,hq,-⟩ := hsi i hiS
      refine ⟨q,hq,mem_iInter₂.mpr fun j hj => ?_⟩
      obtain ⟨hjS,hji⟩ := Finset.mem_filter.mp hj
      obtain ⟨q',hq',hqV⟩ := hsi j hjS
      rw [hji] at hq' hqV
      obtain rfl := Option.some.inj (hq.symm.trans hq')
      exact hqV
    · -- the raw probabilities multiply
      have h1 : ∀ v ∈ U, (C+1) * raw (W v) ≤ ∏ i ∈ S.filter (fun i => u i = v), ((C+1) * β) := by
        intro v hv
        obtain ⟨i,hiS,hiv⟩ := Finset.mem_image.mp hv
        have hcard : (S.filter (fun i => u i = v)).card ≠ 0 :=
          Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨hiS,hiv⟩)
        rw [Finset.prod_const, mul_pow]
        refine mul_le_mul' (le_self_pow₀ le_add_self hcard) ?_
        simp only [W]
        rw [block_prod rho _ (fun i => Finset.Ico (lo i) (hi i)) V
          (fun i h j h' => hdis i (Finset.mem_filter.mp h).1 j (Finset.mem_filter.mp h').1)
          (fun i h => hV i (Finset.mem_filter.mp h).1)
          (fun i h => by rw [Finset.coe_Ico]; exact hVd i (Finset.mem_filter.mp h).1)]
        exact Finset.prod_le_pow_card _ _ _ fun i h => hβ i (Finset.mem_filter.mp h).1
      refine (Finset.prod_le_prod' h1).trans (le_of_eq ?_)
      rw [Finset.prod_fiberwise_of_maps_to (fun i hiS => Finset.mem_image_of_mem u hiS),
        Finset.prod_const]
  rw [← setLIntegral_univ, hW, lintegral_iUnion hWm hWd]
  refine (ENNReal.tsum_le_tsum hone).trans ?_
  rw [ENNReal.tsum_mul_left, ← measure_iUnion hWd hWm, ← hW, measure_univ, mul_one]

end CriticalFK.P574
