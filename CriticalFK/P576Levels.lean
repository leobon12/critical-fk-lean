import CriticalFK.P576Child

/-! Several scales at once for events which read all letters below their window. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

/-- Given any first `lo` letters the event has raw probability at most `β`. -/
def CondBound (lo : ℕ) (V : Set (ℕ → RawMove)) (β : ℝ≥0∞) : Prop :=
  ∀ b : List RawMove, b.length = lo → raw (splice b ⁻¹' V) ≤ β

lemma splice_append (b b' : List RawMove) (y : ℕ → RawMove) :
    splice b (splice b' y) = splice (b ++ b') y := by
  funext i
  unfold splice
  by_cases h : i < b.length
  · have h' : i < (b ++ b').length := by simp; omega
    simp only [h, h', dite_true, List.getElem_append_left]
  · by_cases h2 : i - b.length < b'.length
    · have h' : i < (b ++ b').length := by simp; omega
      simp only [h, h2, h', dite_true, dite_false]
      rw [List.getElem_append_right (not_lt.mp h)]
    · have h' : ¬ i < (b ++ b').length := by simp only [List.length_append]; omega
      simp only [h, h2, h', dite_false]
      congr 1; simp only [List.length_append]; omega

/-- The last window costs `β`, whatever the other events say. -/
lemma cond_prod {I : Type*} (S : Finset I) (V : I → Set (ℕ → RawMove)) (lo hi : I → ℕ)
    (hlh : ∀ i ∈ S, lo i < hi i)
    (hV : ∀ i ∈ S, MeasurableSet (V i)) (hVd : ∀ i ∈ S, Dep (Iio (hi i)) (V i))
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    {β : ℝ≥0∞} (hβ : ∀ i ∈ S, CondBound (lo i) (V i) β) (b : List RawMove)
    (hb : ∀ i ∈ S, b.length ≤ lo i) :
    raw (splice b ⁻¹' ⋂ i ∈ S, V i) ≤ β ^ S.card := by
  induction hn : S.card generalizing S with
  | zero => rw [pow_zero]; exact prob_le_one
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m,hm,hmax⟩ := S.exists_max_image lo hne
    set S' := S.erase m with hS'
    have hsub : ∀ i ∈ S', i ∈ S := fun i h => Finset.mem_of_mem_erase h
    set A := ⋂ i ∈ S', V i with hA
    have hSA : ⋂ i ∈ S, V i = V m ∩ A := by
      rw [hA, ← Finset.set_biInter_insert, hS', Finset.insert_erase hm]
    have hAm : MeasurableSet A := Finset.measurableSet_biInter _ fun i h => hV i (hsub i h)
    -- the other events are decided by the letters before `lo m`
    have hall : ∀ i ∈ S', hi i ≤ lo m := fun i h => by
      rcases hdis i (hsub i h) m hm (Finset.ne_of_mem_erase h) with h1 | h1
      · exact h1
      · have := hmax i (hsub i h); have := hlh m hm; omega
    have ih' : raw (splice b ⁻¹' A) ≤ β ^ n := ih S' (fun i h => hlh i (hsub i h)) (fun i h => hV i (hsub i h))
      (fun i h => hVd i (hsub i h)) (fun i h j h' => hdis i (hsub i h) j (hsub j h'))
      (fun i h => hβ i (hsub i h)) (fun i h => hb i (hsub i h))
      (by rw [hS', Finset.card_erase_of_mem hm, hn]; rfl)
    set T := S.sup hi ⊔ lo m
    have hT : ∀ i ∈ S, hi i ≤ T := fun i h => (Finset.le_sup h).trans le_sup_left
    set L := lo m - b.length with hL
    have hbm := hb m hm
    have hAd : Dep (Iio (lo m)) A := Dep.biInter fun i h => (hVd i (hsub i h)).mono
      (Iio_subset_Iio (hall i h))
    have hdep : ∀ {W : Set (ℕ → RawMove)} {t : ℕ}, Dep (Iio t) W →
        Dep (Iio t) (splice b ⁻¹' W) := fun h => splice_dep b h
    rw [hSA, fresh_raw L (measurable_splice b ((hV m hm).inter hAm))
      (hdep (((hVd m hm).mono (Iio_subset_Iio (hT m hm))).inter
        (hAd.mono (Iio_subset_Iio le_sup_right)))),
      pow_succ']
    refine le_trans ?_ (mul_le_mul_right ih' β)
    rw [fresh_raw L (measurable_splice b hAm) (hdep hAd), ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun b' => ?_
    have hlen : (b ++ List.ofFn b').length = lo m := by
      simp only [List.length_append, List.length_ofFn]; omega
    have hsp : ∀ W : Set (ℕ → RawMove), splice (List.ofFn b') ⁻¹' (splice b ⁻¹' W) =
        splice (b ++ List.ofFn b') ⁻¹' W := fun W => by
      ext y; simp only [mem_preimage, splice_append]
    rw [hsp, hsp, mul_left_comm]
    refine mul_le_mul_right ?_ _
    have hconst : ∀ y y' : ℕ → RawMove, splice (b ++ List.ofFn b') y ∈ A ↔
        splice (b ++ List.ofFn b') y' ∈ A := fun y y' => hAd _ _ fun i hi => by
      have hi' : i < (b ++ List.ofFn b').length := by rw [hlen]; exact hi
      simp only [splice, hi', dite_true]
    by_cases hy : ∃ y, splice (b ++ List.ofFn b') y ∈ A
    · obtain ⟨y,hy⟩ := hy
      have huniv : splice (b ++ List.ofFn b') ⁻¹' A = univ :=
        eq_univ_of_forall fun y' => (hconst y y').mp hy
      rw [preimage_inter, huniv, inter_univ, measure_univ, mul_one]
      exact hβ m hm _ hlen
    · have hemp : splice (b ++ List.ofFn b') ⁻¹' A = ∅ :=
        eq_empty_of_forall_notMem fun y hy' => hy ⟨y,hy'⟩
      rw [preimage_inter, hemp, inter_empty, measure_empty]
      exact zero_le

variable {C : ℝ≥0∞} {p₀ : ℕ} {d p : ℕ}

theorem levels_bound_adaptive (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p)
    (t : Fin d → ℤ) (a : Fin d) (coordinate : Fin 2) (past : Bool) (k : Fin (2*d))
    {T : ℕ} (hT : T ≤ F14.segmentBudget p) (hbT : smallBudget p₀ ≤ T)
    {I : Type*} (S : Finset I) (r : I → ℝ) (V : I → Set (ℕ → RawMove)) (lo hi : I → ℕ)
    (hlh : ∀ i ∈ S, lo i < hi i) (hV : ∀ i ∈ S, MeasurableSet (V i)) (hVd : ∀ i ∈ S, Dep (Iio (hi i)) (V i))
    (hlo : ∀ i ∈ S, smallBudget p₀ ≤ lo i) (hhi : ∀ i ∈ S, hi i ≤ T)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    {β : ℝ≥0∞} (hβ : ∀ i ∈ S, CondBound (lo i) (V i) β) :
    helperLaw d p {x | ∀ i ∈ S, x ∈ Seen t a coordinate past k (r i) (V i)} ≤
      ((C+1) * β) ^ S.card := by
  have hVT : ∀ i ∈ S, Dep (Iio T) (V i) := fun i hiS => (hVd i hiS).mono
    (Iio_subset_Iio (hhi i hiS))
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
    have hWr : ∀ v, Dep (Iio T) (W v) := fun v => Dep.biInter fun i hiS =>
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
            ((hT.trans (hz ▸ tapeLength_le z))) (hVT i hiS) (hω i hiS)).1
          rw [hu z hzw hz i, show z.word = w from hzw] at h1
          omega
        rw [this, measure_empty]
    have hWB : ∀ v, ∀ b : List RawMove, b.length ≤ smallBudget p₀ →
        raw (splice b ⁻¹' W v) ≤ β ^ (S.filter (fun i => u i = v)).card := fun v b hb =>
      cond_prod (S.filter (fun i => u i = v)) V lo hi
        (fun i hiS => hlh i (Finset.mem_filter.mp hiS).1)
        (fun i hiS => hV i (Finset.mem_filter.mp hiS).1)
        (fun i hiS => hVd i (Finset.mem_filter.mp hiS).1)
        (fun i hiS j hjS => hdis i (Finset.mem_filter.mp hiS).1 j (Finset.mem_filter.mp hjS).1)
        (fun i hiS => hβ i (Finset.mem_filter.mp hiS).1) b
        (fun i hiS => hb.trans (hlo i (Finset.mem_filter.mp hiS).1))
    refine (lintegral_mono_ae (g := fun z => ∏ v ∈ U, tapeLaw (Hits t v k (W v) z)) ?_).trans
      ((children_bound_adaptive hF hp t k w hT hbT W hWV hWr _ hWB U hUw).trans (mul_le_mul_left ?_ _))
    · rw [ae_restrict_iff' (hWm w)]
      filter_upwards [finite_perimeter p] with z hz hzw
      have hzw' : z.word = w := hzw
      rw [← block_prod _ U (fun v => blockSites d v k (S03.diskLoops z.disk.1) T)
        (fun v => Hits t v k (W v) z) (fun v _ v' _ h => blocks_disjoint k.2 h)
        (fun v hv => (hits_facts z t k.2 (hzw' ▸ hUw v hv) (hWr v)).1)
        (fun v hv => (hits_facts z t k.2 (hzw' ▸ hUw v hv) (hWr v)).2)]
      refine measure_mono fun ω hω => mem_iInter₂.mpr fun v hv => ?_
      have hsi : ∀ i ∈ S, ω ∈ Hits t (u i) k (V i) z := fun i hiS => by
        have := (seen_hits z t a coordinate past k.2 (r i)
          (hT.trans (hz ▸ tapeLength_le z)) (hVT i hiS) (hω i hiS)).2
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
      have h1 : ∀ v ∈ U, (C+1) * β ^ (S.filter (fun i => u i = v)).card ≤ ∏ i ∈ S.filter (fun i => u i = v), ((C+1) * β) := by
        intro v hv
        obtain ⟨i,hiS,hiv⟩ := Finset.mem_image.mp hv
        have hcard : (S.filter (fun i => u i = v)).card ≠ 0 :=
          Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨hiS,hiv⟩)
        rw [Finset.prod_const, mul_pow]
        exact mul_le_mul' (le_self_pow₀ le_add_self hcard) le_rfl
      refine (Finset.prod_le_prod h1).trans (le_of_eq ?_)
      rw [Finset.prod_fiberwise_of_maps_to (fun i hiS => Finset.mem_image_of_mem u hiS),
        Finset.prod_const]
  rw [← setLIntegral_univ, hW, lintegral_iUnion hWm hWd]
  refine (ENNReal.tsum_le_tsum hone).trans ?_
  rw [ENNReal.tsum_mul_left, ← measure_iUnion hWd hWm, ← hW, measure_univ, mul_one]

end CriticalFK.P576
