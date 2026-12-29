import CriticalFK.P587Transfer
import CriticalFK.P574Marginal

/-! The tests of several runs, given the main word: the runs are removed one by one, the last
one (largest child, then largest prescription) first. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P587
open I01 S08 P574

variable {d p : ℕ} {C : ℝ≥0∞} {p₀ : ℕ} {t : Fin d → ℤ}

def allSites (d : ℕ) (z : FiniteBalancedSample) : Finset Site :=
  Finset.range ((z.word.length+1)*(2*d)) ×ˢ ((Finset.univ : Finset Bool) ×ˢ
    Finset.range (S03.diskLoops z.disk.1 + tapeLength z))

lemma withTapes_congr (z : FiniteBalancedSample) {ω ω' : Tapes}
    (h : ∀ s ∈ allSites d z, ω s = ω' s) : withTapes d z ω = withTapes d z ω' := by
  have hs : ∀ (i : Fin ((z.word.length+1)*(2*d))) (b : Bool) (l : ℕ),
      l < S03.diskLoops z.disk.1 + tapeLength z → ω (i.val,b,l) = ω' (i.val,b,l) := fun i b l hl =>
    h _ (Finset.mem_product.2 ⟨Finset.mem_range.2 i.2, Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_range.2 hl⟩⟩)
  unfold withTapes
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  congr 1
  · exact congrArg List.ofFn (funext fun c => by rw [hs i false c (by omega)])
  · refine congrArg List.ofFn (funext fun l => ?_)
    unfold tailAt
    rw [hs i true l (by omega)]

lemma own_block {u k n T : ℕ} {s : Site} (h : s ∈ blockSites d u k n T) : s ∈ own d u k := by
  simp only [blockSites, startSites, coinSites, tailSites, Finset.mem_union,
    Finset.mem_product, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at h
  rcases h with ⟨⟨i,hi,he⟩,h2,-⟩ | ⟨he,h2,-⟩
  · exact Or.inl ⟨h2,i,by omega,he.symm⟩
  · exact Or.inr ⟨h2,he⟩

/-- For one main sample the run `(u,k)` is independent of an event which does not read its own
coordinates. -/
lemma run_independent (z z₁ : FiniteBalancedSample) (ω₁ : Tapes) {u k : ℕ} (hk : k < 2*d)
    (hu : u ≤ z.word.length) (η : S20.HelperHistory) (S : Set (List RawMove))
    (G : Set HelperSample) :
    tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η ∧
        helperAugmentedWord (withTapes d z ω) t u k ∈ S} ∩
        {ω | withTapes d z₁ (mix d u k ω₁ ω) ∈ G}) =
      tapeLaw {ω | helperHistory (withTapes d z ω) t u k = η ∧
        helperAugmentedWord (withTapes d z ω) t u k ∈ S} *
      tapeLaw {ω | withTapes d z₁ (mix d u k ω₁ ω) ∈ G} := by
  have h1 := discrete_dep (I := blockSites d u k (S03.diskLoops z.disk.1) (tapeLength z))
    (n := S03.diskLoops z.disk.1 + tapeLength z) (fun s hs => by
      simp only [blockSites, startSites, coinSites, tailSites, Finset.mem_union,
        Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hs
      omega)
    (fun ω => helperHistory (withTapes d z ω) t u k = η ∧
        helperAugmentedWord (withTapes d z ω) t u k ∈ S) (fun ω ω' h => ?_) True
  · have h2 := discrete_dep (I := (allSites d z₁).filter (· ∉ own d u k))
      (n := S03.diskLoops z₁.disk.1 + tapeLength z₁) (fun s hs => by
        have := (Finset.mem_filter.1 hs).1
        exact Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_product.1 this).2).2)
      (fun ω => withTapes d z₁ (mix d u k ω₁ ω) ∈ G) (fun ω ω' h => ?_) True
    · simp only [eq_iff_iff, iff_true] at h1 h2
      refine block_mul _ ?_ h1.1 h2.1 h1.2 h2.2
      rw [Finset.disjoint_left]
      exact fun s hs hs' => (Finset.mem_filter.1 hs').2 (own_block hs)
    · rw [withTapes_congr z₁ fun s hs => ?_]
      unfold mix
      split_ifs with hc
      · rfl
      · exact h s (Finset.mem_filter.2 ⟨hs,hc⟩)
  · have h2 := history_congr z t hk hu (ω := ω) (ω' := ω') fun i hi c hc =>
      h _ (Finset.mem_union_left _ (mem_startSites hi hc))
    have h3 : (runTape (withTapes d z ω) d u k).tail = (runTape (withTapes d z ω') d u k).tail := by
      rw [tape_withTapes z ω hk hu, tape_withTapes z ω' hk hu]
      refine congrArg List.ofFn (funext fun l => ?_)
      unfold tailAt
      rw [h _ (Finset.mem_union_right _ (mem_tailSites l.2))]
    simp only [h2.1, helperAugmentedWord, h2.2, h3]

lemma history_split (μ : Measure HelperSample) (u k : ℕ) (A : Set HelperSample) :
    μ A = ∑' η, μ (A ∩ {x | helperHistory x t u k = η}) := by
  rw [← measure_iUnion ?_ fun _ => .of_discrete]
  · congr 1
    ext x
    simp
  · intro η η' h
    rw [Function.onFun, Set.disjoint_left]
    exact fun x h1 h2 => h (h1.2.symm.trans h2.2)

/-- The last run is removed. -/
theorem remove_last (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p)
    (t : Fin d → ℤ) (w : F14.Word) {u k : ℕ} (hk : k < 2*d) (hu : u ≤ w.length)
    {T G : Set HelperSample} {β : ℝ≥0∞}
    (hG : ∀ (z z₁ : FiniteBalancedSample) (ω ω₁ : Tapes), z.1 = p → z₁.1 = p → z.word = w →
      z₁.word = w → helperHistory (withTapes d z ω) t u k = helperHistory (withTapes d z₁ ω₁) t u k →
      (withTapes d z ω ∈ G ↔ withTapes d z₁ (mix d u k ω₁ ω) ∈ G))
    (hT : ∀ x₀ ∈ T, x₀.main.1 = p → x₀.main.word = w →
      (helperHistory x₀ t u k).available = true ∧ p₀ ≤ (helperHistory x₀ t u k).startingPerimeter ∧
      rawWordLaw S03.cStar S03.f S03.gTilde
        (F14.segmentBudget (helperHistory x₀ t u k).startingPerimeter)
        {b | ∃ x ∈ T, x.main.1 = p ∧ x.main.word = w ∧
          helperHistory x t u k = helperHistory x₀ t u k ∧
          helperAugmentedWord x t u k = List.ofFn b} ≤ β) :
    helperLaw d p {x | x.main.word = w ∧ x ∈ G ∧ x ∈ T} ≤
      C * β * helperLaw d p {x | x.main.word = w ∧ x ∈ G} := by
  rw [history_split (t := t) _ u k, history_split (t := t) _ u k {x | x.main.word = w ∧ x ∈ G},
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun η => ?_
  by_cases he : ∃ (z₁ : FiniteBalancedSample) (ω₁ : Tapes), z₁.1 = p ∧ z₁.word = w ∧
      helperHistory (withTapes d z₁ ω₁) t u k = η ∧ withTapes d z₁ ω₁ ∈ T
  swap
  · rw [helperLaw_apply]
    refine le_of_eq_of_le ?_ zero_le
    rw [lintegral_eq_zero_iff (measurable_of_countable _)]
    filter_upwards [finite_perimeter p] with z hz
    have : withTapes d z ⁻¹' ({x | x.main.word = w ∧ x ∈ G ∧ x ∈ T} ∩
        {x | helperHistory x t u k = η}) = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => he ⟨z,ω,hz,hω.1.1,hω.2,hω.1.2.2⟩
    rw [this, measure_empty]; rfl
  obtain ⟨z₁,ω₁,hz₁,hw₁,hη,hx₁⟩ := he
  obtain ⟨ha,hq,hβ⟩ := hT _ hx₁ hz₁ hw₁
  rw [hη] at ha hq hβ
  set S : Set (List RawMove) := {l | ∃ x ∈ T, x.main.1 = p ∧ x.main.word = w ∧
    helperHistory x t u k = η ∧ helperAugmentedWord x t u k = l} with hS
  set G' : Set Tapes := {ω | withTapes d z₁ (mix d u k ω₁ ω) ∈ G} with hG'
  have hword : ∀ {z : FiniteBalancedSample} {ω : Tapes},
      helperHistory (withTapes d z ω) t u k = η → z.word = w := by
    intro z ω h
    rw [← hist_word z t u k ω, h, ← hη, hist_word, hw₁]
  have hind : ∀ (z : FiniteBalancedSample) (S' : Set (List RawMove)),
      tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η ∧
        helperAugmentedWord (withTapes d z ω) t u k ∈ S'} ∩ G') =
      tapeLaw {ω | helperHistory (withTapes d z ω) t u k = η ∧
        helperAugmentedWord (withTapes d z ω) t u k ∈ S'} * tapeLaw G' := by
    intro z S'
    by_cases hz : z.word = w
    · exact run_independent z z₁ ω₁ hk (hz ▸ hu) η S' G
    · have : {ω | helperHistory (withTapes d z ω) t u k = η ∧
          helperAugmentedWord (withTapes d z ω) t u k ∈ S'} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => hz (hword hω.1)
      rw [this, empty_inter, measure_empty, zero_mul]
  have hm : ∀ S' : Set (List RawMove), ∫⁻ z, tapeLaw ({ω |
        helperHistory (withTapes d z ω) t u k = η ∧
        helperAugmentedWord (withTapes d z ω) t u k ∈ S'} ∩ G') ∂finiteBalancedLaw p =
      helperLaw d p {x | helperHistory x t u k = η ∧ helperAugmentedWord x t u k ∈ S'} *
        tapeLaw G' := by
    intro S'
    rw [helperLaw_apply, ← lintegral_mul_const _ (measurable_of_countable _)]
    exact lintegral_congr fun z => hind z S'
  have h1 : helperLaw d p ({x | x.main.word = w ∧ x ∈ G ∧ x ∈ T} ∩
      {x | helperHistory x t u k = η}) ≤ ∫⁻ z, tapeLaw ({ω |
        helperHistory (withTapes d z ω) t u k = η ∧
        helperAugmentedWord (withTapes d z ω) t u k ∈ S} ∩ G') ∂finiteBalancedLaw p := by
    rw [helperLaw_apply]
    refine lintegral_mono_ae ?_
    filter_upwards [finite_perimeter p] with z hz
    refine measure_mono fun ω hω => ?_
    obtain ⟨⟨hw,hg,ht⟩,hh⟩ := hω
    exact ⟨⟨hh,_,ht,hz,hw,hh,rfl⟩,(hG z z₁ ω ω₁ hz hz₁ hw hw₁ (hh.trans hη.symm)).1 hg⟩
  have h2 : ∫⁻ z, tapeLaw ({ω | helperHistory (withTapes d z ω) t u k = η ∧
        helperAugmentedWord (withTapes d z ω) t u k ∈ (univ : Set (List RawMove))} ∩ G')
          ∂finiteBalancedLaw p ≤
      helperLaw d p ({x | x.main.word = w ∧ x ∈ G} ∩ {x | helperHistory x t u k = η}) := by
    rw [helperLaw_apply]
    refine lintegral_mono_ae ?_
    filter_upwards [finite_perimeter p] with z hz
    refine measure_mono fun ω hω => ?_
    obtain ⟨⟨hh,-⟩,hg⟩ := hω
    exact ⟨⟨hword hh,(hG z z₁ ω ω₁ hz hz₁ (hword hh) hw₁ (hh.trans hη.symm)).2 hg⟩,hh⟩
  rw [hm] at h1 h2
  simp only [mem_univ, and_true] at h2
  have h3 := aug_bound hF hp t u ⟨k,hk⟩ ha hq S
  calc _ ≤ _ := h1
    _ ≤ C * (β * helperLaw d p {x | helperHistory x t u k = η}) * tapeLaw G' := by
        refine mul_le_mul_left (h3.trans (mul_le_mul_right (mul_le_mul_left ?_ _) _)) _
        exact hβ
    _ = C * β * (helperLaw d p {x | helperHistory x t u k = η} * tapeLaw G') := by ring
    _ ≤ _ := mul_le_mul_right h2 _

/-- Several runs. Run number `n` is prescription `n % 2d` in child `n / 2d`. -/
theorem product_bound (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)] (hp : 0 < p)
    (hd : 0 < d) (t : Fin d → ℤ) (w : F14.Word) (T : ℕ → Set HelperSample) (β : ℕ → ℝ≥0∞)
    (I : Finset ℕ) :
    (∀ n ∈ I, n < (w.length+1)*(2*d)) →
    (∀ n ∈ I, Shared (T n) t w p (n/(2*d)) (n%(2*d))) →
    (∀ n ∈ I, ∀ x₀ ∈ T n, x₀.main.1 = p → x₀.main.word = w →
      (helperHistory x₀ t (n/(2*d)) (n%(2*d))).available = true ∧
      p₀ ≤ (helperHistory x₀ t (n/(2*d)) (n%(2*d))).startingPerimeter ∧
      rawWordLaw S03.cStar S03.f S03.gTilde
        (F14.segmentBudget (helperHistory x₀ t (n/(2*d)) (n%(2*d))).startingPerimeter)
        {b | ∃ x ∈ T n, x.main.1 = p ∧ x.main.word = w ∧
          helperHistory x t (n/(2*d)) (n%(2*d)) = helperHistory x₀ t (n/(2*d)) (n%(2*d)) ∧
          helperAugmentedWord x t (n/(2*d)) (n%(2*d)) = List.ofFn b} ≤ β n) →
    helperLaw d p {x | x.main.word = w ∧ ∀ n ∈ I, x ∈ T n} ≤
      (∏ n ∈ I, (C * β n)) * helperLaw d p {x | x.main.word = w} := by
  induction I using Finset.induction_on_max with
  | empty => intro _ _ _; simp
  | insert m I hm ih =>
    intro h1 h2 h3
    have hmI : m ∉ I := fun h => lt_irrefl _ (hm m h)
    have ih' := ih (fun n hn => h1 n (Finset.mem_insert_of_mem hn))
      (fun n hn => h2 n (Finset.mem_insert_of_mem hn))
      (fun n hn => h3 n (Finset.mem_insert_of_mem hn))
    have h2d : 0 < 2*d := by omega
    have hle : ∀ n < (w.length+1)*(2*d), n/(2*d) ≤ w.length := fun n hn =>
      Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2d).2 hn)
    have hmw := h1 m (Finset.mem_insert_self _ _)
    have h4 := remove_last hF hp t w (u := m/(2*d)) (k := m%(2*d)) (Nat.mod_lt _ h2d) (hle m hmw)
      (T := T m) (G := {x | ∀ n ∈ I, x ∈ T n}) (β := β m) (fun z z₁ ω ω₁ hz hz₁ hw hw₁ hH => by
        refine forall₂_congr fun n hn => ?_
        refine transfer (h2 n (Finset.mem_insert_of_mem hn)) hz hz₁ hw hw₁ (Nat.mod_lt _ h2d)
          (Nat.mod_lt _ h2d) (hle m hmw) (hle n (h1 n (Finset.mem_insert_of_mem hn))) ?_ hH
        rw [Nat.div_add_mod', Nat.div_add_mod']
        exact hm n hn) (h3 m (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert hmI, mul_assoc]
    refine le_trans (le_trans (measure_mono fun x hx => ?_) h4) (mul_le_mul_right ih' _)
    exact ⟨hx.1, fun n hn => hx.2 n (Finset.mem_insert_of_mem hn),
      hx.2 m (Finset.mem_insert_self _ _)⟩

end CriticalFK.P587
