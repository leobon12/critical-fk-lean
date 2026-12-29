import CriticalFK.P1646Ring

/-! P2241, counting in the word of a ring: between two bases on one rim whose positions differ by at most n there are at most n (+ balance) outer bases. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2241
open I01

/-- Members of the word strictly between two members of a filtered word. -/
theorem between {N : ℕ} {A : Fin N → Prop} [DecidablePred A] {p p' : ℕ} {j j' : Fin N} (h : ((List.finRange N).filter fun i => A i)[p]? = some j)
    (h' : ((List.finRange N).filter fun i => A i)[p']? = some j') (hp : p ≤ p') :
    j ≤ j' ∧ ∀ (B : Fin N → Prop) [DecidablePred B], (∀ i, B i → A i ∧ j < i ∧ i < j') → ((List.finRange N).filter fun i => B i).length ≤ p' - p := by
  set I := (List.finRange N).filter fun i => A i with hI
  have hs : I.Pairwise (· < ·) := (List.pairwise_lt_finRange N).filter _
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨h1', h2'⟩ := List.getElem?_eq_some_iff.1 h'
  have mono : ∀ a b (ha : a < I.length) (hb : b < I.length), a < b → I[a] < I[b] := fun a b ha hb hab =>
    List.pairwise_iff_getElem.1 hs a b ha hb hab
  constructor
  · rcases hp.lt_or_eq with hlt | rfl
    · rw [← h2, ← h2']; exact (mono _ _ h1 h1' hlt).le
    · exact (Option.some.inj (h.symm.trans h')).le
  · intro B _ hB
    have e : ((List.finRange N).filter fun i => B i).length = (((List.finRange N).filter fun i => B i).toFinset).card :=
      (List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)).symm
    rw [e, ← Nat.card_Ico p p']
    refine (Finset.card_le_card (t := (Finset.Ico p p').image fun n => I[n]?.getD j) fun i hi => ?_).trans Finset.card_image_le
    have hi' : B i := by simpa using hi
    obtain ⟨hA, a1, a2⟩ := hB i hi'
    obtain ⟨n, hn, hni⟩ := List.getElem_of_mem (show i ∈ I from List.mem_filter.2 ⟨List.mem_finRange i, by simpa using hA⟩)
    refine Finset.mem_image.2 ⟨n, Finset.mem_Ico.2 ⟨?_, ?_⟩, by simp [List.getElem?_eq_getElem hn, hni]⟩
    · by_contra hc
      have := mono n p hn h1 (by omega)
      rw [hni, h2] at this; exact absurd this (lt_asymm a1)
    · by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with hlt | rfl
      · have := mono p' n h1' hn hlt
        rw [hni, h2'] at this; exact absurd this (lt_asymm a2)
      · rw [← hni, ← h2'] at a2; exact absurd a2 (lt_irrefl _)

variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {k l : ℕ} {f g : ℕ → ℕ}

/-- Number of all bases with base number in [lo,hi). -/
def total (r : RingPanel M) (lo hi : ℕ) : ℕ := ((List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi).length

/-- **Near on the rim is near in the base numbers.** -/
theorem base_near (H : P1646.Ring r false k l f g) (hk : 0 < k) {lo hi : ℕ} {o : Bool} {p p' : ℕ} {j j'} {d e : ℝ}
    (hj : ((List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.outerBase i = o)[p]? = some j)
    (hj' : ((List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.outerBase i = o)[p']? = some j')
    (hp : p ≤ p') (hd : (p' : ℝ) - p ≤ d) (he : 0 ≤ e)
    (hb : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ k → |(total r lo hi : ℝ) - 2 * ((hi : ℝ) - lo)| < e) :
    r.baseIndex j ≤ r.baseIndex j' ∧ (r.baseIndex j' : ℝ) - r.baseIndex j ≤ d + e + 1 := by
  obtain ⟨R, S, hR, -, hb1, hm, hlt, -, -⟩ := H.ex
  simp only [Bool.false_eq_true, ite_false] at hb1 hm
  obtain ⟨h1, h2⟩ := between hj hj' hp
  have hle := hm j j' h1
  refine ⟨hle, ?_⟩
  have hpp : (0 : ℝ) ≤ (p' : ℝ) - p := sub_nonneg.2 (by exact_mod_cast hp)
  rcases hle.lt_or_eq with hbl | hbe
  swap
  · rw [hbe]; linarith
  set b := r.baseIndex j with hbj
  set b' := r.baseIndex j' with hbj'
  have mj := (List.mem_filter.1 (List.mem_of_getElem? hj)).2
  have mj' := (List.mem_filter.1 (List.mem_of_getElem? hj')).2
  simp only [decide_eq_true_eq] at mj mj'
  -- all bases of the colour o between them lie between them on the rim
  have h3 := h2 (fun i => (b + 1 ≤ r.baseIndex i ∧ r.baseIndex i < b') ∧ r.outerBase i = o) fun i hi => by
    refine ⟨⟨by omega, by omega, hi.2⟩, ?_, ?_⟩
    · by_contra hc; have := hm i j (not_lt.1 hc); omega
    · by_contra hc; have := hm j' i (not_lt.1 hc); omega
  have hbk : b' ≤ k := (hlt j' hk).le
  -- there is one outer base for each number
  have h4 : ((List.finRange r.length).filter fun i => (b + 1 ≤ r.baseIndex i ∧ r.baseIndex i < b') ∧ r.outerBase i = true).length = b' - (b + 1) := by
    have := congrArg List.length (hR.interval (P := fun i => b + 1 ≤ r.baseIndex i ∧ r.baseIndex i < b') hbk fun i hi => by rw [hb1 i hi])
    simpa using this
  have h5 : total r (b + 1) b' = ((List.finRange r.length).filter fun i => (b + 1 ≤ r.baseIndex i ∧ r.baseIndex i < b') ∧ r.outerBase i = true).length +
      ((List.finRange r.length).filter fun i => (b + 1 ≤ r.baseIndex i ∧ r.baseIndex i < b') ∧ r.outerBase i = false).length := by
    unfold total
    generalize List.finRange r.length = L
    induction L with
    | nil => rfl
    | cons a L ih =>
      by_cases c : b + 1 ≤ r.baseIndex a ∧ r.baseIndex a < b' <;> cases c' : r.outerBase a <;>
        simp only [List.filter_cons, c, c', and_true, and_false, reduceCtorEq, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, List.length_cons] <;> omega
  have h6 := abs_lt.1 (hb (b + 1) b' hbl hbk)
  have c1 : ((b' - (b + 1) : ℕ) : ℝ) = (b' : ℝ) - b - 1 := by rw [Nat.cast_sub hbl]; push_cast; ring
  have c2 : ((p' - p : ℕ) : ℝ) = (p' : ℝ) - p := Nat.cast_sub hp
  have h3' : ((((List.finRange r.length).filter fun i => (b + 1 ≤ r.baseIndex i ∧ r.baseIndex i < b') ∧ r.outerBase i = o).length : ℕ) : ℝ) ≤ d := by
    refine le_trans ?_ hd; rw [← c2]; exact_mod_cast h3
  cases o
  · rw [h5, h4] at h6
    push_cast at h6
    rw [c1] at h6
    linarith [h6.1]
  · rw [h4, c1] at h3'
    linarith
end CriticalFK.P2241
