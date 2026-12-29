import CriticalFK.P166TreeLaws

/-! **Finite discrete families are consistent**: one more request does not change the law of
the earlier ones, and the law does not depend on the fuel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

variable {k : ℕ}

/-- Number of requests which are present. -/
def discCount (r : Fin k → DiscreteRequest) : ℕ := (Finset.univ.filter fun i => r i ≠ none).card

lemma discCount_lt (r : Fin k → DiscreteRequest) : discCount r < k + 1 :=
  Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))

lemma childDisc_none {b : SideLengths} {w : PeelingSequence} {r : Fin k → DiscreteRequest}
    {l i : Fin k} (h : r i = none) : childDiscreteRequests b w r l i = none := by
  unfold childDiscreteRequests
  split_ifs
  · rw [h]; cases r l <;> rfl
  · rfl

lemma childDisc_self (b : SideLengths) (w : PeelingSequence) (r : Fin k → DiscreteRequest)
    (l : Fin k) : childDiscreteRequests b w r l l = none := by
  unfold childDiscreteRequests
  rcases r l with _ | a <;> simp

lemma childDisc_card {b : SideLengths} {w : PeelingSequence} {r : Fin k → DiscreteRequest}
    {l : Fin k} (hl : r l ≠ none) : discCount (childDiscreteRequests b w r l) < discCount r := by
  refine Finset.card_lt_card ⟨fun i hi => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h => hi (childDisc_none h)
  · have := h (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this (childDisc_self b w r l)

/-- **The fuel does not matter** once it exceeds the number of requests. -/
theorem fuel_stable (fuel : ℕ) : ∀ (b : SideLengths) (r : Fin k → DiscreteRequest),
    discCount r < fuel → targetTreeLaw (fuel + 1) b r = targetTreeLaw fuel b r := by
  induction fuel with
  | zero => intro b r h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro b r h
    rw [disc_succ (fuel + 1), disc_succ fuel]
    congr 1
    funext w
    congr 2
    funext l
    unfold discChild
    split_ifs with hl
    · refine ih _ _ (lt_of_lt_of_le (childDisc_card (r := r) (l := l) ?_) (Nat.lt_succ_iff.1 h))
      intro h0; rw [h0] at hl; simp [discreteForkKey] at hl
    · rfl

/-- The leader among the earlier requests. -/
lemma leader_castSucc (b : SideLengths) (w : PeelingSequence) (r : Fin (k + 1) → DiscreteRequest)
    (i : Fin k) : discreteLeader b w r i.castSucc =
      (discreteLeader b w (fun j : Fin k => r j.castSucc) i).castSucc := by
  unfold discreteLeader
  rw [List.finRange_succ_last, List.find?_append, List.find?_map]
  have hs : ((List.finRange k).find? ((fun x : Fin (k + 1) => decide (discreteForkKey b w (r x) =
      discreteForkKey b w (r i.castSucc))) ∘ Fin.castSucc)).isSome := by
    rw [List.find?_isSome]; exact ⟨i, List.mem_finRange i, by simp⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  have hx' : (List.finRange k).find? (fun j => decide (discreteForkKey b w (r j.castSucc) =
      discreteForkKey b w (r i.castSucc))) = some x := hx
  rw [hx, hx']
  rfl

/-- Restrict a family of children to the earlier leaders and the earlier requests. -/
def dropLast2 {E : Type} (c : Fin (k + 1) → Fin (k + 1) → E) : Fin k → Fin k → E :=
  fun l i => c l.castSucc i.castSucc
def dropLast {E : Type} (c : Fin (k + 1) → E) : Fin k → E := fun i => c i.castSucc

lemma measurable_dropLast {E : Type} [MeasurableSpace E] :
    Measurable (dropLast : (Fin (k + 1) → E) → Fin k → E) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma measurable_dropLast2 {E : Type} [MeasurableSpace E] :
    Measurable (dropLast2 : (Fin (k + 1) → Fin (k + 1) → E) → Fin k → Fin k → E) :=
  Measurable.of_eval fun l => Measurable.of_eval fun i =>
    (measurable_pi_apply i.castSucc).comp (measurable_pi_apply l.castSucc)

lemma pi_dropLast2 {E : Type} [MeasurableSpace E] (μ : Fin (k + 1) → Measure (Fin (k + 1) → E))
    [∀ l, IsProbabilityMeasure (μ l)] : (Measure.pi μ).map dropLast2 =
      Measure.pi fun l : Fin k => (μ l.castSucc).map dropLast := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_dropLast2 (.univ_pi hs)]
  let t : Fin (k + 1) → Set (Fin (k + 1) → E) :=
    Fin.lastCases univ fun l => dropLast ⁻¹' s l
  have e : dropLast2 ⁻¹' (univ.pi s) = univ.pi t := by
    ext c
    simp only [mem_preimage, mem_univ_pi, t]
    refine ⟨fun h l => ?_, fun h l => ?_⟩
    · refine Fin.lastCases ?_ (fun l => ?_) l
      · simp
      · simp only [Fin.lastCases_castSucc]; exact h l
    · have := h l.castSucc
      simp only [Fin.lastCases_castSucc] at this; exact this
  rw [e, Measure.pi_pi, Fin.prod_univ_castSucc]
  simp only [t, Fin.lastCases_last, Fin.lastCases_castSucc, measure_univ, mul_one]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Measure.map_apply measurable_dropLast (hs l)]

/-- **One request less.** -/
theorem tree_dropLast (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b)) (fuel : ℕ) :
    ∀ (b : SideLengths) (r : Fin (k + 1) → DiscreteRequest),
      (targetTreeLaw fuel b r).map dropLast = targetTreeLaw fuel b (dropLast r) := by
  induction fuel with
  | zero => intro b r; exact Measure.map_dirac' measurable_dropLast _
  | succ fuel ih =>
    intro b r
    have hd := hp b
    have hchild : ∀ (w : PeelingSequence) (l : Fin (k + 1)),
        IsProbabilityMeasure (discChild fuel b r l w) := fun w l => by
      unfold discChild
      split_ifs
      · exact disc_prob hp fuel _ _
      · infer_instance
    have hm : Measurable fun w => (Measure.pi fun l => discChild fuel b r l w).map
        fun c => discGlue b r (w, c) :=
      measurable_map_param (measurable_pi_param (fun l => measurable_discChild fuel b r l)
        fun w l => (hchild w l).measure_univ.le)
          (fun w => pi_mass fun l => (hchild w l).measure_univ.le) (measurable_discGlue b r)
    have hbind : ∀ (F : PeelingSequence → Measure (Fin (k + 1) → PeelingSequence)), Measurable F →
        ((peelingSequenceLaw b).bind F).map dropLast =
          (peelingSequenceLaw b).bind fun w => (F w).map dropLast := fun F hF => by
      have hF' : Measurable fun w => (F w).map (dropLast : (Fin (k + 1) → PeelingSequence) → _) :=
        (Measure.measurable_map _ measurable_dropLast).comp hF
      ext A hA
      rw [Measure.map_apply measurable_dropLast hA, Measure.bind_apply (measurable_dropLast hA)
        hF.aemeasurable, Measure.bind_apply hA hF'.aemeasurable]
      refine lintegral_congr fun w => ?_
      rw [Measure.map_apply measurable_dropLast hA]
    rw [disc_succ, disc_succ, hbind _ hm]
    congr 1
    funext w
    have hg : Measurable fun c : Fin (k + 1) → Fin (k + 1) → PeelingSequence =>
        discGlue b r (w, c) := (measurable_discGlue b r).comp measurable_prodMk_left
    have hg' : Measurable fun c : Fin k → Fin k → PeelingSequence =>
        discGlue b (dropLast r) (w, c) := (measurable_discGlue b (dropLast r)).comp measurable_prodMk_left
    have e : ∀ l : Fin k, (discChild fuel b r l.castSucc w).map dropLast =
        discChild fuel b (dropLast r) l w := fun l => by
      unfold discChild
      rw [leader_castSucc]
      change _ = if discreteLeader b w (fun j : Fin k => r j.castSucc) l = l ∧
        (discreteForkKey b w (r l.castSucc)).isSome then _ else _
      simp only [Fin.castSucc_inj]
      split_ifs
      · rw [ih]; rfl
      · exact Measure.map_dirac' measurable_dropLast _
    have := hchild w
    rw [Measure.map_map measurable_dropLast hg]
    simp only [← e]
    rw [← pi_dropLast2 (fun l => discChild fuel b r l w), Measure.map_map hg' measurable_dropLast2]
    congr 1
    funext c i
    change redirectBy b w (c (discreteLeader b w r i.castSucc) i.castSucc) (r i.castSucc) = _
    rw [leader_castSucc]; rfl

/-- **Consistency of the finite families.** -/
theorem route_consistent (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b)) (b : SideLengths)
    (r : Fin (k + 1) → DiscreteRequest) :
    (finiteRouteLaw b r).map dropLast = finiteRouteLaw b (dropLast r) := by
  unfold finiteRouteLaw
  rw [tree_dropLast hp, fuel_stable (k + 1) b _ (discCount_lt _)]

end CriticalFK.P166
