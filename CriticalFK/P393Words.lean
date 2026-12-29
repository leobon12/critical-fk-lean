import CriticalFK.P33Ends

/-! Words which stay in a box: concatenation, the exit bound for a bridge of
two halves, and the lower bound by a sum over intermediate end points. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P393
open CriticalFK.P33

variable {w : ℤ → ℝ}

/-- Words with displacement `z` all of whose prefixes stay in the box of radius `K`. -/
def stay (n : ℕ) (K : ℝ) (z : S12.IntegerEndpoint) : Set (Fin n → S08.RawMove) :=
  {v | S12.integerEndpoint v = z ∧ ∀ j ≤ n, ‖S08.wordVector v j‖ ≤ K}

/-- Words which leave the box of radius `K`. -/
def leave (n : ℕ) (K : ℝ) : Set (Fin n → S08.RawMove) :=
  {v | ∃ j ≤ n, K < ‖S08.wordVector v j‖}

def realEnd (z : S12.IntegerEndpoint) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

lemma realEnd_add (y z : S12.IntegerEndpoint) : realEnd (y + z) = realEnd y + realEnd z := by
  unfold realEnd; ext <;> simp

lemma vector_append_left {m r : ℕ} (u : Fin m → S08.RawMove) (v : Fin r → S08.RawMove)
    {j : ℕ} (hj : j ≤ m) : S08.wordVector (Fin.append u v) j = S08.wordVector u j := by
  unfold S08.wordVector
  rw [Fin.sum_univ_add]
  have : ∀ i : Fin r, ¬ (m + (i : ℕ) < j) := fun i => by omega
  simp [this]

lemma vector_append_right {m r : ℕ} (u : Fin m → S08.RawMove) (v : Fin r → S08.RawMove)
    (i : ℕ) : S08.wordVector (Fin.append u v) (m + i) =
      realEnd (S12.integerEndpoint u) + S08.wordVector v i := by
  have e : S08.wordVector u m = realEnd (S12.integerEndpoint u) := wordVector_end u
  rw [← e]
  unfold S08.wordVector
  rw [Fin.sum_univ_add]
  have : ∀ k : Fin m, (k : ℕ) < m + i := fun k => by omega
  simp [this]

lemma word_append_apply (h : LogTail w) (m r : ℕ) (A : Set (Fin (m + r) → S08.RawMove)) :
    wordLaw w (m + r) A =
      ((wordLaw w m).prod (wordLaw w r)) {p | Fin.append p.1 p.2 ∈ A} := by
  rw [← word_append h, Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
  rfl

lemma prod_left_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] {A : Set α} (hA : MeasurableSet A)
    {D : Set (α × β)} (hD : MeasurableSet D) {M : ℝ≥0∞} (h1 : ∀ p ∈ D, p.1 ∈ A)
    (h2 : ∀ x, ν (Prod.mk x ⁻¹' D) ≤ M) : (μ.prod ν) D ≤ μ A * M := by
  rw [Measure.prod_apply hD]
  calc _ ≤ ∫⁻ x, A.indicator (fun _ => M) x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ A
        · simpa [hx] using h2 x
        · have : Prod.mk x ⁻¹' D = ∅ := by
            ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
            exact fun hy => hx (h1 _ hy)
          simp [this]
    _ = _ := by rw [lintegral_indicator_const hA, mul_comm]

/-- A word with a displacement in the small box leaves the large box only if
one of its two halves does; the other half pays for the displacement. -/
lemma leave_bridge_le (h : LogTail w) {m r : ℕ} {K : ℝ} {z : S12.IntegerEndpoint}
    (hz : ‖realEnd z‖ ≤ K / 3) {M : ℝ≥0∞}
    (hm : ∀ y, wordLaw w m {v | S12.integerEndpoint v = y} ≤ M)
    (hr : ∀ y, wordLaw w r {v | S12.integerEndpoint v = y} ≤ M) :
    wordLaw w (m + r) ({v | S12.integerEndpoint v = z} ∩ leave (m + r) K) ≤
      wordLaw w m (leave m (K / 3)) * M + wordLaw w r (leave r (K / 3)) * M := by
  have := h.isProbabilityMeasure_word m
  have := h.isProbabilityMeasure_word r
  have hK : 0 ≤ K := by have := norm_nonneg (realEnd z); linarith
  let D₁ : Set ((Fin m → S08.RawMove) × (Fin r → S08.RawMove)) :=
    {p | p.1 ∈ leave m (K / 3) ∧ S12.integerEndpoint p.1 + S12.integerEndpoint p.2 = z}
  let D₂ : Set ((Fin m → S08.RawMove) × (Fin r → S08.RawMove)) :=
    {p | p.2 ∈ leave r (K / 3) ∧ S12.integerEndpoint p.1 + S12.integerEndpoint p.2 = z}
  have hsub : {p : (Fin m → S08.RawMove) × (Fin r → S08.RawMove) |
      Fin.append p.1 p.2 ∈ {v | S12.integerEndpoint v = z} ∩ leave (m + r) K} ⊆ D₁ ∪ D₂ := by
    rintro ⟨u, v⟩ ⟨he, j, hj, hl⟩
    rw [mem_ofPred_eq, endpoint_append] at he
    dsimp only at hl
    by_cases hjm : j ≤ m
    · rw [vector_append_left u v hjm] at hl
      exact Or.inl ⟨⟨j, hjm, by linarith⟩, he⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 hjm).le
      rw [vector_append_right] at hl
      refine Or.inr ⟨?_, he⟩
      by_contra hc
      have hc' : ∀ j ≤ r, ‖S08.wordVector v j‖ ≤ K / 3 := fun j hj => by
        by_contra h'; exact hc ⟨j, hj, not_le.1 h'⟩
      have e1 := hc' i (by omega)
      have e2 := hc' r le_rfl
      rw [wordVector_end] at e2
      change ‖realEnd (S12.integerEndpoint v)‖ ≤ _ at e2
      have e3 : realEnd (S12.integerEndpoint u) = realEnd z - realEnd (S12.integerEndpoint v) := by
        rw [← he, realEnd_add]; abel
      rw [e3] at hl
      have := norm_add_le (realEnd z - realEnd (S12.integerEndpoint v)) (S08.wordVector v i)
      have := norm_sub_le (realEnd z) (realEnd (S12.integerEndpoint v))
      linarith
  rw [word_append_apply h]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · refine prod_left_le _ _ (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
      (fun p hp => hp.1) fun u => (measure_mono ?_).trans (hr (z - S12.integerEndpoint u))
    intro v hv
    exact eq_sub_of_add_eq' hv.2
  · rw [← Measure.prod_swap, Measure.map_apply measurable_swap (Set.to_countable _).measurableSet]
    refine prod_left_le _ _ (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
      (fun p hp => hp.1) fun v => (measure_mono ?_).trans (hm (z - S12.integerEndpoint v))
    intro u hu
    exact eq_sub_of_add_eq hu.2

/-- Concatenation through the intermediate end points of a finite set. -/
lemma stay_append_ge (h : LogTail w) {m r : ℕ} {K L K' B : ℝ} (S : Finset S12.IntegerEndpoint)
    (hS : ∀ y ∈ S, ‖realEnd y‖ ≤ B) (hK : K ≤ K') (hL : B + L ≤ K') (z : S12.IntegerEndpoint) :
    ∑ y ∈ S, wordLaw w m (stay m K y) * wordLaw w r (stay r L (z - y)) ≤
      wordLaw w (m + r) (stay (m + r) K' z) := by
  have := h.isProbabilityMeasure_word m
  have := h.isProbabilityMeasure_word r
  rw [word_append_apply h]
  simp_rw [← Measure.prod_prod]
  rw [← measure_biUnion_finset]
  · refine measure_mono ?_
    intro p hp
    simp only [mem_iUnion, exists_prop] at hp
    obtain ⟨y, hy, ⟨e1, s1⟩, e2, s2⟩ := hp
    refine ⟨?_, fun j hj => ?_⟩
    · rw [endpoint_append, e1, e2]; abel
    · by_cases hjm : j ≤ m
      · rw [vector_append_left _ _ hjm]; exact (s1 j hjm).trans hK
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 hjm).le
        rw [vector_append_right, e1]
        exact (norm_add_le _ _).trans ((add_le_add (hS y hy) (s2 i (by omega))).trans hL)
  · intro y _ y' _ hne
    refine Set.disjoint_left.2 fun p hp hp' => hne ?_
    exact hp.1.1.symm.trans hp'.1.1
  · exact fun _ _ => (Set.to_countable _).measurableSet

end CriticalFK.P393
