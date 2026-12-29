import CriticalFK.P487Reach
import CriticalFK.P187Words
import CriticalFK.P187Law
import CriticalFK.P187Same
import CriticalFK.P160Peeling
import CriticalFK.P165Coupling

/-! Bounds for bad events of one exploration with random split: sums over split and exposed word. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P487
open S08 S48 F14 P187

theorem law_spec (b : SideLengths) : IsPeelingSequenceLaw b (peelingSequenceLaw b) :=
  (P160.L5_10b_of P73.E3_3_of).2.2.1 b

theorem take_of_prefix {u w : List Step} (h : u <+: w) {i : ℕ} (hi : i < u.length) :
    w[i]? = u[i]? := by
  obtain ⟨v, rfl⟩ := h
  exact List.getElem?_append_left hi

/-- Masses of words none of which begins with another one. -/
theorem mass_sum (b : SideLengths) (U : Set (List Step))
    (hU : ∀ u ∈ U, ∀ v ∈ U, u <+: v → u = v) : ∑' u : U, peelWordMass b u.1 ≤ 1 := by
  have := P165.countable_step
  have h := law_spec b
  have := h.1
  let cyl : U → Set PeelingSequence := fun u => {w | ∀ i : Fin u.1.length, w i = some (u.1.get i)}
  have h1 : ∀ u : U, peelWordMass b u.1 = peelingSequenceLaw b (cyl u) := fun u => by
    rw [h.2.2, List.ofFn_get]
  have h2 : ∀ u, MeasurableSet (cyl u) := fun u => by
    have : cyl u = ⋂ i : Fin u.1.length, (fun w : PeelingSequence => w i) ⁻¹' {some (u.1.get i)} := by
      ext w; simp [cyl]
    rw [this]
    exact MeasurableSet.iInter fun i => measurable_pi_apply _ MeasurableSet.of_discrete
  have h3 : ∀ (u v : U) (w : PeelingSequence), w ∈ cyl u → w ∈ cyl v →
      u.1.length ≤ v.1.length → u = v := by
    intro u v w hu hv hl
    refine Subtype.ext (hU _ u.2 _ v.2 (List.prefix_iff_eq_take.2 (List.ext_getElem ?_ ?_)))
    · simp [hl]
    · intro i a1 a2
      rw [List.getElem_take]
      exact Option.some.inj ((hu ⟨i, a1⟩).symm.trans (hv ⟨i, a1.trans_le hl⟩))
  have h4 : Pairwise (Function.onFun Disjoint cyl) := by
    intro u v huv
    refine disjoint_left.2 fun w hu hv => huv ?_
    rcases le_total u.1.length v.1.length with hl | hl
    · exact h3 u v w hu hv hl
    · exact (h3 v u w hv hu hl).symm
  rw [tsum_congr h1, ← measure_iUnion h4 h2]
  exact prob_le_one

theorem run_isSome {D : Filling} {T : Piece D} {b : SideLengths} {w : List Step}
    {l : List (Piece D)} (h : Run D T b w l) : (runLengths b w).isSome := by
  induction h with
  | stop E b h => rfl
  | step T b c a w l C E hT hc hC h hr ih => simp only [runLengths, hc]; exact ih

theorem prefix_isSome {b : SideLengths} {u w : List Step} (h : u <+: w)
    (hw : (runLengths b w).isSome) : ∃ c, runLengths b u = some c := by
  obtain ⟨v, rfl⟩ := h
  rw [P160.run_append] at hw
  rcases h1 : runLengths b u with _ | c
  · rw [h1] at hw; simp at hw
  · exact ⟨c, rfl⟩

theorem law_fst (k : ℕ) (S : Set Filling) : finiteLaw k {x | x.1 ∈ S} = crit k S := by
  have : {x : FDisk | x.1 ∈ S} = S ×ˢ (univ : Set Tape) := by ext x; simp
  rw [this, finiteLaw, Measure.prod_prod, measure_univ, mul_one]; rfl

theorem crit_ne (k : ℕ) : crit k {T | T.1 ≠ k} = 0 := by
  rw [crit, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  convert measure_empty (μ := S03.criticalDisk k)
  ext D; simp

theorem size_ae (k : ℕ) : ∀ᵐ x ∂finiteLaw k, x.1.1 = k := by
  refine (law_fst k {T | T.1 ≠ k}).trans (crit_ne k)

/-- The sum over splits and words. -/
theorem bad_le {k : ℕ} (hk : 2 ≤ k) (U : SideLengths → Set (List Step))
    (G : List Step → Set Filling) (η : ℝ≥0∞)
    (h : ∀ b u c, b.perimeter = k → u ∈ U b → runLengths b u = some c →
      coins u * crit k (G u) ≤ peelWordMass b u * η) :
    finiteLaw k {x | ∃ b w l, Explores x b w l ∧ ∃ u ∈ U b, u <+: w ∧ x.1 ∈ G u} ≤
      ∑' b, splitLaw k {b} * ((∑' u : U b, peelWordMass b u.1) * η) := by
  have := P165.countable_step
  have := P165.countable_lengths
  let E : ∀ b, U b → Set FDisk := fun b u => {x | (b.perimeter = k ∧ ∃ c, runLengths b u.1 = some c) ∧
    x.1 ∈ G u.1 ∧ splitOf k (x.2 [] 0) = b ∧ FairWord x.2 u.1}
  have hE : ∀ b u, finiteLaw k (E b u) ≤ splitLaw k {b} * (peelWordMass b u.1 * η) := by
    intro b u
    by_cases h0 : b.perimeter = k ∧ ∃ c, runLengths b u.1 = some c
    · obtain ⟨h1, c, h2⟩ := h0
      refine (measure_mono fun x hx => hx.2).trans ((finite_law k b u.1 (G u.1)).trans ?_)
      exact mul_le_mul_right (h b u.1 c h1 u.2 h2) _
    · have : E b u = ∅ := eq_empty_of_forall_notMem fun x hx => h0 hx.1
      rw [this, measure_empty]; exact zero_le
  have hsub : {x : FDisk | ∃ b w l, Explores x b w l ∧ ∃ u ∈ U b, u <+: w ∧ x.1 ∈ G u} ⊆
      {x | x.1.1 ≠ k} ∪ ⋃ b, ⋃ u, E b u := by
    rintro x ⟨b, w, l, ⟨h1, h2, h3, h4, -⟩, u, hu, hw, hG⟩
    by_cases hx : x.1.1 = k
    · right
      rw [hx] at h2
      simp only [mem_iUnion]
      refine ⟨b, ⟨u, hu⟩, ⟨?_, prefix_isSome hw (run_isSome h3)⟩, hG, h2.symm, ?_⟩
      · rw [h2, splitOf_perimeter hk]
      · intro i s runs hi
        have hi' := (List.getElem?_eq_some_iff.1 hi).1
        exact h4 i s runs ((take_of_prefix hw hi').trans hi)
    · exact Or.inl hx
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [show finiteLaw k {x : FDisk | x.1.1 ≠ k} = 0 from size_ae k, zero_add]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun b => ?_)
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (hE b)).trans ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem split_sum (k : ℕ) (g : SideLengths → ℝ≥0∞) :
    ∑' b, splitLaw k {b} * g b = ∫⁻ u : unitInterval, g (splitOf k u) := by
  have := P165.countable_lengths
  rw [← lintegral_map (μ := (volume : Measure unitInterval)) Measurable.of_discrete
    (splitOf_measurable k), lintegral_countable']
  exact tsum_congr fun b => mul_comm _ _

theorem bad_le' {k : ℕ} (hk : 2 ≤ k) (U : Set (List Step))
    (hU : ∀ u ∈ U, ∀ v ∈ U, u <+: v → u = v)
    (G : List Step → Set Filling) (η : ℝ≥0∞)
    (h : ∀ b u c, b.perimeter = k → u ∈ U → runLengths b u = some c →
      coins u * crit k (G u) ≤ peelWordMass b u * η) :
    finiteLaw k {x | ∃ b w l, Explores x b w l ∧ ∃ u ∈ U, u <+: w ∧ x.1 ∈ G u} ≤ η := by
  refine (bad_le hk (fun _ => U) G η h).trans ?_
  rw [split_sum k fun b => (∑' u : U, peelWordMass b u.1) * η]
  refine (lintegral_mono fun u => mul_le_mul_left (mass_sum _ U hU) η).trans ?_
  simp

theorem crit_le {S : Set Filling} {A : ℝ} {η : ℝ≥0∞}
    (h : ∀ p : ℕ, A ≤ (p : ℝ) → crit p S ≤ η) (p : ℕ) :
    crit p {F | A ≤ (F.1 : ℝ) ∧ F ∈ S} ≤ η := by
  by_cases hp : A ≤ (p : ℝ)
  · exact (measure_mono fun F hF => hF.2).trans (h p hp)
  · refine (measure_mono (t := {T : Filling | T.1 ≠ p}) ?_).trans ((crit_ne p).le.trans zero_le)
    intro F hF h0
    exact hp (h0 ▸ hF.1)

/-- A survivor at a fixed time. -/
theorem np_le {k : ℕ} (hk : 2 ≤ k) (i : ℕ) {S : Set Filling} {A : ℝ} {η : ℝ≥0∞}
    (h : ∀ p : ℕ, A ≤ (p : ℝ) → crit p S ≤ η) :
    finiteLaw k {x | ∃ b w l, Explores x b w l ∧ i ≤ w.length ∧ ∃ F, Reach x.1 (w.take i) F ∧
      A ≤ (F.1 : ℝ) ∧ F ∈ S} ≤ η := by
  refine le_trans (measure_mono ?_) (bad_le' hk {u | u.length = i} (fun u hu v hv h => ?_)
    (fun u => {T | ∃ F ∈ {F : Filling | A ≤ (F.1 : ℝ) ∧ F ∈ S}, Reach T u F}) η ?_)
  · rintro x ⟨b, w, l, h1, h2, F, h3, h4, h5⟩
    exact ⟨b, w, l, h1, w.take i, by simp [h2], List.take_prefix _ _, F, ⟨h4, h5⟩, h3⟩
  · exact h.eq_of_length (hu.trans hv.symm)
  · rintro b u c rfl - hc
    refine (reach_law u hc _).trans ?_
    gcongr
    exact crit_le h _

/-- The first large detached disk in a time interval. -/
theorem dp_le {k : ℕ} (hk : 2 ≤ k) (k₁ k₂ : ℕ) {S : Set Filling} {A : ℝ} {η : ℝ≥0∞}
    (h : ∀ p : ℕ, A ≤ (p : ℝ) → crit p S ≤ η) :
    finiteLaw k {x | ∃ b w l, Explores x b w l ∧ ∃ i s j, w[i]? = some (.bridge s j) ∧
      FirstBig (asSequence w) k₁ k₂ A i ∧ ∃ F, Reach x.1 (w.take i) F ∧
      ∃ C E : Piece F, Attach F (.bridge s j) C E ∧ C.filling ∈ S} ≤ η := by
  let U : Set (List Step) := {u | ∃ u' s j, u = u' ++ [.bridge s j] ∧ A ≤ ((j : ℕ) : ℝ) ∧
    FirstBig (asSequence u) k₁ k₂ A u'.length}
  have hcong : ∀ {u w : List Step} {i : ℕ}, u <+: w → i < u.length →
      (FirstBig (asSequence u) k₁ k₂ A i ↔ FirstBig (asSequence w) k₁ k₂ A i) := by
    intro u w i h1 h2
    have e : ∀ m ≤ i, asSequence u m = asSequence w m := fun m hm =>
      (take_of_prefix h1 (hm.trans_lt h2)).symm
    unfold FirstBig Big
    rw [e i le_rfl]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact forall_congr' fun m => forall_congr' fun _ => forall_congr' fun h2 => by rw [e m h2.le]
  refine le_trans (measure_mono ?_) (bad_le' hk U ?_
    (fun u => {T | ∃ u' s j, u = u' ++ [.bridge s j] ∧ ∃ F, Reach T u' F ∧
      ∃ C E : Piece F, Attach F (.bridge s j) C E ∧ C.filling ∈ S}) η ?_)
  · rintro x ⟨b, w, l, h1, i, s, j, h2, h3, h4⟩
    have hi := (List.getElem?_eq_some_iff.1 h2).1
    have e : w.take (i + 1) = w.take i ++ [.bridge s j] := by
      rw [List.take_add_one, h2]; rfl
    have hl : (w.take i).length = i := by simp [hi.le]
    refine ⟨b, w, l, h1, w.take (i + 1), ⟨w.take i, s, j, e, ?_, ?_⟩, List.take_prefix _ _,
      w.take i, s, j, e, h4⟩
    · obtain ⟨s', j', h5, h6⟩ := h3.2.2.1
      have : some (Step.bridge s j) = some (Step.bridge s' j') := h2.symm.trans h5
      cases this; exact h6
    · rw [hl]; exact (hcong (List.take_prefix _ _) (by simp; omega)).2 h3
  · rintro u ⟨u', s, j, rfl, -, h1⟩ v ⟨v', s', j', rfl, -, h2⟩ huv
    refine huv.eq_of_length ?_
    have h3 := (hcong huv (by simp)).1 h1
    have : u'.length = v'.length := by
      rcases lt_trichotomy u'.length v'.length with h4 | h4 | h4
      · exact absurd h3.2.2.1 (h2.2.2.2 _ h3.1 h4)
      · exact h4
      · exact absurd h2.2.2.1 (h3.2.2.2 _ h2.1 h4)
    simp [this]
  · rintro b _ d rfl ⟨u, s, j, rfl, hj, -⟩ hd
    obtain ⟨c, hc⟩ := prefix_isSome (b := b) (List.prefix_append u [.bridge s j]) (by rw [hd]; rfl)
    have hd' : lengthStep c (.bridge s j) = some d := by
      rw [P160.run_append, hc] at hd
      simpa [runLengths] using hd
    refine le_trans ?_ ((detach_law hc hd' S).trans ?_)
    · refine mul_le_mul_right (measure_mono ?_) _
      rintro T ⟨u', s', j', e, h1⟩
      obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      obtain ⟨rfl, rfl⟩ : s = s' ∧ j = j' := by simpa using e'
      exact h1
    · gcongr
      exact h j hj

end CriticalFK.P487
