import CriticalFK.P487Events
import CriticalFK.P264
import CriticalFK.P480Run

/-! P910: the bad events of Lemma 5.14 for a FIXED split, uniformly over the splits away from the corners. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P910
open S08 S48 F14 P187 P165 P487

open S48 in
/-- The conditions of the bad events of Lemma 5.14 (`P487.bad`) on disk (rooted at the source), split and word. -/
def core (k : ℕ) : P487.Idx → Set (S08.Filling × S08.SideLengths × List F14.Step)
  | .inl (q, A, ε) => {y | (0 < A ∧ 0 < ε) ∧ P165.count k (P187.rt q) ≤ y.2.2.length ∧
      ∃ F, P487.Reach y.1 (y.2.2.take (P165.count k (P187.rt q))) F ∧ (A * k : ℝ) ≤ (F.1 : ℝ) ∧ F ∈ P487.pinched ε}
  | .inr (.inl (q₁, q₂, A, ε)) => {y | (0 < A ∧ 0 < ε) ∧ ∃ i s j, y.2.2[i]? = some (.bridge s j) ∧
      P187.FirstBig (asSequence y.2.2) (P165.count k (P187.rt q₁)) (P165.count k (P187.rt q₂)) (A * k : ℝ) i ∧
      ∃ F, P487.Reach y.1 (y.2.2.take i) F ∧ ∃ C E : Piece F, Attach F (.bridge s j) C E ∧ C.filling ∈ P487.pinched ε}
  | .inr (.inr (h, c, M, ε)) => {y | (0 < h ∧ 0 < c ∧ c < M ∧ 0 < ε) ∧
      ∃ u ∈ P487.moveSet (P487.longSet (P187.rt h) c M ε k y.2.1), u <+: y.2.2 ∧ ∃ F, P487.Reach y.1 u F}

theorem bad_core {k : ℕ} {κ : Idx} {x : FDisk} (h : x ∈ bad k κ) :
    ∃ b w l, Explores x b w l ∧ (x.1, b, w) ∈ core k κ := by
  rcases κ with ⟨q, A, ε⟩ | ⟨q₁, q₂, A, ε⟩ | ⟨h', c, M, ε⟩
  all_goals
    obtain ⟨h0, b, w, l, h1, h2⟩ := h
    exact ⟨b, w, l, h1, h0, h2⟩

theorem not_bad {k : ℕ} {κ : Idx} {x : FDisk} {b w l} (h : Explores x b w l) (hc : (x.1, b, w) ∉ core k κ) : x ∉ bad k κ := by
  intro hb
  obtain ⟨b', w', l', h1, h2⟩ := bad_core hb
  obtain ⟨rfl, rfl, -⟩ := P480.explores_unique h h1
  exact hc h2

/-- `P487.bad_le` for one split. -/
theorem fix_le {k : ℕ} (hk : 2 ≤ k) {b : SideLengths} (U : Set (List Step)) (G : List Step → Set Filling) (η : ℝ≥0∞)
    (h : ∀ u c, u ∈ U → runLengths b u = some c → b.perimeter = k → coins u * crit k (G u) ≤ peelWordMass b u * η) :
    finiteLaw k {x | ∃ w l, Explores x b w l ∧ ∃ u ∈ U, u <+: w ∧ x.1 ∈ G u} ≤
      splitLaw k {b} * ((∑' u : U, peelWordMass b u.1) * η) := by
  refine (measure_mono ?_).trans ((bad_le hk (fun b' => {u | b' = b ∧ u ∈ U}) G η ?_).trans (le_of_eq ?_))
  · rintro x ⟨w, l, h1, u, hu, h2⟩
    exact ⟨b, w, l, h1, u, ⟨rfl, hu⟩, h2⟩
  · rintro b' u c hb ⟨rfl, hu⟩ hc
    exact h u c hu hc hb
  · rw [tsum_eq_single b]
    · have e : {u | b = b ∧ u ∈ U} = U := by ext; simp
      rw [e]
    · intro b' hb'
      have e : {u : List Step | b' = b ∧ u ∈ U} = ∅ := by ext; simp [hb']
      rw [e]; simp

theorem fix_le' {k : ℕ} (hk : 2 ≤ k) {b : SideLengths} (U : Set (List Step)) (hU : ∀ u ∈ U, ∀ v ∈ U, u <+: v → u = v)
    (G : List Step → Set Filling) (η : ℝ≥0∞)
    (h : ∀ u c, u ∈ U → runLengths b u = some c → b.perimeter = k → coins u * crit k (G u) ≤ peelWordMass b u * η) :
    finiteLaw k {x | ∃ w l, Explores x b w l ∧ ∃ u ∈ U, u <+: w ∧ x.1 ∈ G u} ≤ splitLaw k {b} * η := by
  refine (fix_le hk U G η h).trans ?_
  gcongr
  exact (mul_le_mul_left (mass_sum _ U hU) η).trans (by rw [one_mul])

theorem np_fix {k : ℕ} (hk : 2 ≤ k) (b : SideLengths) (i : ℕ) {S : Set Filling} {A : ℝ} {η : ℝ≥0∞}
    (h : ∀ p : ℕ, A ≤ (p : ℝ) → crit p S ≤ η) :
    finiteLaw k {x | ∃ w l, Explores x b w l ∧ i ≤ w.length ∧ ∃ F, Reach x.1 (w.take i) F ∧ A ≤ (F.1 : ℝ) ∧ F ∈ S} ≤
      splitLaw k {b} * η := by
  refine le_trans (measure_mono ?_) (fix_le' hk {u | u.length = i} (fun u hu v hv h => ?_)
    (fun u => {T | ∃ F ∈ {F : Filling | A ≤ (F.1 : ℝ) ∧ F ∈ S}, Reach T u F}) η ?_)
  · rintro x ⟨w, l, h1, h2, F, h3, h4, h5⟩
    exact ⟨w, l, h1, w.take i, by simp [h2], List.take_prefix _ _, F, ⟨h4, h5⟩, h3⟩
  · exact h.eq_of_length (hu.trans hv.symm)
  · rintro u c - hc rfl
    refine (reach_law u hc _).trans ?_
    gcongr
    exact crit_le h _

theorem dp_fix {k : ℕ} (hk : 2 ≤ k) (b : SideLengths) (k₁ k₂ : ℕ) {S : Set Filling} {A : ℝ} {η : ℝ≥0∞}
    (h : ∀ p : ℕ, A ≤ (p : ℝ) → crit p S ≤ η) :
    finiteLaw k {x | ∃ w l, Explores x b w l ∧ ∃ i s j, w[i]? = some (.bridge s j) ∧
      FirstBig (asSequence w) k₁ k₂ A i ∧ ∃ F, Reach x.1 (w.take i) F ∧
      ∃ C E : Piece F, Attach F (.bridge s j) C E ∧ C.filling ∈ S} ≤ splitLaw k {b} * η := by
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
  refine le_trans (measure_mono ?_) (fix_le' hk U ?_
    (fun u => {T | ∃ u' s j, u = u' ++ [.bridge s j] ∧ ∃ F, Reach T u' F ∧
      ∃ C E : Piece F, Attach F (.bridge s j) C E ∧ C.filling ∈ S}) η ?_)
  · rintro x ⟨w, l, h1, i, s, j, h2, h3, h4⟩
    have hi := (List.getElem?_eq_some_iff.1 h2).1
    have e : w.take (i + 1) = w.take i ++ [.bridge s j] := by
      rw [List.take_add_one, h2]; rfl
    have hl : (w.take i).length = i := by simp [hi.le]
    refine ⟨w, l, h1, w.take (i + 1), ⟨w.take i, s, j, e, ?_, ?_⟩, List.take_prefix _ _,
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
  · rintro _ d ⟨u, s, j, rfl, hj, -⟩ hd rfl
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

theorem sw_fix {k : ℕ} (hk : 2 ≤ k) (b : SideLengths) (H : ℝ≥0) (c M ε : ℝ) :
    finiteLaw k {x | ∃ w l, Explores x b w l ∧ ∃ u ∈ moveSet (longSet H c M ε k b), u <+: w ∧ ∃ F, Reach x.1 u F} ≤
      splitLaw k {b} * peelingIncrementLaw b _ (longSet H c M ε k b) := by
  refine le_trans (measure_mono ?_) ((fix_le hk (b := b) (moveSet (longSet H c M ε k b))
    (fun u => {T | ∃ F ∈ (univ : Set Filling), Reach T u F}) 1 ?_).trans ?_)
  · rintro x ⟨w, l, h1, u, h2, h3, F, h4⟩
    exact ⟨w, l, h1, u, h2, h3, F, trivial, h4⟩
  · rintro u c' - hc rfl
    refine (reach_law u hc univ).trans ?_
    rw [measure_univ]
  · rw [mul_one]
    exact mul_le_mul_right (moveSet_mass b _) _

/-- Long switches are unlikely, uniformly over the splits away from the corners. -/
theorem long_uniform (h14 : S09.U5_14b) {H : ℝ≥0} {c M ε : ℝ} (hH : 0 < H) (hc : 0 < c) (hM : c < M) (hε : 0 < ε)
    {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : 0 < η) : ∀ᶠ k : ℕ in atTop, ∀ b : SideLengths, b.perimeter = k →
      δ * k ≤ b.left → δ * k ≤ b.right → peelingIncrementLaw b _ (longSet H c M ε k b) ≤ η := by
  have h51 := P161.E5_1_of P73.E3_3_of
  by_contra hn
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
  simp only [not_forall, not_le] at h1
  choose b h2 h3 h4 h5 using h1
  have hpos : ∀ n, (0 : ℝ) < φ (n + 2) := fun n => by
    have := hφ.id_le (n + 2)
    have : 0 < φ (n + 2) := by simp only [id] at this; omega
    exact_mod_cast this
  have hbox : ∀ n, (((b (n + 2)).left : ℝ) / φ (n + 2), ((b (n + 2)).right : ℝ) / φ (n + 2)) ∈ Icc (δ, δ) ((1 : ℝ), (1 : ℝ)) := by
    intro n
    have e : (b (n + 2)).left + (b (n + 2)).right + 2 = φ (n + 2) := h2 (n + 2)
    have e1 : ((b (n + 2)).left : ℝ) ≤ φ (n + 2) := by exact_mod_cast (show (b (n + 2)).left ≤ φ (n + 2) by omega)
    have e2 : ((b (n + 2)).right : ℝ) ≤ φ (n + 2) := by exact_mod_cast (show (b (n + 2)).right ≤ φ (n + 2) by omega)
    exact ⟨⟨(le_div_iff₀ (hpos n)).2 (h3 _), (le_div_iff₀ (hpos n)).2 (h4 _)⟩,
      ⟨(div_le_one (hpos n)).2 e1, (div_le_one (hpos n)).2 e2⟩⟩
  obtain ⟨z, hz, ψ, hψ, h6⟩ := isCompact_Icc.tendsto_subseq hbox
  have hθ : StrictMono fun n => φ (ψ n + 2) := fun n m h => hφ (Nat.add_lt_add_right (hψ h) 2)
  have hconv : ConvergingStarts (fun n => (φ (ψ n + 2) : ℝ)) (fun n => b (ψ n + 2)) z := by
    refine ⟨fun n => ?_, tendsto_natCast_atTop_atTop.comp hθ.tendsto_atTop, hδ.trans_le hz.1.1, hδ.trans_le hz.1.2,
      (continuous_fst.tendsto z).comp h6, (continuous_snd.tendsto z).comp h6⟩
    have := hφ.id_le (ψ n + 2)
    have : 1 < φ (ψ n + 2) := by simp only [id] at this; omega
    change (1 : ℝ) < (φ (ψ n + 2) : ℝ)
    exact_mod_cast this
  have h7 := h14 _ _ _ hconv H c M ε hH hc hM hε
  obtain ⟨n, hn⟩ := (h7.eventually (gt_mem_nhds hη)).exists
  refine lt_irrefl η ((h5 (ψ n + 2)).trans ?_)
  refine lt_of_le_of_lt (le_of_eq ?_) hn
  rw [S09.compactWordLaw, ← h51.2.2.2.2.2.1]
  rfl

/-- **Bad events for a fixed split.** -/
theorem core_fix (κ : Idx) {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : 0 < η) : ∀ᶠ k : ℕ in atTop, ∀ b : SideLengths,
    b.perimeter = k → δ * k ≤ b.left → δ * k ≤ b.right →
      finiteLaw k {x | ∃ w l, Explores x b w l ∧ (x.1, b, w) ∈ core k κ} ≤ splitLaw k {b} * η := by
  have h14 : S09.U5_14b := P264.U5_14b_of P73.E3_3_of
  have zero : ∀ (p : Prop) (R : FDisk → List Step → Prop) (b : SideLengths) (k : ℕ), ¬ p →
      finiteLaw k {x | ∃ w l, Explores x b w l ∧ p ∧ R x w} ≤ splitLaw k {b} * η := by
    intro p R b k hp
    have : {x : FDisk | ∃ w l, Explores x b w l ∧ p ∧ R x w} = ∅ := by ext; simp [hp]
    rw [this]; simp
  rcases κ with ⟨q, A, ε⟩ | ⟨q₁, q₂, A, ε⟩ | ⟨h, c, M, ε⟩
  · by_cases hA : 0 < A ∧ 0 < ε
    swap
    · exact .of_forall fun k b _ _ _ => zero _ (fun x w => count k (rt q) ≤ w.length ∧ _) b k hA
    filter_upwards [crit_small (A := A) (ε := ε) (by exact_mod_cast hA.1) (by exact_mod_cast hA.2) hη,
      eventually_ge_atTop 2] with k h1 h2 b _ _ _
    refine (measure_mono ?_).trans (np_fix h2 b (count k (rt q)) h1)
    rintro x ⟨w, l, a, -, c⟩
    exact ⟨w, l, a, c⟩
  · by_cases hA : 0 < A ∧ 0 < ε
    swap
    · exact .of_forall fun k b _ _ _ => zero _ (fun x w => ∃ i s j, _) b k hA
    filter_upwards [crit_small (A := A) (ε := ε) (by exact_mod_cast hA.1) (by exact_mod_cast hA.2) hη,
      eventually_ge_atTop 2] with k h1 h2 b _ _ _
    refine (measure_mono ?_).trans (dp_fix h2 b (count k (rt q₁)) (count k (rt q₂)) h1)
    rintro x ⟨w, l, a, -, c⟩
    exact ⟨w, l, a, c⟩
  · by_cases hA : 0 < h ∧ 0 < c ∧ c < M ∧ 0 < ε
    swap
    · exact .of_forall fun k b _ _ _ => zero _ (fun x w => ∃ u ∈ moveSet (longSet (rt h) c M ε k b), u <+: w ∧ ∃ F, Reach x.1 u F) b k hA
    filter_upwards [long_uniform h14 (H := rt h) (c := c) (M := M) (ε := ε) (Real.toNNReal_pos.2 (by exact_mod_cast hA.1))
      (by exact_mod_cast hA.2.1) (by exact_mod_cast hA.2.2.1) (by exact_mod_cast hA.2.2.2) hδ hη, eventually_ge_atTop 2]
      with k h1 h2 b hb hl hr
    refine (measure_mono ?_).trans ((sw_fix h2 b (rt h) c M ε).trans ?_)
    · rintro x ⟨w, l, a, -, c⟩
      exact ⟨w, l, a, c⟩
    · gcongr
      exact h1 b hb hl hr

#print axioms core_fix
end CriticalFK.P910
