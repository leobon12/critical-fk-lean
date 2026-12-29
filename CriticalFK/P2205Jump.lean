import CriticalFK.P2205Kinds

/-! P2205: branches into a jump. Their number is the same in both twins, so the same of the two slots (active, paired) occur; the paired slot stands at the place of the bridge, and this place occurs once on p. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2205
open I01 P701 P1622 P1624 P1998 P2025

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {c c' : FiniteChartCode} {s : Ω × MosaicMarks} {s' : Ω' × MosaicMarks}
  {p p' : BoundaryPort} {t : ℝ} {z a : ℂ}

theorem Inner.small {α₀ β₀ ω : ℝ} (h0 : 0 ≤ α₀) (h3 : Covers x.primary.scale (face x c s p) α₀ β₀) {η : ℝ} (e1 : η < ω - α₀) (e2 : η < β₀ - ω) :
    Inner x c s p (ω - η) (ω + η) := ⟨α₀, β₀, h0, by linarith, by linarith, h3⟩

/-- **The paired slot has the same position in both twins.** -/
theorem spot_twin (ht : 0 < t) (hp : Converts x y t z a s.1 s'.1 (face x c s p) (face y c' s' p')) (ha : a ≠ 0)
    (S : ∀ α β α' β', α ≤ β → β < α' → α' ≤ β' → Inner x c s p α β → Inner x c s p α' β' → (rim x c s p α β).Nonempty ∧ Disjoint (rim x c s p α β) (rim x c s p α' β'))
    {W W' : Set ST1.Sphere} (hW : W' = affineSphere z a ⁻¹' W) {B B' : ℝ} (hB : Inner x c s p B B) (hB' : Inner y c' s' p' B' B') (hne : W.Nonempty)
    (h : ∀ α β, α < B → B < β → Inner x c s p α β → W ⊆ rim x c s p α β) (h' : ∀ α β, α < B' → B' < β → Inner y c' s' p' α β → W' ⊆ rim y c' s' p' α β) : B' = B / t := by
  rw [eq_div_iff ht.ne', mul_comm]
  by_contra hne'
  obtain ⟨α₀, β₀, a0, a1, a2, a3⟩ := hB
  obtain ⟨α₁, β₁, b0, b1, b2, b3⟩ := hB'
  have hd : 0 < |t * B' - B| := abs_pos.2 (sub_ne_zero.2 hne')
  obtain ⟨η, e0, e1⟩ := exists_between (lt_min (lt_min (sub_pos.2 a1) (sub_pos.2 a2)) (lt_min (lt_min (sub_pos.2 b1) (sub_pos.2 b2)) (show (0 : ℝ) < |t * B' - B| / (1 + t) by positivity)))
  have c1 := (e1.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have c2 := (e1.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have c3 := ((e1.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have c4 := ((e1.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have c5 := (e1.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at c5
  have I := Inner.small a0 a3 c1 c2
  have I' := Inner.small b0 b3 c3 c4
  obtain ⟨J, hJ⟩ := inner_convert ht hp (by linarith) I'
  have k1 := h _ _ (by linarith) (by linarith) I
  have k2 := h' _ _ (by linarith) (by linarith) I'
  rw [hJ, hW] at k2
  have k3 : W ⊆ rim x c s p (t * (B' - η)) (t * (B' + η)) := (Function.Surjective.preimage_subset_preimage_iff (affine_surjective ha)).1 k2
  have g1 : t * (B' - η) ≤ t * (B' + η) := by gcongr; linarith
  obtain ⟨w, hw⟩ := hne
  rcases lt_abs.1 (show η * (1 + t) < |t * B' - B| from c5) with g | g
  · exact Set.disjoint_left.1 (S _ _ _ _ (by linarith) (by nlinarith) g1 I J).2 (k1 hw) (k3 hw)
  · exact Set.disjoint_left.1 (S _ _ _ _ g1 (by nlinarith) (by linarith) J I).2 (k3 hw) (k1 hw)
end

/-- What `JumpRule` says about the rows from p to the two lists of a jump. `R v rev k`: there is such a row; `Lt`: its last position. -/
def Slots (R : ℕ → Bool → ℕ → Prop) (Lt : ℕ → Bool → ℕ → ℝ → Prop) (A C : Prop) (σ : ℕ) (B : ℝ) : Prop :=
  (A → ∀ v < 2, ∃ rev k, R v rev k) ∧ ∀ v < 2, ∀ rev, (∃ k, R v rev k) →
    (∀ k, R v rev k → ∃ ω, Lt v rev k ω) ∧ (∀ k k' ω, R v rev k → R v rev k' → Lt v rev k ω → Lt v rev k' ω → k = k') ∧
      ∀ ω, (∃ k, R v rev k ∧ Lt v rev k ω) ↔ (A ∧ ω = 0) ∨ (C ∧ v = σ ∧ ω = B)

/-- **Counting.** Equal rows: the active slot occurs in both twins or in none, and the paired one too. -/
theorem slots_twin {R : ℕ → Bool → ℕ → Prop} {Lt Lt' : ℕ → Bool → ℕ → ℝ → Prop} {A C A' C' : Prop} {σ σ' : ℕ} {B B' : ℝ} (hB : 0 < B) (U : ∀ v rev k ω ω', Lt v rev k ω → Lt v rev k ω' → ω = ω') (h : Slots R Lt A C σ B) (h' : Slots R Lt' A' C' σ' B')
    {v : ℕ} (hv : v < 2) {rev : Bool} {k : ℕ} (hk : R v rev k) {ω : ℝ} (hω : Lt v rev k ω) : (ω = 0 ∧ ∃ k', R v rev k' ∧ Lt' v rev k' 0) ∨ (ω = B ∧ ∃ k', R v rev k' ∧ Lt' v rev k' B') := by
  have act : A → A' := by
    intro hA
    -- at the list which is not σ'
    obtain ⟨v₀, h0, h1⟩ : ∃ v₀ < 2, v₀ ≠ σ' := by
      by_cases e : σ' = 0
      · exact ⟨1, by norm_num, by omega⟩
      · exact ⟨0, by norm_num, fun h => e h.symm⟩
    obtain ⟨r, k0, hk0⟩ := h.1 hA v₀ h0
    obtain ⟨w, hw⟩ := (h'.2 v₀ h0 r ⟨k0, hk0⟩).1 k0 hk0
    rcases ((h'.2 v₀ h0 r ⟨k0, hk0⟩).2.2 w).1 ⟨k0, hk0, hw⟩ with h2 | h2
    · exact h2.1
    · exact absurd h2.2.1 h1
  obtain ⟨a1, a2, a3⟩ := h.2 v hv rev ⟨k, hk⟩
  obtain ⟨b1, b2, b3⟩ := h'.2 v hv rev ⟨k, hk⟩
  rcases (a3 ω).1 ⟨k, hk, hω⟩ with ⟨hA, h0⟩ | ⟨hC, hσ, h0⟩
  · exact .inl ⟨h0, (b3 0).2 (.inl ⟨act hA, rfl⟩)⟩
  refine .inr ⟨h0, (b3 B').2 (.inr ?_)⟩
  by_cases hA : A
  · obtain ⟨k0, hk0, hw0⟩ := (a3 0).2 (.inl ⟨hA, rfl⟩)
    have hne : k0 ≠ k := by
      rintro rfl
      exact hB.ne ((U _ _ _ _ _ hw0 hω).trans h0)
    obtain ⟨w, hw⟩ := b1 k hk
    obtain ⟨w0, hw0'⟩ := b1 k0 hk0
    rcases (b3 w).1 ⟨k, hk, hw⟩ with h3 | h3
    · rcases (b3 w0).1 ⟨k0, hk0, hw0'⟩ with h4 | h4
      · exact absurd (b2 k0 k 0 hk0 hk (h4.2 ▸ hw0') (h3.2 ▸ hw)) hne
      · exact ⟨h4.1, h4.2.1, rfl⟩
    · exact ⟨h3.1, h3.2.1, rfl⟩
  · obtain ⟨w, hw⟩ := b1 k hk
    rcases (b3 w).1 ⟨k, hk, hw⟩ with h3 | h3
    · exfalso
      obtain ⟨r, k0, hk0⟩ := h'.1 h3.1 (1 - v) (by omega)
      obtain ⟨w0, hw0⟩ := (h.2 (1 - v) (by omega) r ⟨k0, hk0⟩).1 k0 hk0
      rcases ((h.2 (1 - v) (by omega) r ⟨k0, hk0⟩).2.2 w0).1 ⟨k0, hk0, hw0⟩ with h4 | h4
      · exact hA h4.1
      · omega
    · exact ⟨h3.1, h3.2.1, rfl⟩

end CriticalFK.P2205
