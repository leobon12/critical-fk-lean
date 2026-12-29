import CriticalFK.P487Switch
import CriticalFK.P182Pinch
import CriticalFK.P75SpectralIdentification
import CriticalFK.P187Sample

/-! The bad events along a sequence of couplings. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P487
open S08 S48 F14 P187 P165

def pinched (ε : ℝ) : Set Filling := {F | F.2 ∈ S09.pinchEvent F.1 ε}

abbrev Idx := (ℚ × ℚ × ℚ) ⊕ (ℚ × ℚ × ℚ × ℚ) ⊕ (ℚ × ℚ × ℚ × ℚ)

def bad (k : ℕ) : Idx → Set FDisk
  | .inl (q, A, ε) => {x | (0 < A ∧ 0 < ε) ∧ ∃ b w l, Explores x b w l ∧ count k (rt q) ≤ w.length ∧
      ∃ F, Reach x.1 (w.take (count k (rt q))) F ∧ (A * k : ℝ) ≤ (F.1 : ℝ) ∧ F ∈ pinched ε}
  | .inr (.inl (q₁, q₂, A, ε)) => {x | (0 < A ∧ 0 < ε) ∧ ∃ b w l, Explores x b w l ∧
      ∃ i s j, w[i]? = some (.bridge s j) ∧
      FirstBig (asSequence w) (count k (rt q₁)) (count k (rt q₂)) (A * k : ℝ) i ∧
      ∃ F, Reach x.1 (w.take i) F ∧ ∃ C E : Piece F, Attach F (.bridge s j) C E ∧ C.filling ∈ pinched ε}
  | .inr (.inr (h, c, M, ε)) => {x | (0 < h ∧ 0 < c ∧ c < M ∧ 0 < ε) ∧ ∃ b w l, Explores x b w l ∧
      ∃ u ∈ moveSet (longSet (rt h) c M ε k b), u <+: w ∧ ∃ F, Reach x.1 u F}

theorem crit_small {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ p : ℕ, A * k ≤ (p : ℝ) → crit p (pinched ε) ≤ η := by
  have hF := P182.L5_12_fresh_of (P75.U3_criticalDisk_of P73.E3_3_of)
  obtain ⟨p₀, hp⟩ := eventually_atTop.1 ((hF.1 ε hε).eventually (ge_mem_nhds hη))
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hA).eventually
    (eventually_ge_atTop (p₀ : ℝ))] with n hn p h
  rw [crit, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  exact hp p (by exact_mod_cast hn.trans h)

theorem bad_tendsto (h14 : S09.U5_14b) (κ : Idx) :
    Tendsto (fun k => finiteLaw k (bad k κ)) atTop (𝓝 0) := by
  have zero : ∀ {p : Prop} {R : ℕ → Set FDisk}, ¬ p →
      Tendsto (fun k => finiteLaw k {x | p ∧ x ∈ R k}) atTop (𝓝 0) := fun h =>
    tendsto_const_nhds.congr fun k => by simp [h]
  rcases κ with ⟨q, A, ε⟩ | ⟨q₁, q₂, A, ε⟩ | ⟨h, c, M, ε⟩
  · by_cases hA : 0 < A ∧ 0 < ε
    swap
    · exact zero hA
    refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    filter_upwards [crit_small (A := A) (ε := ε) (by exact_mod_cast hA.1) (by exact_mod_cast hA.2) hη,
      eventually_ge_atTop 2] with k h1 h2
    exact (measure_mono fun x hx => hx.2).trans (np_le h2 (count k (rt q)) h1)
  · by_cases hA : 0 < A ∧ 0 < ε
    swap
    · exact zero hA
    refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    filter_upwards [crit_small (A := A) (ε := ε) (by exact_mod_cast hA.1) (by exact_mod_cast hA.2) hη,
      eventually_ge_atTop 2] with k h1 h2
    exact (measure_mono fun x hx => hx.2).trans (dp_le h2 (count k (rt q₁)) (count k (rt q₂)) h1)
  · by_cases hA : 0 < h ∧ 0 < c ∧ c < M ∧ 0 < ε
    swap
    · exact zero hA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (long_tendsto h14 (H := rt h) (c := c) (M := M) (ε := ε)
        (Real.toNNReal_pos.2 (by exact_mod_cast hA.1)) (by exact_mod_cast hA.2.1)
        (by exact_mod_cast hA.2.2.1) (by exact_mod_cast hA.2.2.2))
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 2] with k h2
    exact (measure_mono fun x hx => hx.2).trans (sw_le h2 (rt h) c M ε)

/-- Along one subsequence almost surely only finitely many bad events of each kind. -/
theorem good_subsequence (h14 : S09.U5_14b) {Ω : Type} [MeasurableSpace Ω] {k : ℕ → ℕ}
    {Q : Measure ((ℕ → FDisk) × Ω)} (hQ : ∀ n, Q.map (fun z => z.1 n) = finiteLaw (k n))
    (hk : Tendsto k atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂Q, ∀ κ, ∀ᶠ n in atTop, z.1 (s n) ∉ bad (k (s n)) κ := by
  refine borel_cantelli (B := fun κ n => {z : (ℕ → FDisk) × Ω | z.1 n ∈ bad (k n) κ}) fun κ => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((bad_tendsto h14 κ).comp hk) (fun _ => zero_le) fun n => ?_
  have hm : Measurable fun z : (ℕ → FDisk) × Ω => z.1 n :=
    (measurable_pi_apply n).comp measurable_fst
  simp only [Function.comp_apply]
  rw [← hQ n]
  exact Measure.le_map_apply hm.aemeasurable _

end CriticalFK.P487
