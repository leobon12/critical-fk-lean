import CriticalFK.P1209Avg

/-! P1317: a common almost-sure subsequence from two integrable error bounds.
The error arrays below need only be measurable majorants of the actual errors. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal
namespace CriticalFK.P1317
open P25 P25.Disc

/-- The normalizing mass of the weighted disc. -/
def weight (j : ℕ) : ℝ≥0∞ := mass (ball 0 (rn j))

theorem weight_ne_zero (j : ℕ) : weight j ≠ 0 := mass_pos (rn_pos j) (rn_lt j)

theorem weight_ne_top (j : ℕ) : weight j ≠ ⊤ := (mass_lt_top (rn_lt j)).ne

/-- A measurable error array whose expected normalized size is at most `C * dn a`.
Only the countable positive sequence `dn` is needed for the small parameter. -/
def Envelope {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → ℕ → Ω → ℝ≥0∞) : Prop :=
  (∀ a j, Measurable (F a j)) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ a j,
    ∫⁻ ω, F a j ω ∂P ≤ ENNReal.ofReal (C * dn a) * weight j

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {F F' : ℕ → ℕ → Ω → ℝ≥0∞}

theorem Envelope.add (h : Envelope P F) (h' : Envelope P F') :
    Envelope P (fun a j ω => F a j ω + F' a j ω) := by
  obtain ⟨hm, C, hC, hb⟩ := h
  obtain ⟨hm', C', hC', hb'⟩ := h'
  refine ⟨fun a j => (hm a j).add (hm' a j), C + C', add_nonneg hC hC', fun a j => ?_⟩
  rw [lintegral_add_left (hm a j), add_mul, ENNReal.ofReal_add
    (mul_nonneg hC (dn_pos a).le) (mul_nonneg hC' (dn_pos a).le), add_mul]
  exact add_le_add (hb a j) (hb' a j)

theorem Envelope.twice (h : Envelope P F) : Envelope P (fun a j ω => 2 * F a j ω) := by
  have := h.add h
  simpa only [two_mul] using this

/-- Fatou, followed by a tail infimum in the small parameter, synchronizes all errors
contained in one envelope. The radius subsequence is allowed to depend on the sample. -/
theorem Envelope.ae_small (h : Envelope P F) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ a : ℕ, dn a < ε ∧ ∃ᶠ j in atTop,
      F a j ω ≤ ENNReal.ofReal ε * weight j := by
  obtain ⟨hm, C, hC, hb⟩ := h
  let L : ℕ → ℕ → Ω → ℝ≥0∞ := fun a j ω => (weight j)⁻¹ * F a j ω
  have mL : ∀ a j, Measurable (L a j) := fun a j => (hm a j).const_mul _
  let Q : ℕ → Ω → ℝ≥0∞ := fun a ω => liminf (fun j => L a j ω) atTop
  have mQ : ∀ a, Measurable (Q a) := fun a => Measurable.liminf (mL a)
  have hQ : ∀ a, ∫⁻ ω, Q a ω ∂P ≤ ENNReal.ofReal (C * dn a) := by
    intro a
    refine (lintegral_liminf_le (mL a)).trans
      (liminf_le_of_le (by isBoundedDefault) fun b hb' => ?_)
    obtain ⟨j, hj⟩ := hb'.exists
    refine hj.trans ?_
    change (∫⁻ ω, (weight j)⁻¹ * F a j ω ∂P) ≤ _
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (weight_ne_zero j))]
    calc _ ≤ (weight j)⁻¹ * (ENNReal.ofReal (C * dn a) * weight j) :=
          mul_le_mul_right (hb a j) _
      _ = _ := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel (weight_ne_zero j)
          (weight_ne_top j), mul_one]
  have htail : ∀ a₀ : ℕ, ∫⁻ ω, ⨅ a, Q (a + a₀) ω ∂P = 0 := by
    intro a₀
    have ht : Tendsto (fun a => ENNReal.ofReal (C * dn (a + a₀))) atTop (𝓝 0) := by
      have ht := (((tendsto_nhdsWithin_iff.1 dn_lim).1.comp
        (tendsto_add_atTop_nat a₀)).const_mul C)
      simpa using ENNReal.tendsto_ofReal ht
    exact le_zero_iff.1 (ge_of_tendsto' ht fun a =>
      (lintegral_mono fun ω => iInf_le _ a).trans (hQ _))
  have hzero := ae_all_iff.2 fun a₀ =>
    (lintegral_eq_zero_iff (Measurable.iInf fun a => mQ (a + a₀))).1 (htail a₀)
  filter_upwards [hzero] with ω hz ε hε
  obtain ⟨a₀, ha₀⟩ := ((tendsto_nhdsWithin_iff.1 dn_lim).1.eventually_lt_const
    hε).exists_forall_of_atTop
  have hi : ⨅ a, Q (a + a₀) ω < ENNReal.ofReal ε :=
    (hz a₀).trans_lt (ENNReal.ofReal_pos.2 hε)
  obtain ⟨a, ha⟩ := iInf_lt_iff.1 hi
  refine ⟨a + a₀, ha₀ _ (Nat.le_add_left _ _), ?_⟩
  refine (frequently_lt_of_liminf_lt (by isBoundedDefault) ha).mono fun j hj => ?_
  have hj' := mul_le_mul_left hj.le (weight j)
  change ((weight j)⁻¹ * F (a + a₀) j ω) * weight j ≤ _ at hj'
  rwa [mul_right_comm, ENNReal.inv_mul_cancel (weight_ne_zero j) (weight_ne_top j),
    one_mul] at hj'

/-- An eventual error of arbitrarily small normalized size can be added to the
second envelope without losing the common subsequence. No measurability of `E` or `E'`
is required: the measurable majorants carry all probability arguments. -/
theorem small_of_envelopes {F F' : ℕ → ℕ → ℝ≥0∞} {E E' : ℝ → ℕ → ℝ≥0∞}
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ a : ℕ, dn a < ε ∧ ∃ᶠ j in atTop,
      F a j + 2 * F' a j ≤ ENNReal.ofReal ε * weight j)
    (hE : ∀ a j, E (dn a) j ≤ F a j)
    (hE' : ∀ a, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      E' (dn a) j ≤ 2 * F' a j + ENNReal.ofReal ε * weight j) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ᶠ j in atTop,
      E t j + E' t j ≤ ENNReal.ofReal ε * weight j := by
  intro ε hε
  obtain ⟨a, ha, hj⟩ := hsmall (ε / 2) (half_pos hε)
  refine ⟨dn a, dn_pos a, ha.trans (half_lt_self hε), ?_⟩
  refine (hj.and_eventually (hE' a (ε / 2) (half_pos hε))).mono fun j h => ?_
  calc E (dn a) j + E' (dn a) j ≤
        F a j + (2 * F' a j + ENNReal.ofReal (ε / 2) * weight j) := add_le_add (hE a j) h.2
    _ = (F a j + 2 * F' a j) + ENNReal.ofReal (ε / 2) * weight j := (add_assoc _ _ _).symm
    _ ≤ ENNReal.ofReal (ε / 2) * weight j + ENNReal.ofReal (ε / 2) * weight j :=
      add_le_add h.1 le_rfl
    _ = ENNReal.ofReal ε * weight j := by
      rw [← add_mul, ← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,
        add_halves]

end CriticalFK.P1317
