import CriticalFK.P487Bad
import CriticalFK.P161
import CriticalFK.S09StatementsSwitches

/-! Long constant strings: the bound for a fixed start, integrated over the random split. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P487
open S08 S48 F14 P187

/-- Words of length `N` whose moves lie in `T`. -/
def moveSet {N : ℕ} (T : Set (Fin N → RawMove)) : Set (List Step) :=
  List.ofFn '' {a : Fin N → Step | (fun i => forgetStep (a i)) ∈ T}

theorem moveSet_length {N : ℕ} {T : Set (Fin N → RawMove)} {u : List Step} (h : u ∈ moveSet T) :
    u.length = N := by
  obtain ⟨a, -, rfl⟩ := h
  simp

theorem moveSet_mass (b : SideLengths) {N : ℕ} (T : Set (Fin N → RawMove)) :
    ∑' u : moveSet T, peelWordMass b u.1 ≤ peelingIncrementLaw b N T := by
  have := P165.countable_step
  have h3 : MeasurableSet T := (to_countable T).measurableSet
  have h4 : Measurable fun (w : Fin N → Step) i => forgetStep (w i) := measurable_of_countable _
  rw [moveSet, tsum_image (fun u => peelWordMass b u) List.ofFn_injective.injOn,
    peelingIncrementLaw, Measure.map_apply h4 h3, peelWordLaw, Measure.sum_apply _ (h4 h3)]
  set S : Set (Fin N → Step) := {a | (fun i => forgetStep (a i)) ∈ T}
  refine le_trans (ENNReal.tsum_le_tsum fun a : S => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := (· ∈ S))) _)
  rw [Measure.smul_apply, Measure.dirac_apply' _ (h4 h3)]
  have : (a : Fin N → Step) ∈ (fun (w : Fin N → Step) i => forgetStep (w i)) ⁻¹' T := a.2
  simp [this]

theorem increment_le (b : SideLengths) {N : ℕ} (T : Set (Fin N → RawMove)) :
    peelingIncrementLaw b N T ≤ 1 := by
  have := P165.countable_step
  have h4 : Measurable fun (w : Fin N → Step) i => forgetStep (w i) := measurable_of_countable _
  refine (measure_mono (subset_univ T)).trans ?_
  rw [peelingIncrementLaw, Measure.map_apply h4 .univ, preimage_univ, peelWordLaw,
    Measure.sum_apply _ .univ]
  refine le_trans (le_of_eq ?_) (mass_sum b (range (List.ofFn (n := N) (α := Step))) ?_)
  · rw [tsum_range (fun u => peelWordMass b u) List.ofFn_injective]
    exact tsum_congr fun a => by simp
  · rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ h
    exact h.eq_of_length (by simp)

/-- The scaled split converges. -/
theorem split_conv {u : unitInterval} (h0 : 0 < (u : ℝ)) (h1 : (u : ℝ) < 1) :
    ConvergingStarts (fun n => ((n + 2 : ℕ) : ℝ)) (fun n => splitOf (n + 2) u)
      ((u : ℝ), 1 - (u : ℝ)) := by
  have hm : ∀ n : ℕ, ⌊(u : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ ≤ n := fun n => by
    refine Nat.lt_succ_iff.1 ((Nat.floor_lt (by positivity)).2 ?_)
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc (u : ℝ) * ((n + 1 : ℕ) : ℝ) < 1 * ((n + 1 : ℕ) : ℝ) := by gcongr
      _ = _ := one_mul _
  have hl : ∀ n, (splitOf (n + 2) u).left = ⌊(u : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ := fun n =>
    min_eq_left (hm n)
  have hr : ∀ n, (splitOf (n + 2) u).right = n - ⌊(u : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ := fun n => by
    change n - min _ n = _
    rw [min_eq_left]
    · rfl
    · exact hm n
  have hP : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hinv : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hP
  have e1 : Tendsto (fun n : ℕ => (⌊(u : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop
      (𝓝 (u : ℝ)) := by
    have h2 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) h0.le).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h3 : Tendsto (fun n : ℕ => 1 - (((n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using hinv.const_sub 1
    have h4 := h2.mul h3
    rw [mul_one] at h4
    refine h4.congr fun n => ?_
    have a1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have a2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have a3 : 1 - (((n + 2 : ℕ) : ℝ))⁻¹ = ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
      field_simp; push_cast; ring
    rw [a3]
    simp only [Function.comp_apply]
    field_simp
  refine ⟨fun n => ?_, hP, h0, by simpa using h1, ?_, ?_⟩
  · push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · simp only [hl]; exact e1
  · simp only [hr]
    have h3 : Tendsto (fun n : ℕ => 1 - 2 * (((n + 2 : ℕ) : ℝ))⁻¹ -
        (⌊(u : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (1 - (u : ℝ))) := by
      simpa using ((hinv.const_mul 2).const_sub 1).sub e1
    refine h3.congr fun n => ?_
    have a2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub (hm n)]
    field_simp
    push_cast; ring

/-- The moves of a long switch-free string, at perimeter `k`. -/
def longSet (H : ℝ≥0) (c M ε : ℝ) (k : ℕ) (b : SideLengths) :
    Set (Fin ⌈(H : ℝ) * F05.peelingTime (k : ℝ)⌉₊ → RawMove) :=
  {w | CompactSurvival H c M (scaledWordPath (k : ℝ) ((b.left : ℝ) / k, (b.right : ℝ) / k) w) ∧
    S09.longSwitchString w (ε * F05.peelingTime (k : ℝ))}

theorem long_tendsto (h14 : S09.U5_14b) {H : ℝ≥0} {c M ε : ℝ} (hH : 0 < H) (hc : 0 < c)
    (hM : c < M) (hε : 0 < ε) : Tendsto (fun k => ∑' b, splitLaw k {b} *
      peelingIncrementLaw b _ (longSet H c M ε k b)) atTop (𝓝 0) := by
  have h51 := P161.E5_1_of P73.E3_3_of
  simp only [fun k => split_sum k fun b => peelingIncrementLaw b _ (longSet H c M ε k b)]
  rw [← tendsto_add_atTop_iff_nat 2]
  have h := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure unitInterval))
    (F := fun n u => peelingIncrementLaw (splitOf (n + 2) u) _
      (longSet H c M ε (n + 2) (splitOf (n + 2) u))) (f := fun _ => 0) (fun _ => 1)
    (fun n => (Measurable.of_discrete (f := fun b => peelingIncrementLaw b _
      (longSet H c M ε (n + 2) b))).comp (splitOf_measurable (n + 2)))
    (fun n => Eventually.of_forall fun u => increment_le _ _) (by simp) ?_
  · simpa using h
  have hne : ∀ v : unitInterval, ∀ᵐ u : unitInterval, u ≠ v := fun v => by
    rw [ae_iff]; simp
  filter_upwards [hne 0, hne 1] with u h0 h1
  have h0' : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 fun h => h0 (Subtype.ext h.symm)
  have h1' : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h => h1 (Subtype.ext h)
  refine (h14 _ _ _ (split_conv h0' h1') H c M ε hH hc hM hε).congr fun n => ?_
  rw [S09.compactWordLaw, ← h51.2.2.2.2.2.1]
  rfl

/-- The event for one exploration. -/
theorem sw_le {k : ℕ} (hk : 2 ≤ k) (H : ℝ≥0) (c M ε : ℝ) :
    finiteLaw k {x | ∃ b w l, Explores x b w l ∧ ∃ u ∈ moveSet (longSet H c M ε k b), u <+: w ∧
      ∃ F, Reach x.1 u F} ≤ ∑' b, splitLaw k {b} * peelingIncrementLaw b _ (longSet H c M ε k b) := by
  refine le_trans (measure_mono ?_) ((bad_le hk (fun b => moveSet (longSet H c M ε k b))
    (fun u => {T | ∃ F ∈ (univ : Set Filling), Reach T u F}) 1 ?_).trans (ENNReal.tsum_le_tsum fun b => ?_))
  · rintro x ⟨b, w, l, h1, u, h2, h3, F, h4⟩
    exact ⟨b, w, l, h1, u, h2, h3, F, trivial, h4⟩
  · rintro b u c' rfl - hc
    refine (reach_law u hc univ).trans ?_
    rw [measure_univ]
  · rw [mul_one]
    exact mul_le_mul_right (moveSet_mass b _) _

end CriticalFK.P487
