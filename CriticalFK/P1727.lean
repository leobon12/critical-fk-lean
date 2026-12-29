import CriticalFK.P1727Step
import CriticalFK.P1663Plan
import CriticalFK.P149PathEvent
import CriticalFK.P1230Null

/-! P1727: `P1663.Gap3`, one step of the walk uniformly over the splits which are not pinched and over all pairs of long intervals:
a sequence of counterexamples has a convergent subsequence, and there the coupling with the corner path gives a contradiction. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1727
open S48 S08 S07 P660 P909 P1230

theorem nice_ae {u : ℝ} (hu : 0 < u ∧ u < 1) (α β : Fin 2 → ℝ) : ∀ᵐ v ∂cornerLaw (u, 1 - u), Nice v u α β := by
  have hz : ((u, 1 - u) : ℝ × ℝ) ∈ F04.positiveQuadrant := ⟨hu.1, by change 0 < 1 - u; linarith [hu.2]⟩
  have hC := (P149.L5_1_of.2 _ hz).1
  have hsep : ∀ h : ℝ, ∀ a, ∀ᵐ v ∂cornerLaw (u, 1 - u), h ≠ coordinate a (u, 1 - u) → Sep v a h := fun h a => by
    by_cases hh : h = coordinate a (u, 1 - u)
    · exact .of_forall fun v h' => absurd hh h'
    · exact (corner_sep P149.L5_1_of.1 hC a hh).mono fun v hv _ => hv
  filter_upwards [(P149.L5_1_of.2 _ hz).2.1, (P149.L5_5a_of _ hz).1, P662.FanJumpSizes_of _ hz, hC.2.2.1,
    ae_all_iff.2 fun i : Fin 2 => ae_all_iff.2 fun a : F14.Side => hsep (lowLim u a (α i) (β i)) (continuumSide a),
    ae_all_iff.2 fun i : Fin 2 => ae_all_iff.2 fun a : F14.Side => hsep (highLim u a (α i) (β i)) (continuumSide a)] with v h1 h2 h3 h4 h5 h6
  have e0 : ∀ a, sidePath v a 0 = coordinate a (u, 1 - u) := fun a => by unfold sidePath; rw [h4.1]
  refine ⟨h1, h2.1, ⟨fun n m hn hm he => h3.1 hn hm he, fun N => ?_⟩, ⟨e0 .left, e0 .right⟩, fun i a => ?_, fun i a => ?_⟩
  · obtain ⟨n, hn, hN⟩ := h3.2.exists_gt N
    exact ⟨n, hN.le, hn⟩
  · rw [e0]; exact h5 i a
  · rw [e0]; exact h6 i a

/-- The assumption of `P1663.StepEstimate` on the ends of the intervals. -/
def Ends2 (ρ : ℝ) (b : SideLengths) (A B : Fin 2 → ℕ) : Prop :=
  ∀ i, A i ≤ b.perimeter ∧ B i ≤ b.perimeter ∧ (B i ≤ A i ∨ ρ * b.perimeter ≤ (B i : ℝ) - A i) ∧
    ρ * b.perimeter ≤ |(A i : ℝ) - (b.left + 1)| ∧ ρ * b.perimeter ≤ |(B i : ℝ) - (b.left + 1)|

/-- Empty intervals may be put at the source. -/
theorem normal {ρ : ℝ} {b : SideLengths} (hs : ρ * b.perimeter ≤ b.left) {A B : Fin 2 → ℕ}
    (h : ∀ i, B i ≤ b.perimeter ∧ (B i ≤ A i ∨ ρ * b.perimeter ≤ (B i : ℝ) - A i ∧
      ρ * b.perimeter ≤ |(A i : ℝ) - (b.left + 1)| ∧ ρ * b.perimeter ≤ |(B i : ℝ) - (b.left + 1)|)) :
    ∃ A' B', P1663.arcs A' B' = P1663.arcs A B ∧ Ends2 ρ b A' B' := by
  refine ⟨fun i => if A i < B i then A i else 0, fun i => if A i < B i then B i else 0, ?_, fun i => ?_⟩
  · ext t
    refine exists_congr fun i => ?_
    dsimp only
    split_ifs <;> omega
  · obtain ⟨h1, h2⟩ := h i
    dsimp only
    split_ifs with h3
    · obtain ⟨h4, h5, h6⟩ := h2.resolve_left (by omega)
      exact ⟨by omega, h1, .inr h4, h5, h6⟩
    · have h4 : ρ * b.perimeter ≤ |((0 : ℕ) : ℝ) - (b.left + 1)| := by
        have : (0 : ℝ) ≤ b.left := Nat.cast_nonneg _
        rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]; linarith
      exact ⟨Nat.zero_le _, Nat.zero_le _, .inl le_rfl, h4, h4⟩

/-- **`P1663.StepEstimate`.** -/
theorem stepEstimate : P1663.StepEstimate := by
  have := P163.countable_step
  have := P163.countable_lengths
  intro i ρ η hρ hη
  by_contra hcon
  have key : ∀ n : ℕ, ∃ (b : SideLengths) (A B : Fin 2 → ℕ), n ≤ b.perimeter ∧ (∀ s, ρ * b.perimeter ≤ b.get s) ∧ Ends2 ρ b A B ∧
      η < law b {q | ¬ P1663.Fine (1 / ((n : ℝ) + 1)) b.perimeter (P1663.arcs A B) i q} := by
    intro n
    by_contra h
    refine hcon ⟨1 / ((n : ℝ) + 1), by positivity, n, fun b hb hs A B hAB => ?_⟩
    obtain ⟨A', B', h1, h2⟩ := normal (hs .left) hAB
    by_contra h3
    refine h ⟨b, A', B', hb, hs, h2, ?_⟩
    rw [h1, law_apply]
    exact not_le.1 h3
  choose b A B hb hs hE hbad using key
  have hk0 : Tendsto (fun n => (b n).perimeter) atTop atTop := tendsto_atTop_mono hb tendsto_id
  have hpos : ∀ n, (0 : ℝ) < (b n).perimeter := fun n => by unfold SideLengths.perimeter; positivity
  -- a convergent subsequence
  let x : ℕ → ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun n =>
    (((b n).left : ℝ) / (b n).perimeter, fun i => (A n i : ℝ) / (b n).perimeter, fun i => (B n i : ℝ) / (b n).perimeter)
  have h01 : ∀ (n m : ℕ), m ≤ (b n).perimeter → (m : ℝ) / (b n).perimeter ≤ 1 := fun n m h => by
    rw [div_le_one (hpos n)]; exact_mod_cast h
  have hx : ∀ n, x n ∈ Icc (0 : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) 1 := fun n =>
    ⟨⟨div_nonneg (Nat.cast_nonneg _) (hpos n).le, fun i => div_nonneg (Nat.cast_nonneg _) (hpos n).le,
      fun i => div_nonneg (Nat.cast_nonneg _) (hpos n).le⟩,
     ⟨h01 n _ (by unfold SideLengths.perimeter; omega), fun i => h01 n _ (hE n i).1, fun i => h01 n _ (hE n i).2.1⟩⟩
  obtain ⟨⟨u, α, β⟩, hmem, θ, hθ, hlim⟩ := isCompact_Icc.tendsto_subseq hx
  have hk1 : Tendsto (fun n => (b (θ n)).perimeter) atTop atTop := hk0.comp hθ.tendsto_atTop
  have hl : Tendsto (fun n => ((b (θ n)).left : ℝ) / (b (θ n)).perimeter) atTop (𝓝 u) := (continuous_fst.tendsto _).comp hlim
  have hα : ∀ i, Tendsto (fun n => (A (θ n) i : ℝ) / (b (θ n)).perimeter) atTop (𝓝 (α i)) := fun i =>
    (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).tendsto (u, α, β)).comp hlim
  have hβ : ∀ i, Tendsto (fun n => (B (θ n) i : ℝ) / (b (θ n)).perimeter) atTop (𝓝 (β i)) := fun i =>
    (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).tendsto (u, α, β)).comp hlim
  have hr : Tendsto (fun n => ((b (θ n)).right : ℝ) / (b (θ n)).perimeter) atTop (𝓝 (1 - u)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_add hk1 2 hl)
    refine h1.congr fun n => ?_
    have h2 := (hpos (θ n)).ne'
    rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2, one_mul]
    unfold SideLengths.perimeter
    push_cast; ring
  have hu : 0 < u ∧ u < 1 := by
    have h1 : ρ ≤ u := ge_of_tendsto' hl fun n => (le_div_iff₀ (hpos _)).2 (hs (θ n) .left)
    have h2 : ρ ≤ 1 - u := ge_of_tendsto' hr fun n => (le_div_iff₀ (hpos _)).2 (hs (θ n) .right)
    constructor <;> linarith
  have hsep : ∀ (f : ℕ → ℕ) (y : ℝ), Tendsto (fun n => (f n : ℝ) / (b (θ n)).perimeter) atTop (𝓝 y) →
      (∀ n, ρ * (b (θ n)).perimeter ≤ |(f n : ℝ) - ((b (θ n)).left + 1)|) → ρ ≤ |y - u| := fun f y hf h => by
    refine ge_of_tendsto' (hf.sub (tendsto_add hk1 1 hl)).abs fun n => ?_
    rw [← sub_div, abs_div, abs_of_pos (hpos _), le_div_iff₀ (hpos _)]
    push_cast; exact h n
  -- the coupling
  obtain ⟨ι, hι, μ, q, hμ, hqm, hq, hv, hc⟩ := coupled (b := fun n => b (θ n)) (z := (u, 1 - u)) hk1 hu.1 (by change 0 < 1 - u; linarith [hu.2]) hl hr
  have hιt := hι.tendsto_atTop
  have hnice : ∀ᵐ y ∂μ, Nice y.2 u α β := by
    have h := nice_ae hu α β
    rw [← hv] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have harc : ∀ i, Arc (fun n => (b (θ (ι n))).perimeter) ρ u (fun n => A (θ (ι n)) i) (fun n => B (θ (ι n)) i) (α i) (β i) := fun i =>
    ⟨(hα i).comp hιt, (hβ i).comp hιt, ⟨hmem.1.2.1 i, hmem.2.2.2 i⟩, fun n => (hE _ i).2.2.1,
      hsep _ _ (hα i) fun n => (hE _ i).2.2.2.1, hsep _ _ (hβ i) fun n => (hE _ i).2.2.2.2⟩
  have hδ : Tendsto (fun n => 1 / ((θ (ι n) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hθ.tendsto_atTop.comp hιt)
  let F : ℕ → Set P488.Word := fun n =>
    {w | ¬ P1663.Fine (1 / ((θ (ι n) : ℝ) + 1)) (b (θ (ι n))).perimeter (P1663.arcs (A (θ (ι n))) (B (θ (ι n)))) i w}
  have h0 : Tendsto (fun n => μ {y | q n y ∈ F n}) atTop (𝓝 0) := by
    refine P488.measure_tendsto_zero (fun n => hqm n (MeasurableSet.of_discrete (s := F n))) ?_
    filter_upwards [hc, hnice] with y h1 h2
    exact (fine_eventually h1 h2 hρ hu (hl.comp hιt) (hr.comp hιt) harc (fun n => by positivity) hδ i).mono fun n hn h => h hn
  obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds hη)).exists
  rw [hq n (F n)] at hn
  exact lt_asymm hn (hbad (θ (ι n)))

theorem Gap3_of : CriticalFK.P1663.Gap3 := stepEstimate

end CriticalFK.P1727
#print axioms CriticalFK.P1727.Gap3_of
