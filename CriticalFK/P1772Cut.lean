import CriticalFK.P1693
import CriticalFK.P966Sweep

/-! P1772: the sign of the child at a jump, and the jumps of a window of a path. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1772
open I01 S08 P1153 P1159 P966

/-- **The child at a jump is positive exactly if the jump is upwards.** -/
theorem kid_positive {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}
    (g : P1374.Base (seqData P x t H) ()) (hS : Seq P x t) {a : S12.Address} {v} (hv : t a = .inr v) {I : ℕ → ℕ} {τ : ℝ≥0} {k : ℕ}
    (h0 : G (path v) τ ≠ 0) (hI : P1374.At (seqData P x t H) () a v I τ)
    (hk : ∀ᶠ j in atTop, ∃ e d, (requestTrace (x j) a)[I j]? = some e ∧ finiteCaller (x j) a = some d ∧
      finiteCaller (x j) (P873.child a k) = some (detachedCaller (x j).2.1 d e)) {u} (hu : t (P873.child a k) = .inr u) :
    u.2.1 = true ↔ 0 < G (path v) τ := by
  let φ : Unit ⊕ S12.PrimaryNode → Bool := Sum.elim (fun _ => false) (fun v => v.2.1)
  have hφ : Continuous φ := continuous_const.sumElim (by fun_prop)
  have h1 := (hφ.tendsto _).comp (hS.node (P873.child a k))
  rw [hu] at h1
  have h2 := h1.eventually ((isOpen_discrete {b | b = φ (.inr u)}).mem_nhds rfl)
  obtain ⟨ε₀, he, hA⟩ := hI
  have hp : 0 < |G (path v) τ| / 2 := half_pos (abs_pos.2 h0)
  obtain ⟨j, h3, h4, ⟨R, M⟩, e, d, q1, q2, q3⟩ := (h2.and ((hA _ (min_le_left ε₀ (|G (path v) τ| / 2))).and
    ((P1374.base_ev g (a := a) (v := v) hv (lt_min he hp)).and hk))).exists
  have h5 := M.kind (h4 R M) q1 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have h6 : φ (finitePrimary (x j) (P j) (pairAreaUnit (P j)) (P873.child a k)) = isFace e.step := by
    simp only [finitePrimary, q3]
    change (detachedCaller (x j).2.1 d e).positive = _
    unfold detachedCaller
    cases e.step with
    | face _ _ => rfl
    | bridge _ _ => dsimp only; split_ifs <;> rfl
  have h7 : isFace e.step = u.2.1 := h6.symm.trans h3
  rw [← h7, h5, decide_eq_true_eq]

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The jump of a path as a vector. -/
def V (w : S12.SidePath) (u : ℝ≥0) : E2 := w u - lft w u

theorem lft_coord (w : S12.SidePath) (u : ℝ≥0) (a : Fin 2) : Function.leftLim (fun r => w r a) u = lft w u a := by
  by_cases h : 𝓝[<] u = ⊥
  · unfold lft; rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
  · have : (𝓝[<] u).NeBot := ⟨h⟩
    exact leftLim_eq_of_tendsto ((((by fun_prop : Continuous fun z : E2 => z a).tendsto _).comp (lft_tendsto w u)))

theorem jump_coord (w : S12.SidePath) (u : ℝ≥0) (a : Fin 2) : MoT.Lev.jump (fun r => w r a) u = V w u a := by
  unfold MoT.Lev.jump V
  rw [lft_coord]; rfl

theorem G_eq (w : S12.SidePath) (u : ℝ≥0) : G w u = V w u 0 + V w u 1 := by
  have h : Function.leftLim (tot w) u = lft w u 0 + lft w u 1 := by
    by_cases h : 𝓝[<] u = ⊥
    · unfold lft; rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]; rfl
    · have : (𝓝[<] u).NeBot := ⟨h⟩
      exact leftLim_eq_of_tendsto ((((by fun_prop : Continuous fun z : E2 => z 0 + z 1).tendsto _).comp (lft_tendsto w u)))
  unfold G V tot at *
  rw [h]
  simp only [PiLp.sub_apply]; ring

theorem V_zero (w : S12.SidePath) : V w 0 = 0 := by
  unfold V lft
  rw [leftLim_eq_of_eq_bot _ (by simp), sub_self]

variable {w : S12.SidePath} {s t : ℝ≥0}

theorem cut_in {u : ℝ≥0} (h : s + u < t) : cutPath w s t u = w (s + u) - w s := by
  change cutFun w s t u = _
  simp only [cutFun, ite_eq_left h]

theorem cut_out {u : ℝ≥0} (h : t ≤ s + u) : cutPath w s t u = lft w t - w s := by
  change cutFun w s t u = _
  simp only [cutFun, ite_eq_right (not_lt.2 h)]

theorem shift_left (u : ℝ≥0) : Tendsto (fun r : ℝ≥0 => s + r) (𝓝[<] u) (𝓝[<] (s + u)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact add_lt_add_right hr s

/-- The left limits of the window. -/
theorem cut_left {u : ℝ≥0} (h : s + u ≤ t) : Tendsto (fun r => cutPath w s t r) (𝓝[<] u) (𝓝 (lft w (s + u) - w s)) := by
  refine (((lft_tendsto w (s + u)).comp (shift_left u)).sub_const (w s)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (cut_in ((add_lt_add_right hr s).trans_le h)).symm

/-- The jumps of the window are those of the path inside. -/
theorem cut_jump {u : ℝ≥0} (h0 : 0 < u) (h : s + u < t) : V (cutPath w s t) u = V w (s + u) := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  unfold V
  rw [show lft (cutPath w s t) u = lft w (s + u) - w s from leftLim_eq_of_tendsto (cut_left h.le), cut_in h]
  abel

theorem cut_flat {u : ℝ≥0} (h : t ≤ s + u) : V (cutPath w s t) u = 0 := by
  rcases eq_or_ne u 0 with rfl | h0
  · exact V_zero _
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
  unfold V
  rw [cut_out h, sub_eq_zero]
  refine (leftLim_eq_of_tendsto ?_).symm
  rcases h.lt_or_eq with h1 | h1
  · refine tendsto_const_nhds.congr' ?_
    have h2 : ∀ᶠ r in 𝓝 u, t < s + r := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds h1)
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with r hr
    exact (cut_out hr.le).symm
  · have h2 := cut_left (w := w) (s := s) (t := t) (u := u) h1.ge
    rwa [← h1] at h2

/-- A jump of the window. -/
theorem cut_G {u : ℝ≥0} (h : G (cutPath w s t) u ≠ 0) : s < s + u ∧ s + u < t ∧ G (cutPath w s t) u = G w (s + u) := by
  have h1 : s + u < t := by
    by_contra h1
    rw [G_eq, cut_flat (not_lt.1 h1)] at h
    simp at h
  have h0 : 0 < u := by
    refine pos_iff_ne_zero.2 ?_
    rintro rfl
    rw [G_eq, V_zero] at h
    simp at h
  exact ⟨lt_add_of_pos_right _ h0, h1, by rw [G_eq, G_eq, cut_jump h0 h1]⟩

theorem cut_G' {τ : ℝ≥0} (h : s < τ) (h' : τ < t) : G (cutPath w s t) (τ - s) = G w τ := by
  have e : s + (τ - s) = τ := add_tsub_cancel_of_le h.le
  rw [G_eq, G_eq, cut_jump (tsub_pos_of_lt h) (by rwa [e]), e]

end CriticalFK.P1772
#print axioms CriticalFK.P1772.kid_positive
#print axioms CriticalFK.P1772.cut_G'
