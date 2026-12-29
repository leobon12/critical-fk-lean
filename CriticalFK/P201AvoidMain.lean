import CriticalFK.P201Avoid

/-! P201: **cells with the value `b ≥ 2λ` do not touch the boundary**: the cases `(λ, 3λ)`, `(2λ, 2λ)`,
both rays, both signs, all random open sets with these values. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

/-- The parameters `(λ, 3λ)` and `(2λ, 2λ)`. -/
def q13 : Pm := ⟨lm4, 3 * lm4, lm4_pos, by linarith [lm4_pos], by linarith [lm4_pos]⟩
def q22 : Pm := ⟨2 * lm4, 2 * lm4, by linarith [lm4_pos], by linarith [lm4_pos], by linarith [lm4_pos]⟩

theorem h13 : lm4 ≤ q13.a ∧ 2 * lm4 ≤ q13.b :=
  ⟨le_rfl, show 2 * lm4 ≤ 3 * lm4 by linarith [lm4_pos]⟩
theorem h22 : lm4 ≤ q22.a ∧ 2 * lm4 ≤ q22.b := ⟨show lm4 ≤ 2 * lm4 by linarith [lm4_pos], le_rfl⟩

theorem vl_LR (q : Pm) (m n : ℕ) : (TT (Ps.ofPm q)).vl [(.left, m), (.right, n)] = (-lm4, -lm4) := by
  show (s1 .right).lr (.left, m) = _
  simp [s1, std]

theorem tq13 {w : ℂ} (hw : w ∈ H) : tq q13 w = 0 := by
  refine tq_zero h13.1 h13.2 (fun m n w' _ => ?_) hw
  have hl := lm4_pos
  refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
  have h := sub_ok (tt_ok h13.1 h13.2) [(.left, m), (.right, n)]
  obtain ⟨κ, hκ, -, hv, -⟩ := (Ev_iff h).1 hω
  rw [cut_nf (by simp)] at hκ
  have h0 : ([] : Nd) ∉ Typed.Nf (Ps.ofPm q13) (fun κ => tty (Ps.ofPm q13) (κ ++ [(.left, m), (.right, n)])) 0 :=
    fun h' => h' ⟨le_rfl, rfl, Or.inl rfl⟩
  have hnil : κ = [] := by
    have key : ∀ κ : Nd, Tr.tl (Typed.Nf (Ps.ofPm q13)
        (fun κ => tty (Ps.ofPm q13) (κ ++ [(.left, m), (.right, n)])) 0) κ → κ = [] := by
      intro κ
      induction κ with
      | nil => exact fun _ => rfl
      | cons i κ ih =>
        intro h3
        have := ih h3.1
        subst this
        exact absurd h3.2 h0
    exact key κ hκ.1.1
  subst hnil
  have h4 : ((TT (Ps.ofPm q13)).vl [(.left, m), (.right, n)]).1 = q13.b := hv
  rw [vl_LR] at h4
  have h5 : -lm4 = 3 * lm4 := h4
  linarith

theorem tq22 {w : ℂ} (hw : w ∈ H) : tq q22 w = 0 := by
  refine tq_zero h22.1 h22.2 (fun m n w' hw' => ?_) hw
  have hR := tt_sub h22.1 h22.2 (vl_LR q22 m n)
  have hsp := (sub_ok (tt_ok h22.1 h22.2) [(.left, m), (.right, n)]).prob
  have hP := (tt_ok h13.1 h13.2).prob
  have e1 : q22.a + -lm4 = q13.a := show 2 * lm4 + -lm4 = lm4 by ring
  have e2 : q22.b - -lm4 = q13.b := show 2 * lm4 - -lm4 = 3 * lm4 by ring
  have h3 := touch_eq (e1 ▸ e2 ▸ hR) (tt_rgn h13.1 h13.2) q13.ha q13.hb q13.hab hw' q13.b .left
  have h4 : tq q13 w' = 0 := tq13 hw'
  rw [← h4]
  refine Eq.trans ?_ h3
  congr 1
  ext ω
  rw [← e2]
  exact Ev_sub.symm

section
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}

theorem avoid_gen {q : Pm} (h : lm4 ≤ q.a ∧ 2 * lm4 ≤ q.b) (h0 : ∀ w ∈ H, tq q w = 0)
    (hR : Rgn P q.a q.b D m) {w : ℂ} (hw : w ∈ H) (s : Side) :
    P {ω | Ev (D ω) (m ω) w q.b (shore s)} = 0 := by
  have hP := (tt_ok h.1 h.2).prob
  have hl : ∀ w ∈ H, P {ω | Ev (D ω) (m ω) w q.b (shore .left)} = 0 := fun w hw =>
    (touch_eq hR (tt_rgn h.1 h.2) q.ha q.hb q.hab hw q.b .left).trans (h0 w hw)
  rcases s
  · exact hl w hw
  · obtain ⟨z, hz, e⟩ := mb_ex.conf.2.surjOn (show w ∈ points hWin from hw)
    have h1 := touch_law hR hR q.ha q.hb q.hab mb_ex hz q.b (shore_closed .left) (shore_ne .left)
    rw [exH_shore, show -z⁻¹ = w from e] at h1
    rw [← h1]; exact hl z hz

/-- **No cell with a value `±2λ` of the layer `(2λ, 2λ)` touches the boundary.** -/
theorem avoid22 (hR : Rgn P (2 * lm4) (2 * lm4) D m) {w : ℂ} (hw : w ∈ H) (s : Side) {v : ℝ}
    (hv : v = 2 * lm4 ∨ v = -(2 * lm4)) : P {ω | Ev (D ω) (m ω) w v (shore s)} = 0 := by
  rcases hv with rfl | rfl
  · exact avoid_gen (q := q22) h22 (fun _ => tq22) hR hw s
  · have := avoid_gen (q := q22) h22 (fun _ => tq22) (rgn_neg hR) hw s
    refine measure_mono_null (fun ω hω => ?_) this
    exact (Ev_neg (v := -(2 * lm4))).2 hω |> fun h => by rwa [neg_neg] at h

/-- **No cell with the value `3λ` of the layer `(λ, 3λ)` touches the boundary.** -/
theorem avoid13 (hR : Rgn P lm4 (3 * lm4) D m) {w : ℂ} (hw : w ∈ H) (s : Side) :
    P {ω | Ev (D ω) (m ω) w (3 * lm4) (shore s)} = 0 :=
  avoid_gen (q := q13) h13 (fun _ => tq13) hR hw s

theorem avoid31 (hR : Rgn P (3 * lm4) lm4 D m) {w : ℂ} (hw : w ∈ H) (s : Side) :
    P {ω | Ev (D ω) (m ω) w (-(3 * lm4)) (shore s)} = 0 := by
  refine measure_mono_null (fun ω hω => ?_) (avoid13 (rgn_neg hR) hw s)
  exact (Ev_neg (v := -(3 * lm4))).2 hω |> fun h => by rwa [neg_neg] at h

end
end CriticalFK.P201
