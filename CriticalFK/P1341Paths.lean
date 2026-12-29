import CriticalFK.P1341Runs
import CriticalFK.P1291Paths
import CriticalFK.P661Caller

/-! P1341: a macroscopic separation is seen by the limits. If the two paths converge in the local J1
topology and the limits have equal increments up to a time later than t, no step before t
separates the targets. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1341
open I01 S08 P1291

/-- A pair of close times across a macroscopic jump: the later value is near the limit value. -/
theorem after_jump {v : ℕ → S12.SidePath} {w : S12.SidePath} (h : Tendsto v atTop (𝓝 w))
    {r t : ℕ → ℝ≥0} {σ : ℝ≥0} (hr : Tendsto r atTop (𝓝 σ)) (ht : Tendsto t atTop (𝓝 σ))
    (hrt : ∀ n, r n < t n) {δ : ℝ} (hδ : 0 < δ)
    (hjump : ∀ᶠ n in atTop, δ ≤ dist (v n (r n)) (v n (t n))) :
    Tendsto (fun n => v n (t n)) atTop (𝓝 (w σ)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hright := continuousWithinAt_Ioi_iff_Ici.1 (w.cadlag.isRightContinuous σ)
  obtain ⟨m, hm, hmr⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1
    (hright (Metric.ball_mem_nhds (w σ) (show 0 < ε / 2 by positivity)))
  have hm : σ < m := hm
  have hm' : (σ : ℝ) < m := by exact_mod_cast hm
  -- close values on the left
  obtain ⟨η, hη, hleft⟩ : ∃ η : ℝ, 0 < η ∧ ∀ a b : ℝ≥0, a < σ → b < σ → (σ : ℝ) - η < a →
      (σ : ℝ) - η < b → dist (w a) (w b) < δ / 3 := by
    rcases eq_or_ne σ 0 with h0 | h0
    · exact ⟨1, one_pos, fun a _ ha => absurd ha (by rw [h0]; exact not_lt_zero)⟩
    · obtain ⟨z, hz⟩ := w.cadlag.tendsto_nhdsLT σ
      obtain ⟨u, hu, hus⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (pos_iff_ne_zero.2 h0)).1
        (hz (Metric.ball_mem_nhds z (show 0 < δ / 6 by positivity)))
      have hu : u < σ := hu
      have hu' : (u : ℝ) < σ := by exact_mod_cast hu
      refine ⟨σ - u, by linarith, fun a b ha hb ha' hb' => ?_⟩
      have h1 : dist (w a) z < δ / 6 :=
        hus ⟨NNReal.coe_lt_coe.1 (by linarith), ha⟩
      have h2 : dist (w b) z < δ / 6 :=
        hus ⟨NNReal.coe_lt_coe.1 (by linarith), hb⟩
      linarith [dist_triangle_right (w a) (w b) z]
  set e := min (min (ε / 2) (δ / 3)) (min (η / 2) ((m - σ : ℝ) / 2)) with he
  have he0 : 0 < e := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by linarith))
  have e1 : e ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : e ≤ δ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : e ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : e ≤ (m - σ : ℝ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp h e he0 m, hjump,
    Metric.tendsto_nhds.1 hr e he0, Metric.tendsto_nhds.1 ht e he0] with n hn hj h1 h2
  obtain ⟨q, hq, hx⟩ := hn
  rw [NNReal.dist_eq, abs_lt] at h1 h2
  have ua := abs_le.mp (hq (q.symm (r n)))
  have ub := abs_le.mp (hq (q.symm (t n)))
  rw [q.apply_symm_apply] at ua ub
  have hab : q.symm (r n) < q.symm (t n) := q.symm.strictMono (hrt n)
  have hb : q.symm (t n) < m := NNReal.coe_lt_coe.1 (by linarith [ub.1, h2.2])
  have ha : q.symm (r n) < m := hab.trans hb
  have da := hx _ ha.le
  have db := hx _ hb.le
  rw [q.apply_symm_apply] at da db
  by_cases hs : q.symm (t n) < σ
  · have := hleft _ _ (hab.trans hs) hs (by linarith [ua.2, h1.1]) (by linarith [ub.2, h2.1])
    have t1 := dist_triangle4 (v n (r n)) (w (q.symm (r n))) (w (q.symm (t n))) (v n (t n))
    rw [dist_comm (w (q.symm (t n)))] at t1
    linarith
  · have : dist (w (q.symm (t n))) (w σ) < ε / 2 := hmr ⟨not_lt.1 hs, hb⟩
    linarith [dist_triangle (v n (t n)) (w (q.symm (t n))) (w σ)]

section scale
variable {P : ℝ} (hP : 1 < P)
include hP

theorem mesh_real : ((P163.clockMesh P : ℝ≥0) : ℝ) = 1 / F05.peelingTime P := by
  have := P163.clock_pos hP
  exact Real.coe_toNNReal _ (by positivity)

theorem floor_time (q : ℝ≥0) : ⌊q / P163.clockMesh P⌋₊ = ⌊(q : ℝ) * F05.peelingTime P⌋₊ := by
  refine Nat.floor_congr fun n => ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_div, mesh_real hP, div_div_eq_mul_div, div_one,
    NNReal.coe_natCast]

/-- The coordinate of a side. -/
def coord : Side → Fin 2 | .left => 0 | .right => 1

theorem path_side (c : ℕ → SideLengths) (q : ℝ≥0) (s : Side) :
    P661.sidesPath P c q (coord s) = ((c ⌊(q : ℝ) * F05.peelingTime P⌋₊).get s : ℝ) / P := by
  rw [P661.sidesPath_apply hP, floor_time hP]
  cases s <;> rfl

/-- The time of step n. -/
def stepTime (P : ℝ) (n : ℕ) : ℝ≥0 := Real.toNNReal (n / F05.peelingTime P)

theorem stepTime_real (n : ℕ) : (stepTime P n : ℝ) = n / F05.peelingTime P := by
  have := P163.clock_pos hP
  exact Real.coe_toNNReal _ (by positivity)

theorem path_step (c : ℕ → SideLengths) (n : ℕ) (s : Side) :
    P661.sidesPath P c (stepTime P n) (coord s) = ((c n).get s : ℝ) / P := by
  rw [path_side hP, stepTime_real hP, div_mul_cancel₀ _ (P163.clock_pos hP).ne', Nat.floor_natCast]

theorem path_start (c : ℕ → SideLengths) (s : Side) :
    P661.sidesPath P c 0 (coord s) = ((c 0).get s : ℝ) / P := by
  rw [path_side hP]; simp

omit hP in
theorem shift_cast {a b : SideLengths} {s : Side} {h : ℕ} (H : Shift s h a b) :
    (b.get s : ℝ) = a.get s - (h + 1) ∧ (b.get s.other : ℝ) = a.get s.other + (h + 1) := by
  obtain ⟨h1, h2⟩ := H
  have h1 := congrArg (Nat.cast : ℕ → ℝ) h1
  have h2 := congrArg (Nat.cast : ℕ → ℝ) h2
  push_cast at h1 h2
  exact ⟨by linarith, h2⟩

/-- Lengths which stay together have equal increments. -/
theorem together_increment {A B : ℕ → SideLengths} {N : ℕ} (H : Together N A B) {q : ℝ≥0}
    (hq : ⌊(q : ℝ) * F05.peelingTime P⌋₊ ≤ N) :
    P661.sidesPath P B q - P661.sidesPath P B 0 = P661.sidesPath P A q - P661.sidesPath P A 0 := by
  have key : ∀ s : Side, P661.sidesPath P B q (coord s) - P661.sidesPath P B 0 (coord s) =
      P661.sidesPath P A q (coord s) - P661.sidesPath P A 0 (coord s) := by
    intro s
    rw [path_start hP, path_start hP, path_side hP, path_side hP]
    rcases H with H | ⟨s', h, H⟩
    · rw [H _ hq, H 0 (Nat.zero_le _)]
    · have h1 := shift_cast (H _ hq)
      have h0 := shift_cast (H 0 (Nat.zero_le _))
      rcases side_cases s' s with rfl | rfl
      · rw [h1.1, h0.1]; ring
      · rw [h1.2, h0.2]; ring
  ext i
  fin_cases i
  · exact key .left
  · exact key .right
end scale

/-- **No separation before t.** -/
theorem no_separation {P : ℕ → ℝ} (hP : ∀ n, 1 < P n)
    (hclock : Tendsto (fun n => F05.peelingTime (P n)) atTop atTop)
    {A B : ℕ → ℕ → SideLengths} {w v : S12.SidePath}
    (hw : Tendsto (fun n => P661.sidesPath (P n) (A n)) atTop (𝓝 w))
    (hv : Tendsto (fun n => P661.sidesPath (P n) (B n)) atTop (𝓝 v))
    {t s' : ℝ≥0} (hts : t < s') {δ : ℝ} (hδ : 0 < δ) (hheld : Held w s' δ)
    (hinc : ∀ q ≤ t, v q - v 0 = w q - w 0) {s : Side} {h m : ℕ → ℕ}
    (hm : ∀ n, m n + 1 ≤ ⌊(t : ℝ) * F05.peelingTime (P n)⌋₊)
    (hsep : ∀ n, Separated s (h n) (m n) (A n) (B n)) : False := by
  have hτ := fun n => P163.clock_pos (hP n)
  have hP0 := fun n => one_pos.trans (hP n)
  let r₀ := fun n => stepTime (P n) (m n)
  let t₀ := fun n => stepTime (P n) (m n + 1)
  have ht₀ : ∀ n, t₀ n ∈ Icc (0 : ℝ≥0) t := fun n => by
    refine ⟨zero_le, ?_⟩
    rw [← NNReal.coe_le_coe, stepTime_real (hP n), div_le_iff₀ (hτ n)]
    exact (Nat.cast_le.2 (hm n)).trans (Nat.floor_le (mul_nonneg t.2 (hτ n).le))
  obtain ⟨σ, hσ, φ, hφ, hlimt⟩ := isCompact_Icc.tendsto_subseq ht₀
  have hdiff : ∀ n, (r₀ n : ℝ) = t₀ n - 1 / F05.peelingTime (P n) := fun n => by
    show ((stepTime (P n) (m n) : ℝ≥0) : ℝ) = (stepTime (P n) (m n + 1) : ℝ≥0) - _
    rw [stepTime_real (hP n), stepTime_real (hP n)]
    push_cast; ring
  have hsmall : Tendsto (fun n => 1 / F05.peelingTime (P (φ n))) atTop (𝓝 0) := by
    simp only [one_div]
    exact (hclock.comp hφ.tendsto_atTop).inv_tendsto_atTop
  have hlimr : Tendsto (r₀ ∘ φ) atTop (𝓝 σ) := by
    rw [← NNReal.tendsto_coe]
    have := (NNReal.tendsto_coe.2 hlimt).sub hsmall
    rw [sub_zero] at this
    exact this.congr fun n => (hdiff _).symm
  have hrt : ∀ n, (r₀ ∘ φ) n < (t₀ ∘ φ) n := fun n => by
    rw [← NNReal.coe_lt_coe]
    show (r₀ (φ n) : ℝ) < t₀ (φ n)
    have : 0 < 1 / F05.peelingTime (P (φ n)) := one_div_pos.2 (hτ _)
    rw [hdiff]; linarith
  have hw' := hw.comp hφ.tendsto_atTop
  have hv' := hv.comp hφ.tendsto_atTop
  have hheld' : ∀ᶠ n in atTop, Held (P661.sidesPath (P (φ n)) (A (φ n))) t (δ / 2) :=
    hw'.eventually (mem_interior_iff_mem_nhds.1 (held_interior hts (half_lt_self hδ) hheld))
  -- the facts at the separating step
  have hfact : ∀ n, P661.sidesPath (P n) (B n) (t₀ n) (coord s.other) +
      P661.sidesPath (P n) (A n) (t₀ n) (coord s) + P661.sidesPath (P n) (A n) 0 (coord s.other)
        ≤ P661.sidesPath (P n) (B n) 0 (coord s.other) ∧
      P661.sidesPath (P n) (B n) (t₀ n) (coord s.other) +
      P661.sidesPath (P n) (A n) (t₀ n) (coord s) + P661.sidesPath (P n) (A n) (t₀ n) (coord s.other)
        ≤ P661.sidesPath (P n) (B n) (r₀ n) (coord s.other) := fun n => by
    obtain ⟨a1, a2, a3⟩ := hsep n
    have b0 := (shift_cast (a1 0 (Nat.zero_le _))).2
    have b1 := (shift_cast (a1 _ le_rfl)).2
    have a2 : ((B n (m n + 1)).get s.other : ℝ) + (A n (m n + 1)).get s < h n := by exact_mod_cast a2
    have a3 : ((A n (m n + 1)).get s.other : ℝ) = (A n (m n)).get s.other := by exact_mod_cast a3
    simp only [t₀, r₀, path_step (hP n), path_start (hP n)]
    simp only [← add_div]
    constructor <;> apply div_le_div_of_nonneg_right _ (hP0 n).le <;> linarith
  have hσt : σ ≤ t := hσ.2
  have hlimv : Tendsto (fun n => P661.sidesPath (P (φ n)) (B (φ n)) (t₀ (φ n))) atTop (𝓝 (v σ)) := by
    refine after_jump hv' hlimr hlimt hrt hδ ?_
    filter_upwards [hheld'] with n hn
    have h1 := hn _ (ht₀ (φ n)).2 (coord s)
    have h2 := hn _ (ht₀ (φ n)).2 (coord s.other)
    have h3 := (hfact (φ n)).2
    have h4 := PiLp.dist_apply_le (P661.sidesPath (P (φ n)) (B (φ n)) (r₀ (φ n)))
      (P661.sidesPath (P (φ n)) (B (φ n)) (t₀ (φ n))) (coord s.other)
    rw [Real.dist_eq] at h4
    have h5 := le_abs_self (P661.sidesPath (P (φ n)) (B (φ n)) (r₀ (φ n)) (coord s.other) -
      P661.sidesPath (P (φ n)) (B (φ n)) (t₀ (φ n)) (coord s.other))
    exact le_trans (by linarith) h4
  have ev (i : Fin 2) {f : ℕ → EuclideanSpace ℝ (Fin 2)} {z} (hf : Tendsto f atTop (𝓝 z)) :
      Tendsto (fun n => f n i) atTop (𝓝 (z i)) := ((PiLp.continuous_apply 2 _ i).tendsto _).comp hf
  have l1 := ev (coord s.other) hlimv
  have l2 := ev (coord s.other) (tendsto_zero hw')
  have l3 := ev (coord s.other) (tendsto_zero hv')
  have hle := le_of_tendsto_of_tendsto (l1.add l2) l3 (by
    filter_upwards [hheld'] with n hn
    have h1 := hn _ (ht₀ (φ n)).2 (coord s)
    have h3 := (hfact (φ n)).1
    simp only [Function.comp_apply]
    linarith)
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z (coord s.other)) (hinc σ hσt)
  simp only [PiLp.sub_apply] at hi
  have hp := hheld σ (hσt.trans hts.le) (coord s.other)
  linarith

#print axioms no_separation
end CriticalFK.P1341
