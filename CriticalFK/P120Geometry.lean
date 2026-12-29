import CriticalFK.P120Paths

/-! P120: positions of the Whitney circuits, terminals and connector boxes. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P120
open CriticalFK.S06

theorem scale_pos (n : ℕ) : 0 < scale n := Real.exp_pos _

theorem scale_succ (n : ℕ) : scale n = Real.exp 1 * scale (n + 1) := by
  unfold scale
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem scale_succ_bounds (n : ℕ) :
    (27 / 10) * scale (n + 1) ≤ scale n ∧ scale n ≤ (28 / 10) * scale (n + 1) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 := scale_pos (n + 1)
  rw [scale_succ n]
  constructor <;> nlinarith

theorem scale_zero_bounds : 1 / 60 ≤ scale 0 ∧ scale 0 ≤ 1 / 50 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have lo : (50 : ℝ) ≤ Real.exp 4 := by
    rw [e]
    calc (50 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hi : Real.exp 4 ≤ 60 := by
    rw [e]
    calc Real.exp 1 ^ 4 ≤ 2.72 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 4
      _ ≤ 60 := by norm_num
  have hs : scale 0 = (Real.exp 4)⁻¹ := by simp [scale, Real.exp_neg]
  rw [hs, one_div, one_div]
  exact ⟨inv_anti₀ (Real.exp_pos 4) hi, inv_anti₀ (by norm_num) lo⟩

theorem scale_le_zero (n : ℕ) : scale n ≤ scale 0 := by
  unfold scale
  apply Real.exp_le_exp.mpr
  push_cast
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem scale_small (n : ℕ) : scale (n + 1) ≤ 1 / 135 := by
  have h1 := (scale_succ_bounds n).1
  have h2 := scale_le_zero n
  have h3 := scale_zero_bounds.2
  linarith

theorem scale_tendsto : Tendsto scale atTop (𝓝 0) := by
  unfold scale
  refine Real.tendsto_exp_atBot.comp ?_
  exact tendsto_neg_atTop_atBot.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem mesh_le (n : ℕ) (x : ℝ) : mesh n x ≤ x := by
  have h := scale_pos n
  unfold mesh
  calc scale n * (⌊x / scale n⌋ : ℤ) ≤ scale n * (x / scale n) :=
        mul_le_mul_of_nonneg_left (Int.floor_le _) h.le
    _ = x := by field_simp

theorem lt_mesh_add (n : ℕ) (x : ℝ) : x < mesh n x + scale n := by
  have h := scale_pos n
  unfold mesh
  calc x = scale n * (x / scale n) := by field_simp
    _ < scale n * ((⌊x / scale n⌋ : ℤ) + 1) :=
        mul_lt_mul_of_pos_left (Int.lt_floor_add_one _) h
    _ = _ := by ring

theorem mesh_mono (n : ℕ) : Monotone (mesh n) := by
  intro x y hxy
  have h := scale_pos n
  unfold mesh
  refine mul_le_mul_of_nonneg_left ?_ h.le
  exact_mod_cast Int.floor_le_floor (div_le_div_of_nonneg_right hxy h.le)

/-- The mesh value is locally constant to the right. -/
theorem mesh_eq_of_near (n : ℕ) {x y : ℝ} (hxy : x ≤ y) (hy : y < mesh n x + scale n) :
    mesh n y = mesh n x := by
  have h := scale_pos n
  have : ⌊y / scale n⌋ = ⌊x / scale n⌋ := by
    rw [Int.floor_eq_iff]
    constructor
    · exact (Int.floor_le _).trans (div_le_div_of_nonneg_right hxy h.le)
    · rw [div_lt_iff₀ h]
      unfold mesh at hy
      linarith
  unfold mesh
  rw [this]

/-- The true coarser mesh point is one of the two candidates of the node with `j = 1, 2`. -/
theorem mesh_parent (n : ℕ) (x : ℝ) :
    mesh n x = mesh n (mesh (n + 1) x) ∨
      mesh n x = mesh n (mesh (n + 1) x + scale (n + 1)) := by
  have h1 := mesh_le (n + 1) x
  have h2 := lt_mesh_add (n + 1) x
  have h3 := (scale_succ_bounds n).1
  have h4 := scale_pos (n + 1)
  rcases lt_or_ge (mesh (n + 1) x + scale (n + 1)) (mesh n x + scale n) with h | h
  · right
    exact (mesh_eq_of_near n h2.le h).symm
  · left
    refine mesh_eq_of_near n h1 ?_
    have := lt_mesh_add n (mesh (n + 1) x)
    by_contra hcon
    push Not at hcon
    have h5 : mesh n (mesh (n + 1) x) + scale n ≤ mesh n x := by
      have hx : mesh n (mesh (n + 1) x) + scale n ≤ x := hcon
      have hy := mesh_mono n hx
      refine le_trans ?_ hy
      have e : mesh n (mesh n (mesh (n + 1) x) + scale n) = mesh n (mesh (n + 1) x) + scale n := by
        have hs := (scale_pos n).ne'
        unfold mesh
        rw [show (scale n * (⌊scale (n + 1) * (⌊x / scale (n + 1)⌋ : ℤ) / scale n⌋ : ℤ) + scale n)
          / scale n = ((⌊scale (n + 1) * (⌊x / scale (n + 1)⌋ : ℤ) / scale n⌋ + 1 : ℤ) : ℝ) by
            push_cast; field_simp, Int.floor_intCast]
        push_cast; ring
      exact e.ge
    linarith

@[simp] theorem boxCenter_re (n : ℕ) (x : ℝ) : (boxCenter n x).re = x := by simp [boxCenter]
@[simp] theorem boxCenter_im (n : ℕ) (x : ℝ) : (boxCenter n x).im = 4 * scale n := by
  simp [boxCenter]
@[simp] theorem hub_re (x : ℝ) : (hub x).re = x := by simp [hub]
@[simp] theorem hub_im (x : ℝ) : (hub x).im = 1 := by simp [hub]

theorem re_close (w z : ℂ) : |w.re - z.re| ≤ dist w z := by
  rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
theorem im_close (w z : ℂ) : |w.im - z.im| ≤ dist w z := by
  rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _

theorem ann_box_subset (n : ℕ) {X : ℝ} (hX : X ∈ Icc (-1 : ℝ) 1) :
    ann (boxCenter n X) (scale n) ⊆ coarseBox := by
  rintro w ⟨-, hw⟩
  have h1 := abs_le.mp ((re_close w (boxCenter n X)).trans hw.le)
  have h2 := abs_le.mp ((im_close w (boxCenter n X)).trans hw.le)
  rw [boxCenter_re] at h1
  rw [boxCenter_im] at h2
  have h3 := scale_pos n
  have h4 := (scale_le_zero n).trans scale_zero_bounds.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hX.1, hX.2, h1.1, h1.2, h2.1, h2.2]

theorem ann_hub_subset {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ann (hub x) (1 / 4) ⊆ coarseBox := by
  rintro w ⟨-, hw⟩
  have h1 := abs_le.mp ((re_close w (hub x)).trans hw.le)
  have h2 := abs_le.mp ((im_close w (hub x)).trans hw.le)
  rw [hub_re] at h1
  rw [hub_im] at h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2, h1.1, h1.2, h2.1, h2.2]

theorem connectorBox_subset (n : ℕ) {X : ℝ} (hX : X ∈ Icc (-1 : ℝ) 1) :
    connectorBox (n + 1) X ⊆ coarseBox := by
  rintro w ⟨h1, h2, h3⟩
  have h1 := abs_lt.mp h1
  have h4 := scale_pos (n + 1)
  have h5 := scale_small n
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hX.1, hX.2, h1.1, h1.2]

theorem terminal_near (n : ℕ) {X : ℝ} {w : ℂ} (hw : w ∈ terminal n X) :
    dist w (boxCenter n X) ≤ scale n := by
  have := Metric.mem_closedBall.mp hw
  linarith [scale_pos n]

theorem terminal_im (n : ℕ) {X : ℝ} {w : ℂ} (hw : w ∈ terminal n X) :
    (15 / 4) * scale n ≤ w.im ∧ w.im ≤ (17 / 4) * scale n := by
  have := abs_le.mp ((im_close w (boxCenter n X)).trans (Metric.mem_closedBall.mp hw))
  rw [boxCenter_im] at this
  constructor <;> linarith [this.1, this.2]

theorem terminal_far_fine (n : ℕ) {X Y : ℝ} {w : ℂ} (hw : w ∈ terminal n Y) :
    2 * scale (n + 1) ≤ dist w (boxCenter (n + 1) X) := by
  have h1 := (terminal_im n hw).1
  have h2 := (le_abs_self _).trans (im_close w (boxCenter (n + 1) X))
  rw [boxCenter_im] at h2
  linarith [(scale_succ_bounds n).1, scale_pos (n + 1)]

theorem terminal_far_coarse (n : ℕ) {X Y : ℝ} {w : ℂ} (hw : w ∈ terminal (n + 1) X) :
    2 * scale n ≤ dist w (boxCenter n Y) := by
  have h1 := (terminal_im (n + 1) hw).2
  have h2 := (neg_le_abs _).trans (im_close w (boxCenter n Y))
  rw [boxCenter_im] at h2
  linarith [(scale_succ_bounds n).1, scale_pos (n + 1)]

theorem terminal_far_hub {X x : ℝ} {w : ℂ} (hw : w ∈ terminal 0 X) :
    2 * (1 / 4 : ℝ) ≤ dist w (hub x) := by
  have h1 := (terminal_im 0 hw).2
  have h2 := (neg_le_abs _).trans (im_close w (hub x))
  rw [hub_im] at h2
  linarith [scale_zero_bounds.2]

theorem hubTerminal_near {x : ℝ} {w : ℂ} (hw : w ∈ hubTerminal x) :
    dist w (hub x) ≤ 1 / 4 := by
  have := Metric.mem_closedBall.mp hw
  linarith

theorem hubTerminal_far {X x : ℝ} {w : ℂ} (hw : w ∈ hubTerminal x) :
    2 * scale 0 ≤ dist w (boxCenter 0 X) := by
  have h1 := abs_le.mp ((im_close w (hub x)).trans (Metric.mem_closedBall.mp hw))
  have h2 := (le_abs_self _).trans (im_close w (boxCenter 0 X))
  rw [boxCenter_im] at h2
  rw [hub_im] at h1
  linarith [scale_zero_bounds.2, h1.1]

theorem mesh_range (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    mesh n x ∈ Icc (-1 : ℝ) 1 := by
  have h1 := mesh_le n x
  have h2 := lt_mesh_add n x
  have h3 := (scale_le_zero n).trans scale_zero_bounds.2
  constructor <;> linarith [hx.1, hx.2]

theorem coarse_index {x : ℝ} (hx : x ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    ⌊x / scale 0⌋ ∈ Finset.Icc (-30 : ℤ) 30 := by
  have h := scale_pos 0
  have hs := scale_zero_bounds.1
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor, le_div_iff₀ h]; push_cast; linarith [hx.1]
  · have : x / scale 0 ≤ 30 := by rw [div_le_iff₀ h]; linarith [hx.2]
    exact_mod_cast (Int.floor_le _).trans this

end CriticalFK.P120
