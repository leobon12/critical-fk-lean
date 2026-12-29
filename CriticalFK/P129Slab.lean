import CriticalFK.P129Path
import CriticalFK.P120Geometry
import CriticalFK.S06DefsChains

/-! P129. The slab majorant with the coarse links kept in a chosen open set, and its comparison for two
metrics and two masses. All sets which it reads lie in a small half disk around `1/2`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.P120

/-- The coarse cost, with the links inside `B`. -/
def coarseIn (B : Set ℂ) (D : ℂ → ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  windingCost D (hub 0) (1 / 4) + windingCost D (hub 1) (1 / 4) +
  setCost D B (hubTerminal 0) (hubTerminal 1) +
  ∑ j ∈ Finset.Icc (-30 : ℤ) 30,
    let x := (j : ℝ) * scale 0
    windingCost D (boxCenter 0 x) (scale 0) + setCost D B (terminal 0 x) (hubTerminal 0)

def fineSup (γ θ : ℝ) (D : ℂ → ℂ → ℝ≥0∞) (m : Measure ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℚ) (_ : (x : ℝ) ∈ Icc (-1/2 : ℝ) (1/2)) (N : ℕ),
    ∑ n ∈ Finset.range N, nodeRatio γ θ D m (n + 1) (mesh (n + 1) x)

def slabIn (B : Set ℂ) (γ θ : ℝ) (D : ℂ → ℂ → ℝ≥0∞) (m : Measure ℝ) : ℝ≥0∞ :=
  coarseIn B D / m (Ioo 1 2) ^ alpha γ θ + fineSup γ θ D m

theorem slabIn_coarseBox (γ θ : ℝ) (D : ℂ → ℂ → ℝ≥0∞) (m : Measure ℝ) :
    slabIn coarseBox γ θ D m = slabMajorant γ θ D m := rfl

variable {D D' : ℂ → ℂ → ℝ≥0∞} {W B : Set ℂ} {M : ℝ≥0∞}

theorem setCost_anti {U V : Set ℂ} (h : V ⊆ U) (A C : Set ℂ) : setCost D U A C ≤ setCost D V A C :=
  le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 =>
    iInf_le_of_le ⟨p.1, fun t ht => h (p.2 t ht)⟩ (iInf_le_of_le h0 (iInf_le_of_le h1 le_rfl))

theorem coarseIn_anti {B B' : Set ℂ} (h : B' ⊆ B) : coarseIn B D ≤ coarseIn B' D := by
  unfold coarseIn
  exact add_le_add (add_le_add le_rfl (setCost_anti h _ _))
    (Finset.sum_le_sum fun j _ => add_le_add le_rfl (setCost_anti h _ _))

theorem slabIn_anti {B B' : Set ℂ} (h : B' ⊆ B) (γ θ : ℝ) (m : Measure ℝ) :
    slabIn B γ θ D m ≤ slabIn B' γ θ D m :=
  add_le_add (ENNReal.div_le_div_right (coarseIn_anti h) _) le_rfl

/-- The lengths of all paths in `W` compare. -/
def Below (W : Set ℂ) (M : ℝ≥0∞) (D D' : ℂ → ℂ → ℝ≥0∞) : Prop :=
  ∀ p : InteriorPath W, length D p.1 0 1 ≤ M * length D' p.1 0 1

theorem Below.setCost (h : Below W M D D') (h0 : M ≠ 0) (hM : M ≠ ⊤) {U : Set ℂ} (hU : U ⊆ W) (A C : Set ℂ) :
    setCost D U A C ≤ M * setCost D' U A C := by
  unfold S06.setCost
  simp only [ENNReal.mul_iInf_of_ne h0 hM]
  exact iInf_mono fun p => iInf_mono fun _ => iInf_mono fun _ => h ⟨p.1, fun t ht => hU (p.2 t ht)⟩

theorem Below.winding (h : Below W M D D') (h0 : M ≠ 0) (hM : M ≠ ⊤) {z : ℂ} {r : ℝ} (hU : ann z r ⊆ W) :
    windingCost D z r ≤ M * windingCost D' z r := by
  unfold S06.windingCost
  simp only [ENNReal.mul_iInf_of_ne h0 hM]
  exact iInf_mono fun p => iInf_mono fun _ => iInf_mono fun _ => h ⟨p.1, fun t ht => hU (p.2 t ht)⟩

/-- `W` contains all sets which the slab majorant with the coarse set `B` reads. -/
structure Reads (W B : Set ℂ) : Prop where
  box : B ⊆ W
  hub0 : ann (hub 0) (1 / 4) ⊆ W
  hub1 : ann (hub 1) (1 / 4) ⊆ W
  ann : ∀ n, ∀ X ∈ Icc (-(6 / 10) : ℝ) (6 / 10), P120.ann (boxCenter n X) (scale n) ⊆ W
  conn : ∀ n, ∀ X ∈ Icc (-(6 / 10) : ℝ) (6 / 10), connectorBox (n + 1) X ⊆ W

theorem coarse_range {j : ℤ} (hj : j ∈ Finset.Icc (-30 : ℤ) 30) :
    (j : ℝ) * scale 0 ∈ Icc (-(6 / 10) : ℝ) (6 / 10) := by
  have h := scale_zero_bounds
  rw [Finset.mem_Icc] at hj
  have h1 : (-30 : ℝ) ≤ j := by exact_mod_cast hj.1
  have h2 : (j : ℝ) ≤ 30 := by exact_mod_cast hj.2
  constructor <;> nlinarith [h.1, h.2]

theorem fine_range (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1/2 : ℝ) (1/2)) :
    mesh (n + 1) x ∈ Icc (-(508 / 1000) : ℝ) (1 / 2) := by
  have h1 := mesh_le (n + 1) x
  have h2 := lt_mesh_add (n + 1) x
  have h3 := scale_small n
  constructor <;> linarith [hx.1, hx.2]

theorem parent_range (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-(508 / 1000) : ℝ) (1 / 2)) (j : Fin 3) :
    mesh n (x + ((j : ℕ) - 1 : ℝ) * scale (n + 1)) ∈ Icc (-(6 / 10) : ℝ) (6 / 10) := by
  set y := x + ((j : ℕ) - 1 : ℝ) * scale (n + 1) with hy
  have h1 := mesh_le n y
  have h2 := lt_mesh_add n y
  have h3 := (scale_le_zero n).trans scale_zero_bounds.2
  have h4 := scale_small n
  have h5 := scale_pos (n + 1)
  have h6 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have h7 : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp j.2
  constructor <;> nlinarith [hx.1, hx.2]

theorem Below.coarse (h : Below W M D D') (h0 : M ≠ 0) (hM : M ≠ ⊤) (hR : Reads W B) :
    coarseIn B D ≤ M * coarseIn B D' := by
  unfold coarseIn
  rw [mul_add, mul_add, mul_add, Finset.mul_sum]
  refine add_le_add (add_le_add (add_le_add (h.winding h0 hM hR.hub0) (h.winding h0 hM hR.hub1))
    (h.setCost h0 hM hR.box _ _)) (Finset.sum_le_sum fun j hj => ?_)
  simp only [mul_add]
  exact add_le_add (h.winding h0 hM (hR.ann 0 _ (coarse_range hj))) (h.setCost h0 hM hR.box _ _)

theorem Below.node (h : Below W M D D') (h0 : M ≠ 0) (hM : M ≠ ⊤) (hR : Reads W B) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-(508 / 1000) : ℝ) (1 / 2)) : nodeCost D (n + 1) x ≤ M * nodeCost D' (n + 1) x := by
  have hx' : x ∈ Icc (-(6 / 10) : ℝ) (6 / 10) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  unfold nodeCost
  rw [mul_add, Finset.mul_sum]
  refine add_le_add (h.winding h0 hM (hR.ann (n + 1) _ hx')) (Finset.sum_le_sum fun j _ => ?_)
  simp only [mul_add, Nat.add_sub_cancel]
  exact add_le_add (h.winding h0 hM (hR.ann n _ (parent_range n hx j))) (h.setCost h0 hM (hR.conn n _ hx') _ _)

theorem ratio_le {a a' u u' N : ℝ≥0∞} {α : ℝ} (hα : 0 ≤ α) (ha : a ≤ M * a') (hN : N ≠ 0) (hN' : N ≠ ⊤)
    (hu : u' ≤ N * u) : a / u ^ α ≤ M * N ^ α * (a' / u' ^ α) := by
  have h1 : u' ^ α ≤ N ^ α * u ^ α := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hα]; exact ENNReal.rpow_le_rpow hu hα
  have h2 : N ^ α ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hN, hN']
  have h3 : N ^ α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα hN'
  have h4 : (u ^ α)⁻¹ ≤ N ^ α * (u' ^ α)⁻¹ := by
    calc (u ^ α)⁻¹ = N ^ α * (N ^ α * u ^ α)⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl h2) (Or.inl h3), ← mul_assoc, ENNReal.mul_inv_cancel h2 h3, one_mul]
      _ ≤ _ := mul_le_mul_right (ENNReal.inv_le_inv.2 h1) _
  calc a / u ^ α ≤ (M * a') * (N ^ α * (u' ^ α)⁻¹) := mul_le_mul' ha h4
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **Comparison of two slab majorants.** -/
theorem slabIn_le {γ θ : ℝ} (hα : 0 ≤ alpha γ θ) (h : Below W M D D') (h0 : M ≠ 0) (hM : M ≠ ⊤)
    (hR : Reads W B) {m m' : Measure ℝ} {N : ℝ≥0∞} (hN : N ≠ 0) (hN' : N ≠ ⊤)
    (hm : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 2 → m' (Ioo a b) ≤ N * m (Ioo a b)) :
    slabIn B γ θ D m ≤ M * N ^ alpha γ θ * slabIn B γ θ D' m' := by
  unfold slabIn
  rw [mul_add]
  refine add_le_add (ratio_le hα (h.coarse h0 hM hR) hN hN' (hm 1 2 (by norm_num) (by norm_num) le_rfl)) ?_
  unfold fineSup
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun k => ?_
  refine le_trans ?_ (mul_le_mul_right (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le k le_rfl))) _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have hX := fine_range n hx
  have h5 := scale_small n
  have h6 := scale_pos (n + 1)
  exact ratio_le hα (h.node h0 hM hR n hX) hN hN'
    (hm _ _ (by linarith [hX.1]) (by linarith) (by linarith [hX.2]))

/-! ### The small half disk -/

/-- The observed half disk. -/
def Vset : Set ℂ := {z | 0 < z.im ∧ dist z (1 / 2 : ℝ) < 19 / 10}

theorem isOpen_Vset : IsOpen Vset :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

theorem mem_Vset {z : ℂ} (h : 0 < z.im) (h1 : (z.re - 1 / 2) ^ 2 + z.im ^ 2 < 361 / 100) : z ∈ Vset := by
  refine ⟨h, ?_⟩
  rw [dist_eq_norm, Complex.norm_def, Real.sqrt_lt' (by norm_num), Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith

theorem reads_V {B : Set ℂ} (hB : B ⊆ Vset) : Reads Vset B := by
  have hhub : ∀ x ∈ Icc (0 : ℝ) 1, P120.ann (hub x) (1 / 4) ⊆ Vset := by
    rintro x hx w ⟨-, hw⟩
    have h1 := abs_le.mp ((re_close w (hub x)).trans hw.le)
    have h2 := abs_le.mp ((im_close w (hub x)).trans hw.le)
    rw [hub_re] at h1
    rw [hub_im] at h2
    refine mem_Vset (by linarith [h2.1]) ?_
    have h3 : (w.re - 1 / 2) ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [h1.1, hx.1]) (by linarith [h1.2, hx.2])
    have h4 : w.im ^ 2 ≤ (3 / 2) ^ 2 := sq_le_sq' (by linarith [h2.1]) (by linarith [h2.2])
    linarith
  refine ⟨hB, hhub 0 (by norm_num), hhub 1 (by norm_num), ?_, ?_⟩
  · rintro n X hX w ⟨-, hw⟩
    have h1 := abs_le.mp ((re_close w (boxCenter n X)).trans hw.le)
    have h2 := abs_le.mp ((im_close w (boxCenter n X)).trans hw.le)
    have h0 := scale_pos n
    have h5 := (scale_le_zero n).trans scale_zero_bounds.2
    rw [boxCenter_re] at h1
    rw [boxCenter_im] at h2
    refine mem_Vset (by linarith [h2.1]) ?_
    have h3 : (w.re - 1 / 2) ^ 2 ≤ (6 / 5) ^ 2 := sq_le_sq' (by linarith [h1.1, hX.1]) (by linarith [h1.2, hX.2])
    have h4 : w.im ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [h2.1]) (by linarith [h2.2])
    linarith
  · rintro n X hX w ⟨h1, h2, h3⟩
    have h1 := abs_lt.mp h1
    have h4 := scale_pos (n + 1)
    have h5 := scale_small n
    refine mem_Vset (by linarith) ?_
    have h6 : (w.re - 1 / 2) ^ 2 ≤ (159 / 100) ^ 2 :=
      sq_le_sq' (by linarith [h1.1, hX.1]) (by linarith [h1.2, hX.2])
    have h7 : w.im ^ 2 ≤ (48 / 100) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith

theorem reads_coarseBox : Reads coarseBox coarseBox := by
  have h : ∀ X ∈ Icc (-(6 / 10) : ℝ) (6 / 10), X ∈ Icc (-1 : ℝ) 1 := fun X hX =>
    ⟨by linarith [hX.1], by linarith [hX.2]⟩
  exact ⟨subset_rfl, ann_hub_subset (by norm_num), ann_hub_subset (by norm_num),
    fun n X hX => ann_box_subset n (h X hX), fun n X hX => connectorBox_subset n (h X hX)⟩

end CriticalFK.P129
