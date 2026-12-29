import CriticalFK.P464Word

/-! P464, `Q13_grid`, 12: piecewise constant data as sums of angles; the word `we` of the extra line; the data `uO` of the domain which remains,
in the coordinates with `V^L ↦ 0`, tip `↦ ∞`, `V^R ↦ -1`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open IGBlueprint.Lib InteractingSLE
open P25 (two two_ext lam_four sqrt_four)

/-- The angle seen from `v`, with its boundary values. -/
theorem arg_ext (v : ℝ) : IsBoundedHarmonicExtension (fun y => if y < v then Real.pi else 0) {v} fun z => (z - v).arg := by
  have h := two_ext Real.pi 0
  have h1 := h.comp_aff (a := 1) (m := -v) one_pos (g' := fun y => if y < v then Real.pi else 0) (S' := {v}) (fun x hx => by
    refine ⟨fun h => hx ?_, ?_⟩
    · have : (1 * x + -v : ℝ) = 0 := h
      show x = v; linarith
    · have : (1 * x + -v < 0) ↔ x < v := by constructor <;> intro h <;> linarith
      simp only [this])
  convert h1 using 1
  funext z
  unfold two
  have h2 : (Real.pi - 0) / Real.pi = 1 := by rw [sub_zero, div_self Real.pi_pos.ne']
  rw [h2, one_mul, add_zero]
  congr 1
  simp [FlowDilate.aff, sub_eq_add_neg]

/-- A sum of three angles. -/
def tri (a b d k v v' : ℝ) (z : ℂ) : ℝ := a * (z - v).arg + b * z.arg + d * (z - v').arg + k

theorem tri_ext (a b d k v v' : ℝ) {g : ℝ → ℝ} {S : Set ℝ} (h : ∀ x, x ∉ S → x ≠ v ∧ x ≠ 0 ∧ x ≠ v' ∧
    g x = a * (if x < v then Real.pi else 0) + b * (if x < 0 then Real.pi else 0) + d * (if x < v' then Real.pi else 0) + k) :
    IsBoundedHarmonicExtension g S (tri a b d k v v') := by
  obtain ⟨h1, ⟨C1, hC1⟩, h3⟩ := arg_ext v
  obtain ⟨i1, ⟨C2, hC2⟩, i3⟩ := arg_ext 0
  obtain ⟨j1, ⟨C3, hC3⟩, j3⟩ := arg_ext v'
  simp only [Complex.ofReal_zero, sub_zero] at i1 hC2 i3
  refine ⟨fun z hz => ?_, ⟨|a| * C1 + |b| * C2 + |d| * C3 + |k|, fun z hz => ?_⟩, fun x hx => ?_⟩
  · have e1 := (h1 z hz).const_smul (c := a)
    have e2 := (i1 z hz).const_smul (c := b)
    have e3 := (j1 z hz).const_smul (c := d)
    have e4 : InnerProductSpace.HarmonicAt (fun _ : ℂ => k) z := InnerProductSpace.harmonicAt_const k
    exact ((e1.add e2).add e3).add e4
  · unfold tri
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) le_rfl) <;> rw [abs_mul]
    · exact mul_le_mul_of_nonneg_left (hC1 z hz) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left (hC2 z hz) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left (hC3 z hz) (abs_nonneg _)
  · obtain ⟨n1, n2, n3, e⟩ := h x hx
    rw [e]
    exact ((((h3 x n1).const_mul a).add ((i3 x n2).const_mul b)).add ((j3 x n3).const_mul d)).add_const k

theorem meas_tri (a b d k v v' : ℝ) : Measurable (tri a b d k v v') := by
  unfold tri
  exact ((((Complex.measurable_arg.comp (measurable_id.sub_const _)).const_mul a).add (Complex.measurable_arg.const_mul b)).add
    ((Complex.measurable_arg.comp (measurable_id.sub_const _)).const_mul d)).add_const k

/-! ### The extra line -/

/-- The word of the extra line. -/
def we : Word := ⟨[(-1, 1)], [(0, -1)]⟩

theorem we_legal : we.legal := by
  refine ⟨⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩, fun s r hr => ?_⟩
  · have : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [this]
  · have : we.xL i = -1 := by fin_cases i; rfl
    rw [this]; norm_num
  · have : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [this]
  · have : we.xR i = 0 := by fin_cases i; rfl
    rw [this]
  · rcases s
    · show -2 < ∑ i : Fin 1, (if |(([(-1, 1)] : Marks).get i).1| ≤ r then (([(-1, 1)] : Marks).get i).2 else 0)
      rw [Fin.sum_univ_one]; split_ifs
      · show (-2 : ℝ) < 1; norm_num
      · norm_num
    · show -2 < ∑ i : Fin 1, (if |(([(0, -1)] : Marks).get i).1| ≤ r then (([(0, -1)] : Marks).get i).2 else 0)
      rw [Fin.sum_univ_one]; split_ifs <;> simp

theorem we_marks {x : ℝ} : x ∈ we.marks ↔ x = 0 ∨ x = -1 := by
  have h1 : range we.xL = {-1} := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; fin_cases i; rfl
    · rintro rfl; exact ⟨(0 : Fin 1), rfl⟩
  have h2 : range we.xR = {0} := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; fin_cases i; rfl
    · rintro rfl; exact ⟨(0 : Fin 1), rfl⟩
  unfold Word.marks forceJumpSet
  rw [h1, h2]
  simp only [mem_insert_iff, mem_union, mem_singleton_iff]; tauto

theorem we_heights {x : ℝ} : we.heights 4 x = if x < -1 then -Real.pi else if x < 0 then -(Real.pi / 2) else 0 := by
  unfold Word.heights forceBoundaryData
  rw [sqrt_four]
  have e1 : ∑ i ∈ Finset.univ.filter (fun i => x < we.xL i), we.ρL i = if x < -1 then 1 else 0 := by
    rw [Finset.sum_filter]
    exact Fin.sum_univ_one (M := ℝ) fun i : Fin 1 => if x < we.xL i then we.ρL i else 0
  have e2 : ∑ i ∈ Finset.univ.filter (fun i => we.xR i ≤ x), we.ρR i = if 0 ≤ x then -1 else 0 := by
    rw [Finset.sum_filter]
    exact Fin.sum_univ_one (M := ℝ) fun i : Fin 1 => if we.xR i ≤ x then we.ρR i else 0
  rw [e1, e2]
  by_cases h1 : x < -1
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : x < 0
    · rw [ite_eq_left h2, ite_eq_left h2]; ring
    · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left (not_lt.1 h2)]; ring

/-- The data of the domain which remains: `λ`, `0`, `-λ` with jumps at `-1` and `0`. -/
def uO : ℂ → ℝ := tri 0 (1 / 2) (1 / 2) (-(Real.pi / 2)) 0 (-1)

theorem we_mean {z : ℂ} (hz : z ∈ H) : we.mean 4 z = -(Real.pi / 2) - uO z := by
  have hu := N4_1.mean_spec' 4 we
  have hv : IsBoundedHarmonicExtension (we.heights 4) we.marks (tri 0 (-(1 / 2)) (-(1 / 2)) 0 0 (-1)) := by
    refine tri_ext _ _ _ _ _ _ fun x hx => ?_
    rw [we_marks, not_or] at hx
    refine ⟨hx.1, hx.1, hx.2, ?_⟩
    rw [we_heights]
    by_cases h1 : x < -1
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (show x < 0 by linarith)]; ring
    · rw [ite_eq_right h1, ite_eq_right h1]; split_ifs <;> ring
  have hf : we.marks.Finite := ((finite_range _).union (finite_range _)).insert 0
  refine (PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension hf hv hu hz).trans ?_
  unfold uO tri; ring

theorem arg_mem' {z : ℂ} (hz : z ∈ H) (v : ℝ) : 0 < (z - v).arg ∧ (z - v).arg < Real.pi := by
  have : z - v ∈ H := by show 0 < (z - v).im; have h : 0 < z.im := hz; simpa using h
  exact P25.arg_mem this

theorem uO_le {z : ℂ} (hz : z ∈ H) : |uO z| ≤ Real.pi := by
  have h1 := P25.arg_mem hz
  have h2 := arg_mem' hz (-1)
  unfold uO tri
  refine abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-! ### The change of coordinates -/

/-- Angles of quotients. -/
theorem arg_quot {p q : ℂ} (hp : p ∈ H) (hq : q ∈ H) : (p / q).arg = p.arg - q.arg := by
  have h1 := P25.arg_mem hp
  have h2 := P25.arg_mem hq
  have hp0 : p ≠ 0 := fun h => by have : 0 < p.im := hp; rw [h] at this; simp at this
  have hq0 : q ≠ 0 := fun h => by have : 0 < q.im := hq; rw [h] at this; simp at this
  have hi : (q⁻¹).arg = -q.arg := by rw [Complex.arg_inv, ite_eq_right h2.2.ne]
  rw [div_eq_mul_inv, Complex.arg_mul hp0 (inv_ne_zero hq0) (by rw [hi]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]), hi]; ring

/-- The scale of the change of coordinates. -/
def mb (vL vR : ℝ) : ℝ := (vR⁻¹ - vL⁻¹)⁻¹

/-- The change of coordinates `vL ↦ 0`, `0 ↦ ∞`, `vR ↦ -1`. -/
def mu (vL vR : ℝ) (y : ℂ) : ℂ := mb vL vR * ((vL : ℂ)⁻¹ - y⁻¹)

/-- Its inverse. -/
def nu (vL vR : ℝ) (x : ℂ) : ℂ := ((vL : ℂ)⁻¹ - x / mb vL vR)⁻¹

section
variable {vL vR : ℝ} (hL : vL < 0) (hR : 0 < vR)
include hL hR

theorem mb_pos : 0 < mb vL vR := inv_pos.2 (by have := inv_pos.2 hR; have := inv_lt_zero.2 hL; linarith)

theorem im_inv_neg {y : ℂ} (hy : y ∈ H) : (y⁻¹).im < 0 := by
  have h : 0 < y.im := hy
  have h0 : y ≠ 0 := fun e => by rw [e] at h; simp at h
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.2 h0)

theorem nu_mem {x : ℂ} (hx : x ∈ H) : nu vL vR x ∈ H := by
  have hb := mb_pos hL hR
  have h : 0 < x.im := hx
  have h1 : ((vL : ℂ)⁻¹ - x / mb vL vR).im < 0 := by
    rw [Complex.sub_im, ← Complex.ofReal_inv, Complex.ofReal_im, Complex.div_ofReal_im]
    have := div_pos h hb; linarith
  show 0 < (nu vL vR x).im
  unfold nu
  have h0 : ((vL : ℂ)⁻¹ - x / mb vL vR) ≠ 0 := fun e => by rw [e] at h1; simp at h1
  rw [Complex.inv_im]
  exact div_pos (by linarith) (Complex.normSq_pos.2 h0)

theorem mu_mem {y : ℂ} (hy : y ∈ H) : mu vL vR y ∈ H := by
  show 0 < (mu vL vR y).im
  unfold mu
  rw [Complex.im_ofReal_mul, Complex.sub_im, ← Complex.ofReal_inv, Complex.ofReal_im]
  exact mul_pos (mb_pos hL hR) (by linarith [im_inv_neg hL hR hy])

theorem mu_nu (x : ℂ) : mu vL vR (nu vL vR x) = x := by
  have hb : (mb vL vR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mb_pos hL hR).ne'
  unfold mu nu; rw [inv_inv]; field_simp; ring

theorem nu_mu (y : ℂ) : nu vL vR (mu vL vR y) = y := by
  have hb : (mb vL vR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mb_pos hL hR).ne'
  unfold mu nu; rw [mul_div_cancel_left₀ _ hb, sub_sub_cancel, inv_inv]

theorem nu_diff : DifferentiableOn ℂ (nu vL vR) H := by
  intro x hx
  have h : nu vL vR x ≠ 0 := fun e => by
    have : 0 < (nu vL vR x).im := nu_mem hL hR hx
    rw [e] at this; simp at this
  have h0 : ((vL : ℂ)⁻¹ - x / mb vL vR) ≠ 0 := fun e => h (by unfold nu; rw [e, inv_zero])
  have h1 : DifferentiableAt ℂ (fun x : ℂ => (vL : ℂ)⁻¹ - x / mb vL vR) x := (differentiableAt_const _).sub (differentiableAt_fun_id.div_const _)
  exact (h1.inv h0).differentiableWithinAt

/-- **The data in the new coordinates.** -/
theorem uO_mu {y : ℂ} (hy : y ∈ H) : uO (mu vL vR y) = tri (1 / 2) (-1) (1 / 2) 0 vL vR y := by
  have hb := mb_pos hL hR
  have hy0 : y ≠ 0 := fun h => by have : 0 < y.im := hy; rw [h] at this; simp at this
  have hLc : (vL : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne
  have hRc : (vR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hp : ∀ v : ℝ, y - v ∈ H := fun v => by show 0 < (y - v).im; have h : 0 < y.im := hy; simpa using h
  have e1 : mu vL vR y = ((mb vL vR / -vL : ℝ) : ℂ) * (-((y - vL) / y)) := by
    unfold mu; push_cast; field_simp
  have e2 : mu vL vR y - ((-1 : ℝ) : ℂ) = ((mb vL vR / vR : ℝ) : ℂ) * ((y - vR) / y) := by
    have h1 : (mb vL vR : ℂ) * ((vL : ℂ)⁻¹ - (vR : ℂ)⁻¹) = -1 := by
      have : mb vL vR * (vL⁻¹ - vR⁻¹) = -1 := by
        have h2 : vR⁻¹ - vL⁻¹ ≠ 0 := by have := inv_pos.2 hR; have := inv_lt_zero.2 hL; linarith
        unfold mb; rw [← neg_sub vR⁻¹ vL⁻¹, mul_neg, inv_mul_cancel₀ h2]
      exact_mod_cast this
    have h2 : mu vL vR y - ((-1 : ℝ) : ℂ) = (mb vL vR : ℂ) * ((vR : ℂ)⁻¹ - y⁻¹) := by
      unfold mu
      rw [show ((-1 : ℝ) : ℂ) = (mb vL vR : ℂ) * ((vL : ℂ)⁻¹ - (vR : ℂ)⁻¹) by rw [h1]; simp]; ring
    rw [h2]; push_cast; field_simp
  have hq1 : 0 < ((y - vL) / y).arg + Real.pi ∧ ((y - vL) / y).arg < 0 := by
    have hm : mu vL vR y ∈ H := mu_mem hL hR hy
    have h3 : ((y - vL) / y).im < 0 := by
      have h4 : 0 < (mu vL vR y).im := hm
      rw [e1, Complex.im_ofReal_mul, Complex.neg_im] at h4
      have h5 : 0 < mb vL vR / -vL := div_pos hb (by linarith)
      nlinarith
    exact ⟨by linarith [Complex.neg_pi_lt_arg ((y - vL) / y)], Complex.arg_neg_iff.2 h3⟩
  have a1 : (mu vL vR y).arg = (y - vL).arg - y.arg + Real.pi := by
    rw [e1, Complex.arg_real_mul _ (div_pos hb (by linarith)), Complex.arg_neg_eq_arg_add_pi_of_im_neg (Complex.arg_neg_iff.1 hq1.2), arg_quot (hp vL) hy]
  have a2 : (mu vL vR y - ((-1 : ℝ) : ℂ)).arg = (y - vR).arg - y.arg := by
    rw [e2, Complex.arg_real_mul _ (div_pos hb hR), arg_quot (hp vR) hy]
  unfold uO tri
  rw [a1, a2]; ring

end

end CriticalFK.P464
