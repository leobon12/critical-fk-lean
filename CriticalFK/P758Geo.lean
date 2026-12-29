import CriticalFK.P621Disk
import CriticalFK.P607Charts
import CriticalFK.P88Fields
import MoT.S24N1DA
import MoT.S15O1
import MoT.S15O3D

/-! P758: the field in the half-plane and the mark are determined by the field seen from the mark and by the far end of the strip.
Two marks with the same far end give charts which differ by a dilation `r` of the half-plane (`dilation`); the field is determined off the mark
(`MoT.S15O1.field_unique`); the strict maximum of the radial part at 0 gives `r = 1` (`MoT.S24N1D.top_rigid`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P758
open S04 S49
attribute [local irreducible] chg

/-! ### The Möbius maps -/

theorem ne_of {z : ℂ} (hz : ‖z‖ < 1) :
    1 + z ≠ 0 ∧ 1 - z ≠ 0 ∧ 1 + star z ≠ 0 ∧ 1 - star z ≠ 0 := by
  have hs : ‖star z‖ < 1 := by simpa using hz
  refine ⟨P607.plus_ne hz, ?_, P607.plus_ne hs, ?_⟩
  · have := P607.plus_ne (z := -z) (by simpa using hz)
    rwa [← sub_eq_add_neg] at this
  · have := P607.plus_ne (z := -star z) (by simpa using hz)
    rwa [← sub_eq_add_neg] at this

theorem farEnd_norm {z : ℂ} (hz : ‖z‖ < 1) : ‖farEnd z‖ = 1 := by
  obtain ⟨h1, h2, -, -⟩ := ne_of hz
  have e1 : ‖1 + star z‖ = ‖1 + z‖ := by rw [← norm_star (1 + z)]; simp
  have e2 : ‖1 - star z‖ = ‖1 - z‖ := by rw [← norm_star (1 - z)]; simp
  unfold farEnd
  rw [norm_div, norm_neg, norm_mul, norm_mul, e1, e2, mul_comm]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h2))

theorem farEnd_root {z : ℂ} (hz : ‖z‖ < 1) : rootMap z (farEnd z) = 1 := by
  obtain ⟨h1, -, h3, h4⟩ := ne_of hz
  refine farEnd_spec h1 h4 h3 fun h => ?_
  have h5 : ‖star z * z‖ = 1 := by rw [← sub_eq_zero.1 h]; simp
  rw [norm_mul, norm_star] at h5
  nlinarith [norm_nonneg z]

/-- The point `z` in the right half-plane. -/
def side (z : ℂ) : ℂ := (1 + z) / (1 - z)

theorem side_star (z : ℂ) : star (side z) = (1 + star z) / (1 - star z) := by
  unfold side; simp

theorem side_re {z : ℂ} (hz : ‖z‖ < 1) : 0 < (side z).re := by
  obtain ⟨-, h2, -, -⟩ := ne_of hz
  have h3 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 h2
  have h4 : z.re * z.re + z.im * z.im < 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    rw [h]; nlinarith [norm_nonneg z]
  unfold side
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ h3
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.one_im]
  nlinarith

theorem side_inj {z z' : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1) (h : side z = side z') : z = z' := by
  have h1 := (ne_of hz).2.1
  have h2 := (ne_of hz').2.1
  unfold side at h
  rw [div_eq_div_iff h1 h2] at h
  linear_combination h / 2

theorem farEnd_side {z : ℂ} (hz : ‖z‖ < 1) : farEnd z = -(star (side z) / side z) := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_of hz
  rw [side_star]
  unfold farEnd side
  field_simp

theorem uncayley_rootMap {z u : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ < 1) :
    uncayley (rootMap z u) = Complex.I * star (side z) * (1 - u) / (u - farEnd z) := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_of hz
  have hw : ‖rootMap z u‖ < 1 := by
    rw [← P607.fromPoint_map hz]; exact P88.mem_disk.1 ((P88.conf_aut _).maps (P88.mem_disk.2 hu))
  have h5 : 1 - rootMap z u ≠ 0 := (ne_of hw).2.1
  have hd : 1 + star z * (-(1 + z) / (1 + star z)) * u ≠ 0 := by
    intro h
    have hr : ‖star z * (-(1 + z) / (1 + star z)) * u‖ = 1 := by
      rw [show star z * (-(1 + z) / (1 + star z)) * u = -1 by linear_combination h]; simp
    have e1 : ‖1 + star z‖ = ‖1 + z‖ := by rw [← norm_star (1 + z)]; simp
    rw [norm_mul, norm_mul, norm_div, norm_neg, e1, div_self (norm_ne_zero_iff.2 h1), norm_star, mul_one] at hr
    nlinarith [norm_nonneg z, norm_nonneg u]
  have h6 : u - farEnd z ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, farEnd_norm hz] at hu; exact lt_irrefl _ hu
  have e : uncayley (rootMap z u) * (1 - rootMap z u) = Complex.I * (1 + rootMap z u) := by
    unfold uncayley; exact div_mul_cancel₀ _ h5
  refine mul_right_cancel₀ h5 (e.trans ?_)
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff h6, side_star]
  have er : rootMap z u * (1 + star z * (-(1 + z) / (1 + star z)) * u) = z + -(1 + z) / (1 + star z) * u := by
    unfold S49.rootMap; exact div_mul_cancel₀ _ hd
  refine mul_right_cancel₀ hd ?_
  have e1 : (1 - rootMap z u) * (1 + star z * (-(1 + z) / (1 + star z)) * u) =
      (1 + star z * (-(1 + z) / (1 + star z)) * u) - (z + -(1 + z) / (1 + star z) * u) := by rw [← er]; ring
  have e2 : (1 + rootMap z u) * (1 + star z * (-(1 + z) / (1 + star z)) * u) =
      (1 + star z * (-(1 + z) / (1 + star z)) * u) + (z + -(1 + z) / (1 + star z) * u) := by rw [← er]; ring
  calc _ = Complex.I * ((1 + star z) / (1 - star z)) * (1 - u) *
        ((1 - rootMap z u) * (1 + star z * (-(1 + z) / (1 + star z)) * u)) := by ring
    _ = Complex.I * ((1 + rootMap z u) * (1 + star z * (-(1 + z) / (1 + star z)) * u)) * (u - farEnd z) := by
        rw [e1, e2]; unfold farEnd; field_simp; ring
    _ = _ := by ring

/-- **Two marks with the same far end**: the charts differ by a dilation of the half-plane. -/
theorem dilation {z z' : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1) (h : farEnd z = farEnd z') :
    ∃ r : ℝ, 0 < r ∧ (∀ u, ‖u‖ < 1 → uncayley (rootMap z' u) = r * uncayley (rootMap z u)) ∧ (r = 1 → z = z') := by
  have p := side_re hz
  have p' := side_re hz'
  have n : side z ≠ 0 := fun h => by rw [h] at p; exact lt_irrefl _ p
  have n' : side z' ≠ 0 := fun h => by rw [h] at p'; exact lt_irrefl _ p'
  have e := h
  rw [farEnd_side hz, farEnd_side hz', neg_inj, div_eq_div_iff n n'] at e
  have hc : (starRingEnd ℂ) (side z' / side z) = side z' / side z := by
    rw [map_div₀, div_eq_div_iff ((map_ne_zero _).2 n) n]
    change star (side z') * side z = side z' * star (side z)
    rw [← e, mul_comm]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 hc
  have hs : side z' = r * side z := by rw [← hr, div_mul_cancel₀ _ n]
  have hpos : 0 < r := by
    rw [hs, Complex.re_ofReal_mul] at p'
    exact pos_of_mul_pos_left p' p.le
  refine ⟨r, hpos, fun u hu => ?_, fun h1 => side_inj hz hz' ?_⟩
  · rw [uncayley_rootMap hz hu, uncayley_rootMap hz' hu, ← h, hs, star_mul']
    have : star (r : ℂ) = r := Complex.conj_ofReal r
    rw [this]; ring
  · rw [hs, h1, Complex.ofReal_one, one_mul]

/-! ### The field off the mark -/

def half (z : ℂ) : ℂ → ℂ := fun u => uncayley (rootMap z u)

theorem points_p {u : ℂ} : u ∈ points pWin ↔ 0 < ‖u‖ ∧ ‖u‖ < 1 := by
  have h : IsOpen (ring 0) := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  show u ∈ interior (ring 0) ↔ _
  rw [h.interior_eq]; rfl

theorem conf_half {z : ℂ} (hz : ‖z‖ < 1) : Conf (half z) pWin hWin := P88.conf_uncayley.comp (P607.conf_rootMap hz)

theorem open_off (w : ℂ) : IsOpen (points hWin \ {w}) := hWin.isOpen.sdiff isClosed_singleton

theorem off_le (w : ℂ) : win (points hWin \ {w}) ≤ hWin := fun _ hu => (interior_subset hu).1

theorem thin_point (w : ℂ) : S15O1.IsThin hWin {w} := by
  refine ⟨open_off w, ?_⟩
  refine lt_of_le_of_lt (dimH_mono inter_subset_right) ?_
  rw [dimH_singleton]
  exact ENNReal.ofReal_pos.2 (by norm_num)

/-- The field is recovered off the mark. -/
theorem recover {z : ℂ} (hz : ‖z‖ < 1) (H : HField) :
    restrictField (win (points hWin \ {uncayley z})) H =
      chg 2 (win (points hWin \ {uncayley z})) (fun w => autMap (P607.toPoint z hz) (S04.cayley w)) (chg 2 pWin (half z) H) := by
  have hd : ∀ w ∈ points (win (points hWin \ {uncayley z})), w ∈ points hWin ∧ w ≠ uncayley z := fun w hw => by
    have h : w ∈ points hWin \ {uncayley z} := interior_subset hw
    exact ⟨h.1, h.2⟩
  have hg0 : Conf (fun w => autMap (P607.toPoint z hz) (S04.cayley w)) (win (points hWin \ {uncayley z})) dWin :=
    S03S2.conf_mono ((P88.conf_aut _).comp P88.conf_cayley) (off_le _)
  have hback : ∀ w ∈ points hWin, half z (autMap (P607.toPoint z hz) (S04.cayley w)) = w := fun w hw => by
    have h1 : ‖S04.cayley w‖ < 1 := P88.mem_disk.1 (P88.conf_cayley.maps hw)
    have h2 : autMap (P607.fromPoint z hz) (autMap (P607.toPoint z hz) (S04.cayley w)) = S04.cayley w := P88.autI_autMap _ h1.le
    rw [half, ← P607.fromPoint_map hz, h2]
    exact P88.uncayley_cayley (le_of_lt hw)
  have hg : Conf (fun w => autMap (P607.toPoint z hz) (S04.cayley w)) (win (points hWin \ {uncayley z})) pWin := by
    refine ⟨hg0.diff, hg0.inj, fun w hw => points_p.2 ⟨norm_pos_iff.2 fun h0 => (hd w hw).2 ?_, P88.mem_disk.1 (hg0.maps hw)⟩⟩
    have h := hback w (hd w hw).1
    rw [h0, half, ← P607.fromPoint_map hz, P607.fromPoint_zero] at h
    exact h.symm
  rw [chg_comp 2 (conf_half hz) hg, ← S03S2.chg_incl 2 (off_le _)]
  exact S03S2.chg_congr' 2 (fun w hw => (hback w (hd w hw).1).symm) H

/-- **The field and the mark are determined** by the far end and the field seen from the mark. -/
theorem rigid {z z' : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1) (h : farEnd z = farEnd z') {H H' : HField}
    (t : S24N1D.Top 2 H) (t' : S24N1D.Top 2 H') (n : NegSobolev (1 / 8) H) (n' : NegSobolev (1 / 8) H')
    (e : chg 2 pWin (half z) H = chg 2 pWin (half z') H') : z = z' ∧ H = H' := by
  obtain ⟨r, hr, h1, h2⟩ := dilation hz hz' h
  have hm := conf_mul_half hr
  have e1 : chg 2 pWin (half z') H' = chg 2 pWin (half z) (S06P9.dl 2 r H') := by
    unfold S06P9.dl
    rw [chg_comp 2 hm (conf_half hz)]
    exact S03S2.chg_congr' 2 (fun u hu => h1 u (points_p.1 hu).2) H'
  have e2 : S06P9.dl 2 r H' = H := by
    refine S15O1.field_unique (thin_point (uncayley z)) n (S15O3.chg_neg 2 hm (by norm_num) (by norm_num) n') ?_
    rw [recover hz, recover hz, ← e1, e]
  have h3 : Real.log r = 0 := by
    refine S24N1D.top_rigid (γ := 2) t' ?_
    rw [Real.exp_log hr, e2]; exact t
  have h4 : r = 1 := by rw [← Real.exp_log hr, h3, Real.exp_zero]
  refine ⟨h2 h4, ?_⟩
  rw [← e2, h4]
  unfold S06P9.dl
  refine (S03S2.chg_congr' 2 (g := id) (fun u _ => ?_) H').trans (chg_id 2 H')
  simp [mulChart]

end CriticalFK.P758
