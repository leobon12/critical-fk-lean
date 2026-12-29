import CriticalFK.P618Moment
import CriticalFK.P618Vitali
import CriticalFK.P618Exit

/-! P618: the drop of the logarithmic conformal radius at 0 through one layer with heights `c ± π` has the law of the
exit time of `(-π, π)`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open MoT.S05M2 (cpt)
open InteractingSLE.GFF
open scoped ENNReal

namespace CriticalFK.P618
open S10

/-- The cell of 0. -/
def cell0 (U : Window) (A : Layer) : Window := cpt (P202.offL U A) 0

/-- The drop at 0. -/
def drop (U : Window) (A : Layer) : ℝ := lcr U - lcr (cell0 U A)

theorem measurable_cell0 : Measurable fun p : Window × Layer => cell0 p.1 p.2 :=
  MoT.S05M2.measurable_cpt.comp (P202.measurable_offL.prodMk measurable_const)

theorem measurable_drop : Measurable fun p : Window × Layer => drop p.1 p.2 :=
  (measurable_lcr.comp measurable_fst).sub (measurable_lcr.comp measurable_cell0)

theorem measurable_drop_right (U : Window) : Measurable (drop U) := by
  have h : Measurable fun A : Layer => ((U, A) : Window × Layer) := measurable_const.prodMk measurable_id
  have e : drop U = (fun q : Window × Layer => drop q.1 q.2) ∘ fun A : Layer => ((U, A) : Window × Layer) := rfl
  rw [e]
  exact Measurable.comp measurable_drop h

theorem isOpen_sdiff_component {O : Set ℂ} (hO : IsOpen O) (z : ℂ) : IsOpen (O \ connectedComponentIn O z) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  refine mem_of_superset (hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx.1)) fun y hy =>
    ⟨connectedComponentIn_subset _ _ hy, fun hyz => hx.2 ?_⟩
  rw [connectedComponentIn_eq hyz, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hx.1

theorem cell_eq_cell0 {U : Window} {A : Layer} {n : ℕ} (h : (0 : ℂ) ∈ points (cell U A n)) : cell U A n = cell0 U A := by
  have hi := P202.index_of_mem h
  rw [P202.cell_of_index hi] at h ⊢
  exact MoT.S05M2.cpt_eq h

/-- What happens almost surely around 0. -/
theorem good_cell {U : Window} (hU : S43.BoundedDisk U) (h0 : (0 : ℂ) ∈ points U) {c : ℝ} {P : Measure (Fld U × Layer)}
    (hP : TwoValuedCoupling U c Real.pi Real.pi P) : ∀ᵐ x ∂P, ∃ n, CellIndex U x.2 n ∧ (0 : ℂ) ∈ points (cell U x.2 n) ∧
      cell U x.2 n = cell0 U x.2 ∧ S43.BoundedDisk (cell0 U x.2) ∧ |x.2.label n - c| = Real.pi := by
  filter_upwards [zero_notMem hU.2 hP h0, hP.2.2.1] with x hx hx2
  obtain ⟨n, hn⟩ := P202.exists_cell (V := U) ⟨h0, hx⟩
  have hi := P202.index_of_mem hn
  refine ⟨n, hi, hn, cell_eq_cell0 hn, ?_, ?_⟩
  · rw [← cell_eq_cell0 hn]
    exact P38.boundedDisk_cell hU hx2.1 hx2.2.2.1 hi
  · rcases hx2.2.2.2 n hi with h | h <;> rw [h]
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos Real.pi_pos]
    · rw [add_sub_cancel_left, abs_of_pos Real.pi_pos]

theorem ker_eq {U : Window} (hU : Dsk U) {A : Layer} {n : ℕ} (hn : (0 : ℂ) ∈ points (cell U A n))
    (hC : Dsk (cell0 U A)) {c : ℝ} (hl : |A.label n - c| = Real.pi) {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall 0 δ ⊆ points U) (hB' : closedBall 0 δ ⊆ points (cell0 U A)) (t : ℝ) :
    loss U δ A = drop U A ∧ ker U c hδ hB t A = Real.exp (t ^ 2 / 2 * drop U A) * Real.cos (Real.pi * t) := by
  have e0 : points (P202.offL U A) = points U \ A.trace := P202.points_offL U A
  have h1 : loss U δ A = drop U A := by
    have hsub : points (cell0 U A) ⊆ points U \ A.trace := by
      rw [← e0]; exact MoT.S05M2.cpt_sub _ _
    have h := green_drop hU hC hsub diff_subset (by
      have := isOpen_sdiff_component (P202.offL U A).isOpen 0
      rw [show ((P202.offL U A : Window) : Set ℂ) = points U \ A.trace from e0] at this
      convert this using 2
      show connectedComponentIn (points (P202.offL U A)) 0 = _
      rw [e0]) hδ hB'
    unfold loss nv
    rw [← sub_div, h, mul_div_cancel_left₀ _ (pow_pos (mass_pos hδ) 2).ne']
    rfl
  refine ⟨h1, ?_⟩
  have h2 : ∫ w, layerMean U A w * tb hδ hB t w = A.label n * t := by
    suffices h : ∀ w, layerMean U A w * tb hδ hB t w = A.label n * tb hδ hB t w by
      simp only [h]
      rw [integral_const_mul, integral_tb]
    intro w
    by_cases hw : w ∈ points (cell U A n)
    · rw [P202.layerMean_of_mem hw]
    · have : tb hδ hB t w = 0 := by
        rw [tb_apply, P25.bump_zero_off hδ hB' w (by rwa [← cell_eq_cell0 hn]), mul_zero]
      rw [this, mul_zero, mul_zero]
  unfold ker
  rw [h1, h2, ← sub_mul]
  congr 1
  rcases (abs_eq Real.pi_pos.le).1 hl with h | h <;> rw [h]
  rw [neg_mul, Real.cos_neg]

/-- **The law of the drop.** -/
theorem exit_of_coupling {U : Window} (hU : S43.BoundedDisk U) (h0 : (0 : ℂ) ∈ points U) {c : ℝ}
    {P : Measure (Fld U × Layer)} (hP : TwoValuedCoupling U c Real.pi Real.pi P) :
    ExitLaw (P.map fun x => drop U x.2) := by
  have hprob := hP.1
  have hD := dsk_of hU h0
  have hm : Measurable fun x : Fld U × Layer => drop U x.2 := (measurable_drop_right U).comp measurable_snd
  obtain ⟨r, hr, hrB⟩ := nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds h0)
  have hδ : ∀ n : ℕ, 0 < r / ((n : ℝ) + 1) := fun n => by positivity
  have hB : ∀ n : ℕ, closedBall (0 : ℂ) (r / ((n : ℝ) + 1)) ⊆ points U := fun n =>
    (closedBall_subset_closedBall (div_le_self hr.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))).trans hrB
  have hev : ∀ᵐ x ∂P, ∀ᶠ n : ℕ in atTop, loss U (r / ((n : ℝ) + 1)) x.2 = drop U x.2 ∧
      ∀ t, ker U c (hδ n) (hB n) t x.2 = Real.exp (t ^ 2 / 2 * drop U x.2) * Real.cos (Real.pi * t) := by
    filter_upwards [good_cell hU h0 hP] with x hx
    obtain ⟨n, hi, hn, he, hb, hl⟩ := hx
    have hn' : (0 : ℂ) ∈ points (cell0 U x.2) := he ▸ hn
    obtain ⟨ε, hε, hεB⟩ := nhds_basis_closedBall.mem_iff.1 ((cell0 U x.2).isOpen.mem_nhds hn')
    have hlim : Tendsto (fun n : ℕ => r / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 1)
      exact this.congr fun n => by simp
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk
    have hh := fun t => ker_eq hD hn (dsk_of hb hn') hl (hδ k) (hB k) ((closedBall_subset_closedBall hk.le).trans hεB) t
    exact ⟨(hh 0).1, fun t => (hh t).2⟩
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hprob, ?_, ?_⟩
  · refine (ae_map_iff hm.aemeasurable measurableSet_Ici).2 ?_
    filter_upwards [hev] with x hx
    obtain ⟨n, hn, -⟩ := hx.exists
    show 0 ≤ drop U x.2
    rw [← hn]; exact loss_nonneg hU.2 (hδ n) (hB n) _
  · intro t' ht'
    rw [lintegral_map (by fun_prop) hm]
    obtain ⟨t, ht, ht3, e1, e2⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < 1 / 3 ∧ t' ^ 2 = t ^ 2 ∧ Real.cos (Real.pi * t') = Real.cos (Real.pi * t) :=
      ⟨|t'|, abs_nonneg _, ht', (sq_abs _).symm, by
        rw [← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]⟩
    rw [e2]; simp only [e1]
    set s := Real.sqrt 2 * t with hs
    have hs2 : s ^ 2 = 2 * t ^ 2 := by rw [hs, mul_pow, Real.sq_sqrt (by norm_num)]
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s < 1 / 2 := by nlinarith
    have hcs : 0 < Real.cos (Real.pi * s) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
    have hct : 0 < Real.cos (Real.pi * t) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
    have hint : ∀ u : ℝ, 0 ≤ u → u < 1 / 2 → ∀ n : ℕ,
        ∫⁻ x, ENNReal.ofReal (ker U c (hδ n) (hB n) u x.2) ∂P = 1 := fun u hu hu' n => by
      have h := ker_integral hU.2 hP (hδ n) (hB n) u
      rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ker_nonneg hU.2 hP (hδ n) (hB n) hu hu'), h.2, ENNReal.ofReal_one]
    have key := lintegral_limit (P := P) (f := fun n x => ENNReal.ofReal (ker U c (hδ n) (hB n) t x.2))
      (F := fun x => ENNReal.ofReal (Real.exp (t ^ 2 / 2 * drop U x.2)) * ENNReal.ofReal (Real.cos (Real.pi * t)))
      (B := ENNReal.ofReal (Real.cos (Real.pi * s))⁻¹)
      (fun n => (ker_integral hU.2 hP (hδ n) (hB n) t).1.1.aemeasurable.ennreal_ofReal)
      (Eventually.of_forall (hint t ht (by linarith))) ENNReal.ofReal_ne_top (Eventually.of_forall fun n => ?_) ?_
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at key
      rw [one_div, ENNReal.ofReal_inv_of_pos hct]
      exact ENNReal.eq_inv_of_mul_eq_one_left key
    · calc ∫⁻ x, ENNReal.ofReal (ker U c (hδ n) (hB n) t x.2) ^ 2 ∂P
          ≤ ∫⁻ x, ENNReal.ofReal (Real.cos (Real.pi * s))⁻¹ * ENNReal.ofReal (ker U c (hδ n) (hB n) s x.2) ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [ker_ge hP (hδ n) (hB n) hs0 (by linarith),
              ker_nonneg hU.2 hP (hδ n) (hB n) ht (by linarith)] with x h1 h2
            rw [← ENNReal.ofReal_pow h2, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_mul_eq_div, le_div_iff₀ hcs, mul_comm]
            refine le_trans (mul_le_mul_of_nonneg_left ?_ hcs.le) h1
            have h3 : ker U c (hδ n) (hB n) t x.2 ≤ Real.exp (t ^ 2 / 2 * loss U (r / ((n : ℝ) + 1)) x.2) :=
              mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
            calc _ ≤ Real.exp (t ^ 2 / 2 * loss U (r / ((n : ℝ) + 1)) x.2) ^ 2 := pow_le_pow_left₀ h2 h3 2
              _ = _ := by rw [← Real.exp_nat_mul, hs2]; congr 1; push_cast; ring
        _ = ENNReal.ofReal (Real.cos (Real.pi * s))⁻¹ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint s hs0 hs1 n, mul_one]
    · filter_upwards [hev] with x hx
      filter_upwards [hx] with n hn
      rw [hn.2 t, ENNReal.ofReal_mul (Real.exp_pos _).le]

#print axioms exit_of_coupling
end CriticalFK.P618
