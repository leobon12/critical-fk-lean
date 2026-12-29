import CriticalFK.P213Disc
import CriticalFK.P213Model

/-! P213: lists of ordinary targets which begin at a given point; where the field off the two disks
lives in the strip; and the shape of a cell of a layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
namespace CriticalFK.P213
open IGBlueprint IGBlueprint.Lib

/-- An enumeration of the rational numbers other than `-1` which begins with `1`. -/
theorem exists_enum : ∃ e : ℕ → ℚ, Function.Injective e ∧ range e = {-1}ᶜ ∧ e 0 = 1 := by
  have hinf : Infinite ({-1}ᶜ : Set ℚ) := (Set.finite_singleton (-1 : ℚ)).infinite_compl.to_subtype
  obtain ⟨d⟩ := nonempty_denumerable ({-1}ᶜ : Set ℚ)
  let f : ℕ ≃ ({-1}ᶜ : Set ℚ) := (Denumerable.eqv _).symm
  let o : ({-1}ᶜ : Set ℚ) := ⟨1, by norm_num⟩
  let g : ℕ ≃ ({-1}ᶜ : Set ℚ) := (Equiv.swap 0 (f.symm o)).trans f
  refine ⟨fun n => (g n : ℚ), Subtype.val_injective.comp g.injective, ?_, ?_⟩
  · rw [show (fun n => (g n : ℚ)) = Subtype.val ∘ g from rfl, g.surjective.range_comp, Subtype.range_val]
  · show ((f (Equiv.swap 0 (f.symm o) 0) : ({-1}ᶜ : Set ℚ)) : ℚ) = 1
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

variable {ζ : ℂ}

theorem ac_real_inj (hζ : ‖ζ‖ = 1) {x y : ℝ} (h : ac ζ x = ac ζ y) : x = y := by
  have := congrArg (ca ζ) h
  rw [ca_ac hζ (ac_den (by simp)), ca_ac hζ (ac_den (by simp))] at this
  exact_mod_cast this

theorem continuous_ac : Continuous fun x : ℝ => ac ζ x := by
  unfold ac
  exact Continuous.div (by fun_prop) (by fun_prop) fun x => ac_den (by simp)

/-- **A dense list of targets for the source of coordinate `-ρ`, with first target at `ρ`.** -/
theorem exists_targets (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) : ∃ y : ℕ → Sph,
    S10.OrdinaryTargets dWin (pt (ac ζ (-ρ : ℝ))) y ∧ y 0 = pt (ac ζ (ρ : ℝ)) := by
  obtain ⟨e, he, hr, h0⟩ := exists_enum
  have hfr : ∀ x : ℝ, pt (ac ζ x) ∈ frontier (onSphere dWin) := fun x => by
    rw [frontier_dWin]; exact ⟨_, by simpa using ac_norm_real hζ x, rfl⟩
  refine ⟨fun n => pt (ac ζ (ρ * e n : ℝ)), ⟨hfr _, fun n m h => ?_, fun n => ⟨hfr _, fun h => ?_⟩, ?_⟩, by simp [h0]⟩
  · have := ac_real_inj hζ (OnePoint.coe_injective h)
    exact he (by exact_mod_cast mul_left_cancel₀ hρ.ne' this)
  · have := ac_real_inj hζ (OnePoint.coe_injective h)
    have h1 : (e n : ℝ) = -1 := mul_left_cancel₀ hρ.ne' (by linarith)
    have h2 : e n = -1 := by exact_mod_cast h1
    have : e n ∈ ({-1}ᶜ : Set ℚ) := hr ▸ mem_range_self n
    exact this h2
  · set R := range fun n => pt (ac ζ (ρ * e n : ℝ)) with hR
    refine Subset.antisymm (closure_minimal (range_subset_iff.2 fun n => hfr _) isClosed_frontier) ?_
    -- all real coordinates
    have hreal : ∀ x : ℝ, pt (ac ζ x) ∈ closure R := by
      have hd : Dense (range fun n => ρ * (e n : ℝ)) := by
        have h1 : Dense ((fun q : ℚ => (q : ℝ)) '' ({-1}ᶜ : Set ℚ)) := by
          exact Rat.isDenseEmbedding_coe_real.isDenseInducing.dense_image.2 (dense_compl_singleton (-1 : ℚ))
        have h2 := (Homeomorph.mulLeft₀ ρ hρ.ne').surjective.denseRange.dense_image (Homeomorph.mulLeft₀ ρ hρ.ne').continuous h1
        convert h2 using 1
        rw [← hr, ← range_comp, ← range_comp]; rfl
      intro x
      have hc : Continuous fun x : ℝ => pt (ac ζ x) := OnePoint.continuous_coe.comp continuous_ac
      have := image_closure_subset_closure_image hc (s := range fun n => ρ * (e n : ℝ))
      rw [hd.closure_eq, ← range_comp] at this
      exact this ⟨x, mem_univ _, rfl⟩
    rw [frontier_dWin]
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa using hz
    by_cases hz0 : ζ + z = 0
    · -- the point of infinite coordinate
      have hlim : Tendsto (fun n : ℕ => ac ζ ((n : ℝ) : ℂ)) atTop (𝓝 (ζ * (0 - 1) / (0 + 1))) := by
        have hi : Tendsto (fun n : ℕ => I / (((n : ℝ) + 1 : ℝ) : ℂ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
            have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            rwa [Complex.ofReal_zero] at this
          have h2 := h1.const_mul I
          rw [mul_zero] at h2
          refine h2.congr fun n => ?_
          push_cast; ring
        have hall : Tendsto (fun n : ℕ => ζ * (I / (((n : ℝ) + 1 : ℝ) : ℂ) - 1) / (I / (((n : ℝ) + 1 : ℝ) : ℂ) + 1)) atTop
            (𝓝 (ζ * (0 - 1) / (0 + 1))) :=
          ((hi.sub_const 1).const_mul ζ).div (hi.add_const 1) (by norm_num)
        have := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => ac ζ ((n : ℝ) : ℂ)) 1).1 (hall.congr fun n => ?_)
        · exact this
        · have hn : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by
            have : (0 : ℝ) < n + 1 := by positivity
            exact_mod_cast this.ne'
          have hd : I + (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := ac_den (by simp)
          have hd' : I / (((n : ℝ) + 1 : ℝ) : ℂ) + 1 = (I + (((n : ℝ) + 1 : ℝ) : ℂ)) / (((n : ℝ) + 1 : ℝ) : ℂ) := by
            field_simp
          have hd2 : I / (((n : ℝ) + 1 : ℝ) : ℂ) - 1 = (I - (((n : ℝ) + 1 : ℝ) : ℂ)) / (((n : ℝ) + 1 : ℝ) : ℂ) := by
            field_simp
          rw [hd', hd2, ac, ← mul_div_assoc, div_div_div_cancel_right₀ hn]
          push_cast; rfl
      have hz2 : z = ζ * (0 - 1) / (0 + 1) := by
        rw [show z = -ζ from by linear_combination hz0]; ring
      rw [hz2]
      exact isClosed_closure.mem_of_tendsto ((OnePoint.continuous_coe.tendsto _).comp hlim) (Eventually.of_forall fun n => hreal n)
    · have him : (ca ζ z).im = 0 := by rw [ca_im, hζ, hz1]; simp
      have : ac ζ ((ca ζ z).re : ℝ) = z := by
        rw [show (((ca ζ z).re : ℝ) : ℂ) = ca ζ z from Complex.ext (by simp) (by simp [him]), ac_ca hζ hz0]
      rw [← this]; exact hreal _

/-- Off the closed disks of radius `a s` around `±a` the strip coordinate stays in one band. -/
theorem band_of_far {ρ a s : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hs : 0 < s) {f : ℂ → ℂ}
    (hform : ∀ z ∈ H, ca ζ (f z) = ρ * (z - a) / (z + a)) {z : ℂ} (hz : z ∈ points (far a (a * s))) :
    (la ζ (f z)).re ∈ Ioo (Real.log ρ - Real.log ((2 + s) / s)) (Real.log ρ + Real.log ((2 + s) / s)) := by
  obtain ⟨hzH, h1, h2⟩ := mem_far.1 hz
  rw [mem_closedBall, not_le, dist_eq_norm] at h1 h2
  rw [sub_neg_eq_add] at h2
  have has : 0 < a * s := mul_pos ha hs
  have p1 : 0 < ‖z - a‖ := has.trans h1
  have p2 : 0 < ‖z + a‖ := has.trans h2
  have t1 : ‖z + a‖ ≤ ‖z - a‖ + 2 * a := by
    have e : z + a = (z - a) + ((2 * a : ℝ) : ℂ) := by push_cast; ring
    rw [e]; refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have t2 : ‖z - a‖ ≤ ‖z + a‖ + 2 * a := by
    have e : z - a = (z + a) - ((2 * a : ℝ) : ℂ) := by push_cast; ring
    rw [e]; refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hq : 0 < (2 + s) / s := by positivity
  rw [la_re, hform z hzH, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, ← Real.log_div hρ.ne' hq.ne',
    ← Real.log_mul hρ.ne' hq.ne']
  constructor
  · refine Real.log_lt_log (by positivity) ?_
    rw [div_lt_div_iff₀ hq p2, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hρ
    rw [← mul_div_assoc, lt_div_iff₀ hs]
    nlinarith
  · refine Real.log_lt_log (by positivity) ?_
    rw [div_lt_iff₀ p2, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hρ
    rw [div_mul_eq_mul_div, lt_div_iff₀ hs]
    nlinarith

/-- A Jordan cell is a connected set of the disc off the trace. -/
theorem cell_shape {A : S10.Layer} {n : ℕ} (hn : S10.CellIndex dWin A n)
    (hJ : S10.IsJordanWindow (S10.cell dWin A n)) :
    IsPreconnected (points (S10.cell dWin A n)) ∧ points (S10.cell dWin A n) ⊆ D \ A.trace ∧
      (points (S10.cell dWin A n)).Nonempty := by
  obtain ⟨f, hf, -⟩ := hJ.1
  have hreg := hf.1.2.1
  refine ⟨?_, ?_, image_nonempty.1 hreg.2.nonempty⟩
  · exact (P103.pt_emb.isEmbedding.isInducing.isPreconnected_image).1 hreg.2.isPreconnected
  · rw [S10.cell, ite_eq_left hn]
    refine (interior_subset.trans (connectedComponentIn_subset _ _)).trans ?_
    rw [S10.points_dWin]

end CriticalFK.P213
