import CriticalFK.P1164Area
import CriticalFK.P594Key
import CriticalFK.P322Ratios
import CriticalFK.P534Placed

/-! P1906: at exact size the areas of the two root disks add up to one. So the tree is known when the area of the blue root is erased. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 P594 S03

/-- The tree without the area of the blue root. -/
def eraseRoot (t : S12.PrimaryInput) : S12.PrimaryInput := fun a => if a = [] then setArea 0 (t a) else t a

/-- The area of the blue root is put back; the two areas add up to one. -/
def restoreRoot (t : S12.PrimaryInput) : S12.PrimaryInput := fun a => if a = [] then setArea (1 - nodeArea (t [0])) (t a) else t a

theorem eraseRoot_continuous : Continuous eraseRoot := by
  refine continuous_pi fun a => ?_
  unfold eraseRoot
  by_cases h : a = []
  · simp only [h, ite_true]
    exact continuous_setArea.comp (continuous_const.prodMk (continuous_apply []))
  · simp only [h, ite_false]; exact continuous_apply a

theorem restoreRoot_measurable : Measurable restoreRoot := by
  refine measurable_pi_iff.2 fun a => ?_
  unfold restoreRoot
  by_cases h : a = []
  · simp only [h, ite_true]
    exact continuous_setArea.measurable.comp ((measurable_const.sub (measurable_area [0])).prodMk (measurable_pi_apply []))
  · simp only [h, ite_false]; exact measurable_pi_apply a

theorem restore_erase {t : S12.PrimaryInput} (h : nodeArea (t []) + nodeArea (t [0]) = 1) : restoreRoot (eraseRoot t) = t := by
  funext a
  unfold restoreRoot
  by_cases ha : a = []
  · subst ha
    have e : eraseRoot t [0] = t [0] := rfl
    have h1 : nodeArea (t [0]) ≠ ⊤ := fun h' => by rw [h', add_top] at h; exact ENNReal.top_ne_one h
    rw [ite_eq_left rfl, e, ← h, ENNReal.add_sub_cancel_right h1]
    show setArea _ (setArea 0 (t [])) = _
    rw [setArea_setArea, setArea_nodeArea]
  · rw [ite_eq_right ha]; exact ite_eq_right ha

/-- The area unit of the map with n + 1 edges. -/
theorem unit_one : Tendsto (fun n : ℕ => pairAreaUnit (unitScale n) * (2 * ((n : ℝ) + 1))) atTop (𝓝 1) := by
  have h1 := (P322.log_B.comp (tendsto_add_atTop_nat 1)).pow 2 |>.const_mul 4
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  have hl : Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have e : (4 : ℝ) * (1 / 2) ^ 2 = 1 := by norm_num
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [hB.eventually_ge_atTop 2, hl.eventually_gt_atTop 0] with n h2 h3
  have hP : unitScale n = B (n+1) := max_eq_right h2
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hs : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt hn.le
  have hs0 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  rw [hP]
  simp only [Function.comp, pairAreaUnit]
  have hb : B (n+1) ^ 2 = (2 / Real.pi) ^ 2 * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [B, mul_pow, mul_pow, hs]
  rw [hb]
  have hc : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hc]
  have hpi := Real.pi_ne_zero
  have h3' := h3.ne'
  have hn' := hn.ne'
  field_simp
  ring

section total
variable {x : ℕ → PalmSample} {n : ℕ → ℕ} {t : S12.PrimaryInput}

/-- The perimeter of the blue root stays bounded in units of the scale. -/
theorem blue_bounded (hn : Tendsto n atTop atTop)
    (h : Tendsto (fun j => finitePrimary (x j) (unitScale (n j)) (pairAreaUnit (unitScale (n j))) []) atTop (𝓝 (t [])))
    (hcut : ∀ j, ∃ pair, embeddedCut (markedLoop (x j)) = some pair) :
    ∃ F : ℕ → ℝ, ∃ s, Tendsto F atTop (𝓝 s) ∧ ∀ᶠ j in atTop, (palmBlue (x j) : ℝ) / unitScale (n j) ≤ F j := by
  have hP : Tendsto (fun j => unitScale (n j)) atTop atTop := P534.unitScale_tendsto.comp hn
  have hcall : ∀ j, ∃ c, finiteCaller (x j) [] = some c ∧ c.disk.filling.1 = palmBlue (x j) := fun j => by
    obtain ⟨pair, hp⟩ := hcut j
    exact ⟨freshCaller (x j).2.1 pair.1 true, by simp [finiteCaller, hp], (P874.central_split _ hp).2.1⟩
  cases hv : t [] with
  | inl u =>
    rw [hv] at h
    have h1 : ∀ᶠ j in atTop, finitePrimary (x j) (unitScale (n j)) (pairAreaUnit (unitScale (n j))) [] ∈ range Sum.inl :=
      h.eventually (isOpen_range_inl.mem_nhds ⟨u, rfl⟩)
    obtain ⟨j, w, hw⟩ := h1.exists
    obtain ⟨c, hc, -⟩ := hcall j
    simp only [finitePrimary, hc] at hw
    cases hw
  | inr v =>
    rw [hv] at h
    have hc0 : Continuous (Sum.elim (fun _ => v) id : Unit ⊕ S12.PrimaryNode → S12.PrimaryNode) := continuous_const.sumElim continuous_id
    have hlim := (hc0.tendsto _).comp h
    have hc1 : Continuous (fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1) := by fun_prop
    have hat : ContinuousAt (fun t => v.2.2.2.2.2.2.1 t) 0 := by
      have hr : ContinuousWithinAt (fun t => v.2.2.2.2.2.2.1 t) (Ioi 0) 0 := v.2.2.2.2.2.2.1.cadlag.1 0
      have h0 : Ici (0:ℝ≥0) = univ := by ext; simp
      rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
    have hpath := P661.tendsto_eval ((hc1.tendsto _).comp hlim) hat
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
    have hup := ((h0.tendsto _).comp hpath).add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hP)
    refine ⟨_, _, hup, ?_⟩
    filter_upwards [hP.eventually_gt_atTop 1] with j hj
    obtain ⟨c, hc, hb⟩ := hcall j
    rw [← hb]
    exact (P874.node_length hc hj _ v).2

/-- **The two root areas add up to one.** -/
theorem total_one (hn : Tendsto n atTop atTop) (hs : ∀ j, (x j).1 = n j)
    (h : ∀ A, Tendsto (fun j => finitePrimary (x j) (unitScale (n j)) (pairAreaUnit (unitScale (n j))) A) atTop (𝓝 (t A)))
    (hcut : ∀ j, ∃ pair, embeddedCut (markedLoop (x j)) = some pair)
    (hsplit : ∀ j, diskSize [] (x j) + diskSize [0] (x j) + (palmBlue (x j) + palmRed (x j)) = sphereSize (x j))
    (hwin : ∀ j, palmRed (x j) ≤ 2 * palmBlue (x j)) : nodeArea (t []) + nodeArea (t [0]) = 1 := by
  have hP : Tendsto (fun j => unitScale (n j)) atTop atTop := P534.unitScale_tendsto.comp hn
  obtain ⟨F, s, hF, hle⟩ := blue_bounded hn (h []) hcut
  set u : ℕ → ℝ := fun j => pairAreaUnit (unitScale (n j)) with hu
  have hring : Tendsto (fun j => u j * ((palmBlue (x j) + palmRed (x j) : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 := ((P1161.unit_small.comp hP).mul hF).const_mul 3
    rw [zero_mul, mul_zero] at h1
    refine squeeze_zero' (.of_forall fun j => mul_nonneg (P1161.unit_nonneg _) (Nat.cast_nonneg _)) ?_ h1
    filter_upwards [hle] with j hj
    have h2 : ((palmBlue (x j) + palmRed (x j) : ℕ) : ℝ) ≤ 3 * palmBlue (x j) := by
      exact_mod_cast (by have := hwin j; omega : palmBlue (x j) + palmRed (x j) ≤ 3 * palmBlue (x j))
    have h3 : 0 < unitScale (n j) := unitScale_pos _
    have h4 : (palmBlue (x j) : ℝ) ≤ F j * unitScale (n j) := (div_le_iff₀ h3).1 hj
    calc _ ≤ u j * (3 * (F j * unitScale (n j))) := mul_le_mul_of_nonneg_left (by linarith) (P1161.unit_nonneg _)
      _ = _ := by simp only [Function.comp, hu]; ring
  have hdisk : ∀ a, Tendsto (fun j => ENNReal.ofReal (u j * (diskSize a (x j) : ℝ))) atTop (𝓝 (nodeArea (t a))) := fun a =>
    ((continuous_nodeArea.tendsto _).comp (h a)).congr fun j => finite_nodeArea _ _ _ _
  have harea : Tendsto (fun j => u j * (2 * ((n j : ℝ) + 1))) atTop (𝓝 1) := unit_one.comp hn
  have hsum := (ENNReal.continuous_ofReal.tendsto _).comp (harea.sub hring)
  rw [sub_zero, ENNReal.ofReal_one] at hsum
  refine (tendsto_nhds_unique (hsum.congr fun j => ?_) ((hdisk []).add (hdisk [0]))).symm
  have h2 : ((diskSize [] (x j) : ℝ) + diskSize [0] (x j)) + ((palmBlue (x j) + palmRed (x j) : ℕ) : ℝ) = 2 * ((n j : ℝ) + 1) := by
    have := hsplit j
    unfold sphereSize at this
    rw [hs j] at this
    exact_mod_cast this
  rw [← ENNReal.ofReal_add (mul_nonneg (P1161.unit_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg (P1161.unit_nonneg _) (Nat.cast_nonneg _))]
  simp only [Function.comp]
  congr 1
  rw [← h2]
  simp only [hu]
  ring

end total
end CriticalFK.P1906
#print axioms CriticalFK.P1906.total_one
