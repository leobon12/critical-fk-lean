import CriticalFK.P1702Ready
import CriticalFK.P191Comparison
import CriticalFK.P495CutArea

/-! P1702: numbers at one good sample: lengths, areas, the unit, the scale against `S03.B`, degree and filling areas. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1702
open I01 S48 P1637 P594

/-- `B n / P` when the area unit at P, times 2n, converges. -/
theorem scale_limit {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {n : ℕ → ℕ} {h : ℝ}
    (hW : Tendsto (fun j => pairAreaUnit (P j) * (2 * (n j : ℝ))) atTop (𝓝 (Real.exp (2 * h)))) :
    Tendsto (fun j => S03.B (n j) / P j) atTop (𝓝 (Real.exp h)) := by
  have hW0 : (0 : ℝ) < Real.exp (2 * h) := Real.exp_pos _
  have hl : Tendsto (fun j => Real.log (P j)) atTop atTop := Real.tendsto_log_atTop.comp hP
  have h1 := (Real.continuous_sqrt.tendsto _).comp hW
  have e1 : Real.sqrt (Real.exp (2 * h)) = Real.exp h := by
    rw [show Real.exp (2 * h) = Real.exp h ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    exact Real.sqrt_sq (Real.exp_pos _).le
  rw [e1] at h1
  -- the quotient of the logarithms
  have h2 : Tendsto (fun j => Real.log (n j) / (2 * Real.log (P j))) atTop (𝓝 1) := by
    have a1 : Tendsto (fun j => Real.log (pairAreaUnit (P j) * (2 * (n j : ℝ))) / Real.log (P j)) atTop (𝓝 0) :=
      ((Real.continuousAt_log hW0.ne').tendsto.comp hW).div_atTop hl
    have a2 : Tendsto (fun j => Real.log (Real.log (P j)) / Real.log (P j)) atTop (𝓝 0) := by
      have := (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero.comp hl
      exact this
    have a3 : Tendsto (fun j => Real.log (Real.pi ^ 2 / 16) / Real.log (P j)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hl
    have a4 := ((((a1.add a3).sub (a2.const_mul 2)).const_mul (1/2)).const_add 1)
    simp only [add_zero, mul_zero, sub_zero] at a4
    refine a4.congr' ?_
    filter_upwards [hP.eventually_gt_atTop 1, hl.eventually_gt_atTop 0, hW.eventually (lt_mem_nhds hW0)] with j b1 b2 b3
    have b0 : 0 < P j := by linarith
    have hn : (0 : ℝ) < n j := by
      by_contra hc
      have : (n j : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
      rw [this] at b3; simp at b3
    have b4 : pairAreaUnit (P j) * (2 * (n j : ℝ)) = n j * Real.log (P j) ^ 2 * (Real.pi ^ 2 / 16)⁻¹ * (P j ^ 2)⁻¹ := by
      unfold pairAreaUnit; field_simp; ring
    have b5 : Real.log (pairAreaUnit (P j) * (2 * (n j : ℝ))) =
        Real.log (n j) + 2 * Real.log (Real.log (P j)) - Real.log (Real.pi ^ 2 / 16) - 2 * Real.log (P j) := by
      rw [b4, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul hn.ne' (by positivity), Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [b5]; field_simp; ring
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [hP.eventually_gt_atTop 1, hl.eventually_gt_atTop 0] with j b1 b2
  have b0 : 0 < P j := by linarith
  have b4 : pairAreaUnit (P j) * (2 * (n j : ℝ)) = (4 * Real.log (P j) / (Real.pi * P j)) ^ 2 * n j := by
    unfold pairAreaUnit; field_simp; ring
  simp only [Function.comp]
  rw [b4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  unfold S03.B
  field_simp; ring

section one
variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {y : Y}

/-- The area of the limit disk at A, in the unit of the sphere of total area exp(2h). -/
def limArea (Φ : FanSpace T Z) (p : ℝ × (Bool → Z)) (A : S12.Address) : ℝ :=
  (p.1 * Φ.size (p.2 (P661.sideOf A).1) (P661.sideOf A).2) ^ 2 *
    (T.disk (Φ.node (p.2 (P661.sideOf A).1) (P661.sideOf A).2)).totalArea

theorem Ready.near (h : Ready Φ x q e y) (A : S12.Address) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
    ∃ c, finiteCaller (x.primary.finite j y) A = some c ∧ CallerNear Φ ε (x.primary.scale j) (pairAreaUnit (x.primary.scale j))
      (q y).2.1 (x.primary.finite j y).2.1 (x.primary.placement y j) (S08.closureExtension (e y (P661.sideOf A).1)) c
      ((q y).2.2 (P661.sideOf A).1) (P661.sideOf A).2 True := by
  have h1 := h.placed.callers ε hε (P661.sideOf A).1 (P661.sideOf A).2
  rwa [P661.sideAddress_sideOf] at h1

theorem Ready.vol (h : Ready Φ x q e y) (A : S12.Address) :
    Tendsto (fun j => pairAreaUnit (x.primary.scale j) * (diskSize A (x.primary.finite j y) : ℝ)) atTop
      (𝓝 (limArea Φ (q y).2 A)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => (h.near A hε).mono fun j ⟨c, hc, h1⟩ => ?_
  rw [Real.dist_eq]
  have : diskSize A (x.primary.finite j y) = S03.diskVolume c.disk.filling.2 := by simp [diskSize, hc]
  rw [this]; exact h1.2.1

theorem Ready.len (h : Ready Φ x q e y) (A : S12.Address) :
    Tendsto (fun j => (diskPerimeter A (x.primary.finite j y) : ℝ) / x.primary.scale j) atTop
      (𝓝 ((q y).2.1 * Φ.size ((q y).2.2 (P661.sideOf A).1) (P661.sideOf A).2)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => (h.near A hε).mono fun j ⟨c, hc, h1⟩ => ?_
  rw [Real.dist_eq]
  have : diskPerimeter A (x.primary.finite j y) = c.disk.filling.1 := by simp [diskPerimeter, hc]
  rw [this]; exact h1.1

theorem Ready.blue (h : Ready Φ x q e y) :
    Tendsto (fun j => (palmBlue (x.primary.finite j y) : ℝ) / x.primary.scale j) atTop (𝓝 (q y).2.1) :=
  P1178.blue_tendsto h.seen.2.2.2.2.1

theorem Ready.ring (h : Ready Φ x q e y) : Tendsto (fun j => pairAreaUnit (x.primary.scale j) *
    ((palmBlue (x.primary.finite j y) + palmRed (x.primary.finite j y) : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 := ((P1161.unit_small.comp h.seen.2.1).mul h.blue).const_mul 3
  rw [zero_mul, mul_zero] at h1
  refine squeeze_zero (fun j => mul_nonneg (P1161.unit_nonneg _) (Nat.cast_nonneg _)) (fun j => ?_) h1
  have h2 : ((palmBlue (x.primary.finite j y) + palmRed (x.primary.finite j y) : ℕ) : ℝ) ≤ 3 * palmBlue (x.primary.finite j y) := by
    exact_mod_cast (by have := (h.finite j).red; omega :
      palmBlue (x.primary.finite j y) + palmRed (x.primary.finite j y) ≤ 3 * palmBlue (x.primary.finite j y))
  have h3 := (h.seen.1 j).ne'
  refine (mul_le_mul_of_nonneg_left h2 (P1161.unit_nonneg _)).trans_eq ?_
  simp only [Function.comp]; field_simp

theorem Ready.total (h : Ready Φ x q e y) :
    limArea Φ (q y).2 [] + limArea Φ (q y).2 [0] = Real.exp (2 * x.height y) := by
  have h1 := h.fits.total
  have e1 : ∀ s, (q y).2.1 ^ 2 * (rootDisk Φ (q y).2 s).totalArea = limArea Φ (q y).2 (sideAddress s []) := by
    intro s
    unfold limArea rootDisk
    cases s <;> simp [sideAddress, P661.sideOf, FanSpace.size, FanSpace.sizeFrom]
  simp only [Fintype.sum_bool, e1] at h1
  rw [add_comm]; exact h1

/-- **The unit.** -/
theorem Ready.unit (h : Ready Φ x q e y) :
    Tendsto (fun j => pairAreaUnit (x.primary.scale j) * (2 * ((x.primary.finite j y).1 + 1) : ℝ)) atTop
      (𝓝 (Real.exp (2 * x.height y))) := by
  have h1 := ((h.vol []).add (h.vol [0])).add h.ring
  rw [h.total, add_zero] at h1
  refine h1.congr fun j => ?_
  have h2 : (_ : ℕ) = _ := (h.finite j).split
  rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add, h2]
  unfold sphereSize; push_cast; rfl

theorem Ready.scaleB (h : Ready Φ x q e y) :
    Tendsto (fun j => S03.B (ST4.size (x.primary.finite j y).1) / x.primary.scale j) atTop (𝓝 (Real.exp (x.height y))) := by
  refine scale_limit h.seen.2.1 (h.unit.congr fun j => ?_)
  simp [ST4.size]

/-- Every length in the unit of the sphere. -/
theorem Ready.unitLength (h : Ready Φ x q e y) {k : ℕ → ℕ} {l : ℝ}
    (hk : Tendsto (fun j => (k j : ℝ) / x.primary.scale j) atTop (𝓝 l)) :
    Tendsto (fun j => (k j : ℝ) / S03.B (ST4.size (x.primary.finite j y).1)) atTop (𝓝 (l / Real.exp (x.height y))) := by
  refine (hk.div h.scaleB (Real.exp_pos _).ne').congr fun j => ?_
  have := (h.seen.1 j).ne'
  exact div_div_div_cancel_right₀ this _ _

theorem Ready.degree (h : Ready Φ x q e y) :
    Tendsto (fun j => (S09.markedDegree (x.finiteMarked j y) : ℝ) / S03.B (x.finiteMarked j y).1.1) atTop
      (𝓝 (S09.intrinsicLength (x.sphere y).1.1.1 (x.sphere y).2.1)) := by
  have h1 := h.unitLength h.blue
  have h2 : S09.intrinsicLength (x.sphere y).1.1.1 (x.sphere y).2.1 * Real.exp (x.height y) = (q y).2.1 := h.fits.length
  rw [← h2, mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] at h1
  exact h1

/-- The filling areas converge to the areas of the root disks. -/
theorem Ready.fillingLimit (h : Ready Φ x q e y) (side : Bool) :
    Tendsto (fun j => S09.markedFillingArea (x.finiteMarked j y) side) atTop
      (𝓝 (limArea Φ (q y).2 (sideAddress side []) / Real.exp (2 * x.height y))) := by
  have h1 := (h.vol (sideAddress side [])).div h.unit (Real.exp_pos _).ne'
  have h2 := h.ring.div h.unit (Real.exp_pos _).ne'
  rw [zero_div] at h2
  have h3 : Tendsto (fun j => S09.markedFillingArea (x.finiteMarked j y) side -
      pairAreaUnit (x.primary.scale j) * (diskSize (sideAddress side []) (x.primary.finite j y) : ℝ) /
        (pairAreaUnit (x.primary.scale j) * (2 * ((x.primary.finite j y).1 + 1) : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [h.unit.eventually (lt_mem_nhds (Real.exp_pos _))] with j hj
    have hu : pairAreaUnit (x.primary.scale j) ≠ 0 := by intro h0; rw [h0, zero_mul] at hj; exact lt_irrefl _ hj
    obtain ⟨pair, hp⟩ := (h.finite j).cut
    obtain ⟨c1, c2, c3⟩ := P1161.cut_code hp
    obtain ⟨E, hE⟩ := (h.finite j).code
    have h4 := P495.cut_fillingArea (x := x.finiteMarked j y) (c := P659.readCode (x.primary.finite j y)) ⟨_, E, hE⟩ side
    have e1 : (S03.diskVolume (codeDisk (P659.readCode (x.primary.finite j y)) side).2 : ℝ) =
        diskSize (sideAddress side []) (x.primary.finite j y) := by
      cases side
      · exact_mod_cast c1.symm
      · exact_mod_cast c2.symm
    have e2 : ((x.finiteMarked j y).1.1 : ℝ) = (x.primary.finite j y).1 + 1 := by
      change (((ST4.size (x.primary.finite j y).1 : ℕ+) : ℕ) : ℝ) = _
      simp [ST4.size]
    have e3 : (P659.readCode (x.primary.finite j y)).1.1 + (P659.readCode (x.primary.finite j y)).1.2 =
        palmBlue (x.primary.finite j y) + palmRed (x.primary.finite j y) := by rw [c3]
    rw [e1, e2, e3] at h4
    rw [Real.norm_eq_abs, mul_div_mul_left _ _ hu]
    simp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ hu]
    exact h4
  have h4 := h3.add h1
  simp only [zero_add] at h4
  exact h4.congr fun j => sub_add_cancel _ _

end one
end CriticalFK.P1702
