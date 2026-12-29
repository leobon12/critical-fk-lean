import CriticalFK.P112Basic
import CriticalFK.P103Run
import CriticalFK.P101Chart
import CriticalFK.S05DefsStrip
import IGBlueprint.Lib.N5_4FinArg

/-! P106: for the strip marks `-1`, `1` the parent chart is the Cayley map, and the
target component of a generated branch is the Cayley image of the complement of
the Loewner hull. -/
noncomputable section
open Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P106
open CriticalFK.S05
open QuantumZipper (fwdMap fwdMapInv fwdHull)

/-- The driver on the line. -/
def drv (g : Geometry) : ℝ → ℝ := fun u => g.driver u.toNNReal

/-- The branch is a Loewner chain with its generating trace. -/
structure Gen (g : Geometry) : Prop where
  tame : P103.Tame g
  full0 : g.full 0 = 0
  cont : Continuous g.driver
  zero : g.driver 0 = 0
  gen : InteractingSLE.IsGeneratingTrace g.driver ⊤ g.full

theorem Gen.drv_cont {g : Geometry} (hg : Gen g) : Continuous (drv g) :=
  hg.cont.comp continuous_real_toNNReal
theorem Gen.drv_zero {g : Geometry} (hg : Gen g) : drv g 0 = 0 := by simp [drv, hg.zero]

theorem mid_strip : P101.mid (-1) 1 = Complex.I := by
  have h1 : S04.turn (-1) 1 = 1 / 2 := by
    have : ((1 : ℂ) / -1).arg = Real.pi := by rw [div_neg, div_one, Complex.arg_neg_one]
    unfold S04.turn
    rw [this, ite_eq_left Real.pi_pos.le]
    field_simp
  unfold P101.mid S04.circleFrom
  rw [h1, one_mul, show ((2 * Real.pi * (1 / 2 / 2) : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I by
    push_cast; ring, Complex.exp_pi_div_two_mul_I]

theorem cayley_mo {z : ℂ} (hz : 0 ≤ z.im) : P110.Mo (-1) Complex.I z = S04.cayley z := by
  have h : z + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz
  unfold P110.Mo S04.cayley
  congr 1
  linear_combination (-z) * Complex.I_mul_I

/-- The parent chart on the closed half-plane. -/
theorem chart_half (h : S04.StripField) {z : ℂ} (hz : 0 ≤ z.im) :
    value (parentChart (fieldParent h) (pt z)) = S04.cayley z := by
  have h1 := P101.unitChart_eq (d := fieldParent h) (show ‖(-1 : ℂ)‖ = 1 by simp)
    (show ‖(1 : ℂ)‖ = 1 by simp) (show (-1 : ℂ) ≠ 1 by norm_num) hz
  unfold unitParentChart at h1
  rw [ite_eq_right (P101.cayley_ne_one _), P101.uncayley_cayley hz] at h1
  have h2 : P101.mid (fieldParent h).1.2 (fieldParent h).2 = Complex.I := mid_strip
  rw [h2] at h1
  exact h1.trans (cayley_mo hz)

theorem trace_half (h : S04.StripField) {g : Geometry} (hg : P103.Tame g) (s : ℝ≥0) :
    parentTrace (fieldParent h) g s = S04.cayley (g.full s) := chart_half h (hg.2 s)

/-- The remaining domain in the half-plane. -/
def dom (g : Geometry) (s : ℝ≥0) : Set ℂ := QuantumZipper.H \ fwdHull (drv g) s

theorem cayley_bij : BijOn S04.cayley QuantumZipper.H (Metric.ball (0 : ℂ) 1) :=
  QuantumZipper.CA.bijOn_cayley_H

theorem cayley_cont : ContinuousOn S04.cayley QuantumZipper.H := fun z hz =>
  ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
    (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz))).continuousWithinAt

theorem uncayley_cont : ContinuousOn S04.uncayley (Metric.ball (0 : ℂ) 1) := fun z hz => by
  have : (1 : ℂ) - z ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h] at hz; simp at hz
  exact ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
    (continuousAt_const.sub continuousAt_id) this).continuousWithinAt

/-- The complement of the trace in the disk. -/
theorem compl_image (h : S04.StripField) {g : Geometry} (hg : P103.Tame g) (s : ℝ≥0) :
    complementAt (fieldParent h) g s =
      S04.cayley '' (QuantumZipper.H \ g.full '' Icc 0 s) := by
  have he : parentTrace (fieldParent h) g '' Icc 0 s = S04.cayley '' (g.full '' Icc 0 s) := by
    rw [image_image]; exact image_congr fun t _ => trace_half h hg t
  unfold complementAt
  rw [he]
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz, rfl⟩ := cayley_bij.surjOn h1
    exact ⟨z, ⟨hz, fun h3 => h2 (mem_image_of_mem _ h3)⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
    refine ⟨cayley_bij.mapsTo hz, ?_⟩
    rintro ⟨_, ⟨t, ht, rfl⟩, he⟩
    have h1 := congrArg S04.uncayley he
    rw [P101.uncayley_cayley (hg.2 t), P101.uncayley_cayley (le_of_lt hz)] at h1
    exact hn ⟨t, ht, h1⟩

theorem dom_comp {g : Geometry} (hg : Gen g) (s : ℝ≥0) : ∃ z ∈ dom g s,
    connectedComponentIn (QuantumZipper.H \ g.full '' Icc 0 s) z = dom g s :=
  (hg.gen.2.2 s ENNReal.coe_lt_top).1

theorem dom_far {g : Geometry} (hg : Gen g) (s : ℝ≥0) :
    ∃ M : ℝ, ∀ z ∈ QuantumZipper.H, M < ‖z‖ → z ∈ dom g s := by
  obtain ⟨M, hM⟩ := QuantumZipper.CaraR.exists_abs_le hg.drv_cont s
  rcases s.2.eq_or_lt with h0 | h0
  · refine ⟨0, fun z hz _ => ⟨hz, ?_⟩⟩
    have : ((s : ℝ≥0) : ℝ) = 0 := h0.symm
    rw [this]
    exact (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hg.drv_cont hg.drv_zero le_rfl hz |> fun h => by
      rw [QuantumZipper.E6.fwdMapInv_zero_eq_self hg.drv_cont hg.drv_zero hz] at h; exact h.2)
  · refine ⟨M + 3 * Real.sqrt s, fun z hz hn => ⟨hz, fun hk => ?_⟩⟩
    have := QuantumZipper.CaraR.fwdHull_subset_closedBall hg.drv_cont h0 hM hk
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hn)

theorem dom_image_comp (h : S04.StripField) {g : Geometry} (hg : Gen g) (s : ℝ≥0) :
    IsComp (complementAt (fieldParent h) g s) (S04.cayley '' dom g s) := by
  obtain ⟨z, hz, he⟩ := dom_comp hg s
  have hsub : dom g s ⊆ QuantumZipper.H \ g.full '' Icc 0 s := by
    rw [← he]; exact connectedComponentIn_subset _ _
  have hzA := hsub hz
  have hcz : S04.cayley z ∈ complementAt (fieldParent h) g s := by
    rw [compl_image h hg.tame]; exact mem_image_of_mem _ hzA
  refine ⟨S04.cayley z, hcz, Subset.antisymm ?_ ?_⟩
  · refine IsPreconnected.subset_connectedComponentIn ?_ (mem_image_of_mem _ hz) ?_
    · rw [← he]
      exact isPreconnected_connectedComponentIn.image _
        (cayley_cont.mono ((connectedComponentIn_subset _ _).trans sdiff_subset))
    · rw [compl_image h hg.tame]; exact image_mono hsub
  · set C := connectedComponentIn (complementAt (fieldParent h) g s) (S04.cayley z)
    have hC : C ⊆ S04.cayley '' (QuantumZipper.H \ g.full '' Icc 0 s) := by
      rw [← compl_image h hg.tame]; exact connectedComponentIn_subset _ _
    have hCD : C ⊆ Metric.ball 0 1 := hC.trans (by
      rintro _ ⟨x, hx, rfl⟩; exact cayley_bij.mapsTo hx.1)
    have h1 : S04.uncayley '' C ⊆ dom g s := by
      rw [← he]
      refine IsPreconnected.subset_connectedComponentIn
        (isPreconnected_connectedComponentIn.image _ (uncayley_cont.mono hCD))
        ⟨_, mem_connectedComponentIn hcz, P101.uncayley_cayley (le_of_lt hzA.1)⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hC hw
      rwa [P101.uncayley_cayley (le_of_lt hx.1)]
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hC hw
    have h2 := h1 (mem_image_of_mem _ hw)
    rw [P101.uncayley_cayley (le_of_lt hx.1)] at h2
    exact mem_image_of_mem _ h2

theorem dom_image_target (h : S04.StripField) {g : Geometry} (hg : Gen g) (s : ℝ≥0) :
    IsTargetComponent (fieldParent h) g s (S04.cayley '' dom g s) := by
  refine ⟨dom_image_comp h hg s, ?_⟩
  obtain ⟨M, hM⟩ := dom_far hg s
  set K : ℝ := max M 1 + 1 with hK
  have hK1 : 1 < K := by have := le_max_right M 1; linarith
  have hKM : M < K := by have := le_max_left M 1; linarith
  refine ⟨1 / K, by positivity, fun r hr => ?_⟩
  have h1 : 1 - 1 / K < r := (le_max_right _ _).trans_lt hr.1
  have h0 : 0 < r := (le_max_left _ _).trans_lt hr.1
  have h2 : 0 < 1 - r := by linarith [hr.2]
  set N : ℝ := (1 + r) / (1 - r) with hN
  have hNK : K < N := by
    rw [hN, lt_div_iff₀ h2]
    have h3 : 1 - r < 1 / K := by linarith
    have h4 : K * (1 - r) < 1 := by
      calc K * (1 - r) < K * (1 / K) := by gcongr
        _ = 1 := by field_simp
    linarith
  have hN0 : 0 < N := by linarith
  have hz : (N : ℂ) * Complex.I ∈ dom g s := by
    refine hM _ (show 0 < ((N : ℂ) * Complex.I).im by simpa using hN0) ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hN0.le]
    linarith
  refine ⟨_, hz, ?_⟩
  show ((N : ℂ) * Complex.I - Complex.I) / ((N : ℂ) * Complex.I + Complex.I) = (r : ℂ) * (1 : ℂ)
  rw [mul_one, show (N : ℂ) * Complex.I - Complex.I = (N - 1) * Complex.I by ring,
    show (N : ℂ) * Complex.I + Complex.I = (N + 1) * Complex.I by ring,
    mul_div_mul_right _ _ Complex.I_ne_zero]
  have h5 : (N - 1) / (N + 1) = r := by
    rw [hN]; field_simp; ring
  rw [← h5]; push_cast; rfl

/-- **The target component** in the half-plane. -/
theorem target_eq (h : S04.StripField) {g : Geometry} (hg : Gen g) (s : ℝ≥0) :
    targetComponent (fieldParent h) g s = S04.cayley '' dom g s := by
  have hW := dom_image_target h hg s
  have hex : ∃! U, IsTargetComponent (fieldParent h) g s U :=
    ⟨_, hW, fun U hU => P103.target_unique hU hW⟩
  have he : targetComponent (fieldParent h) g s = hex.exists.choose := dite_eq_left hex
  rw [he]
  exact P103.target_unique hex.exists.choose_spec hW

end CriticalFK.P106
