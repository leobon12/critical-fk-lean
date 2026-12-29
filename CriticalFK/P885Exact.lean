import CriticalFK.P885Convert
import CriticalFK.P314Scales

/-! P885: the raw readings of one block at two sizes differ exactly by the change of units. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P885
open I01 P597

/-- Factor of times between the sizes `P` and `P'`. -/
def clockFactor (P P' : ℝ) : ℝ := F05.peelingTime P / F05.peelingTime P'
def areaFactor (P P' : ℝ) : ℝ := pairAreaUnit P' / pairAreaUnit P

/-- Coordinates of the parameter which are durations of sweeps. -/
def durations (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) : Prop :=
  c.dim b ≤ i ∧ i < c.dim b + (compiledLayout c b).sweeps.length

section exact
variable {P P' : ℝ} (hP : 1 < P) (hP' : 1 < P')
include hP hP'

lemma clockFactor_pos : 0 < clockFactor P P' :=
  div_pos (P163.clock_pos hP) (P163.clock_pos hP')

lemma areaFactor_pos : 0 < areaFactor P P' :=
  div_pos (P1640.pairAreaUnit_pos (Real.log_pos hP') (by linarith))
    (P1640.pairAreaUnit_pos (Real.log_pos hP) (by linarith))

lemma length_exact (x : ℝ) : x / P' = x / P * (P / P') := by
  have : P ≠ 0 := by linarith
  field_simp

lemma length_comm (x : ℝ) : x / P' = P / P' * (x / P) :=
  (length_exact hP hP' x).trans (mul_comm _ _)

lemma clock_exact (x : ℝ) :
    x / F05.peelingTime P' = x / F05.peelingTime P * clockFactor P P' := by
  have := (P163.clock_pos hP).ne'
  rw [clockFactor]; field_simp

lemma ofReal_clock (x : ℝ) : ENNReal.ofReal (x / F05.peelingTime P') =
    ENNReal.ofReal (x / F05.peelingTime P) * ENNReal.ofReal (clockFactor P P') := by
  rw [← ENNReal.ofReal_mul' (clockFactor_pos hP hP').le, ← clock_exact hP hP']

lemma ofReal_area (x : ℝ) : ENNReal.ofReal (pairAreaUnit P' * x) =
    ENNReal.ofReal (pairAreaUnit P * x) * ENNReal.ofReal (areaFactor P P') := by
  rw [← ENNReal.ofReal_mul' (areaFactor_pos hP hP').le]
  have := (P1640.pairAreaUnit_pos (Real.log_pos hP) (by linarith : 0 < P)).ne'
  congr 1; rw [areaFactor]; field_simp

end exact

/-- A step path in other units. -/
lemma stepPath_exact {u u' : ℝ} (hu : 0 < u) (hu' : 0 < u') (a : ℝ)
    {x x' : ℕ → EuclideanSpace ℝ (Fin 2)} (h : ∀ k, x' k = a • x k) :
    GMCTilings.stepPath (Real.toNNReal (1 / u')) x' =
      unitPath a (Real.toNNReal (u / u')⁻¹) (GMCTilings.stepPath (Real.toNNReal (1 / u)) x) := by
  have h1 : 0 < Real.toNNReal (1 / u) := Real.toNNReal_pos.2 (by positivity)
  have h2 : 0 < Real.toNNReal (1 / u') := Real.toNNReal_pos.2 (by positivity)
  have h3 : 0 < Real.toNNReal (u / u')⁻¹ := Real.toNNReal_pos.2 (by positivity)
  apply GMCTilings.CadlagPath.ext
  funext t
  rw [unitPath_apply _ h3, GMCTilings.stepPath, GMCTilings.stepPath, dite_eq_left h1,
    dite_eq_left h2]
  change x' ⌊t / _⌋₊ = a • x ⌊_ / _⌋₊
  have e : Real.toNNReal (u / u')⁻¹ * t / Real.toNNReal (1 / u) = t / Real.toNNReal (1 / u') := by
    have e1 : Real.toNNReal (u / u')⁻¹ = Real.toNNReal (1 / u) / Real.toNNReal (1 / u') := by
      rw [← Real.toNNReal_div (by positivity)]; congr 1; field_simp
    rw [e1]; field_simp
  rw [h, e]

section readout
variable {c : FiniteChartCode} {b : Fin c.blocks} {P P' : ℝ} (hP : 1 < P) (hP' : 1 < P')
include hP hP'

lemma sweep_exact (a : BlockAtom c b) (s : ℕ) : blockSweepPath a P' s =
    unitPath (P / P') (Real.toNNReal (clockFactor P P')⁻¹) (blockSweepPath a P s) := by
  refine stepPath_exact (P163.clock_pos hP) (P163.clock_pos hP') _ fun k => ?_
  ext i
  fin_cases i <;> exact length_comm hP hP' _

lemma run_exact (a : BlockAtom c b) (s : ℕ) : blockRunPath a P' s =
    unitPath (P / P') (Real.toNNReal (P / P')⁻¹) (blockRunPath a P s) := by
  refine stepPath_exact (by linarith) (by linarith) _ fun k => ?_
  ext i
  fin_cases i <;> exact length_comm hP hP' _

lemma parameter_exact (a : BlockAtom c b) : blockParameter a P' =
    unitParameter (durations c b) (P / P') (clockFactor P P') (blockParameter a P) := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => sweep_exact hP hP' a k)
  simp only [blockParameter, unitParameter]
  by_cases h1 : i < c.dim b
  · rw [ite_eq_right (fun h : durations c b i => absurd h1 (not_lt.2 h.1))]
    simp [List.getElem?_append, h1, length_exact hP hP' (a.1.2 _ : ℝ)]
  · by_cases h2 : i < c.dim b + (compiledLayout c b).sweeps.length
    · rw [ite_eq_left (show durations c b i from ⟨not_lt.1 h1,h2⟩)]
      have h3 : i - c.dim b < (compiledLayout c b).sweeps.length := by omega
      simp [List.getElem?_append, h1, h2, h3, clock_exact hP hP' (a.1.1.1.1 _ : ℝ)]
    · rw [ite_eq_right (fun h : durations c b i => h2 h.2)]
      have h3 : ¬ i - c.dim b < (compiledLayout c b).sweeps.length := by omega
      by_cases h4 : i - c.dim b - (compiledLayout c b).sweeps.length <
          (compiledLayout c b).chunks.length
      · simp [List.getElem?_append, h1, h2, h3, h4, length_exact hP hP' (a.1.1.2.1 _ : ℝ)]
      · simp [List.getElem?_append, h1, h2, h3, h4]

lemma readout_exact (a : BlockAtom c b) (r : ℕ → ℝ≥0∞) (i : ℕ) : blockReadout a P' r i =
    unitReadout (P / P') (clockFactor P P') (areaFactor P P') i (blockReadout a P r i) := by
  refine Prod.ext ?_ (Prod.ext (ofReal_area hP hP' _) (Prod.ext (funext fun k => ?_) rfl))
  · simp only [blockReadout, unitReadout]
    split_ifs
    · exact sweep_exact hP hP' a _
    · exact run_exact hP hP' a _
  · rcases k with _ | _ | _ | _ | k
    · simp [blockReadout, unitReadout]
    · simp [blockReadout, unitReadout]
    · simp only [blockReadout, unitReadout]
      exact clock_exact hP hP' _
    · simp only [blockReadout, unitReadout]
      exact length_exact hP hP' _
    · simp [blockReadout, unitReadout]

lemma node_exact {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (n : ℕ) :
    callerNode x d n P' (pairAreaUnit P') = unitNode (P / P') (clockFactor P P') (areaFactor P P')
      (callerNode x d n P (pairAreaUnit P)) := by
  have h : callerPath x d P' = unitPath (P / P') (Real.toNNReal (clockFactor P P')⁻¹)
      (callerPath x d P) := by
    refine stepPath_exact (P163.clock_pos hP) (P163.clock_pos hP') _ fun k => ?_
    ext i
    fin_cases i <;> exact length_comm hP hP' _
  simp only [callerNode, unitNode, h, ofReal_clock hP hP', ofReal_area hP hP']

lemma fresh_exact {p : ℕ} (D : S03.Disk p) (u : Seeds) :
    diskFreshTree D u P' (pairAreaUnit P') = unitTree (P / P') (clockFactor P P') (areaFactor P P')
      (diskFreshTree D u P (pairAreaUnit P)) := by
  unfold diskFreshTree
  cases joinedDisk D with
  | none => rfl
  | some J =>
    funext a
    simp only [unitTree]
    cases descendCaller (J.sample,u) (freshCaller (J.sample,u) J.interior true) a with
    | none => rfl
    | some d => exact congrArg Sum.inr (node_exact hP hP' _ d _)

lemma query_exact {p : ℕ} (D : S03.Disk p) (u : Seeds) (q : DiskEntry) :
    diskQueryTree D u P' (pairAreaUnit P') q = unitTree (P / P') (clockFactor P P')
      (areaFactor P P') (diskQueryTree D u P (pairAreaUnit P) q) := by
  unfold diskQueryTree
  cases joinedDisk D with
  | none => rfl
  | some J =>
    funext a
    simp only [unitTree]
    cases descendCaller (J.sample,u) (diskQueryCaller J u q) a with
    | none => rfl
    | some d => exact congrArg Sum.inr (node_exact hP hP' _ d _)

/-- The reading of one raw block at the size `P'` is the converted reading at the size `P`. -/
theorem pair_exact (a : BlockAtom c b) (u : BlockSeeds) (r : LocalReading c b) :
    (blockParameter a P',blockPayload a u P' r) =
      unitPair (durations c b) (P / P') (clockFactor P P') (areaFactor P P')
        (blockParameter a P,blockPayload a u P r) := by
  refine Prod.ext (parameter_exact hP hP' a) (Prod.ext (funext fun i => ?_) (funext fun q => ?_))
  · exact readout_exact hP hP' a _ i
  · simp only [blockPayload, unitPair, unitPayload]
    cases q.unpair.2 with
    | zero => exact fresh_exact hP hP' _ _
    | succ j => exact query_exact hP hP' _ _ _

end readout

/-- The three factors converge to those of the skeleton. -/
theorem factors {P P' : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hP : Tendsto P atTop atTop)
    (hP' : Tendsto P' atTop atTop) (h : Tendsto (fun j => P' j / P j) atTop (𝓝 r)) :
    Tendsto (fun j => P j / P' j) atTop (𝓝 r⁻¹) ∧
    Tendsto (fun j => clockFactor (P j) (P' j)) atTop (𝓝 r⁻¹) ∧
    Tendsto (fun j => areaFactor (P j) (P' j)) atTop (𝓝 (r ^ 2)⁻¹) := by
  have h1 : Tendsto (fun j => P j / P' j) atTop (𝓝 r⁻¹) :=
    (h.inv₀ hr.ne').congr fun j => inv_div _ _
  refine ⟨h1, ((P314.peelingTime_ratio hr hP hP' h).inv₀ hr.ne').congr fun j => inv_div _ _, ?_⟩
  have h2 := ((P314.log_ratio_tendsto hr hP hP' h).pow 2).mul (h1.pow 2)
  rw [one_pow, one_mul, inv_pow] at h2
  refine h2.congr' ?_
  filter_upwards [hP.eventually_gt_atTop 1, hP'.eventually_gt_atTop 1] with j a b
  have a1 := (Real.log_pos a).ne'
  have a2 : P j ≠ 0 := by linarith
  have a3 : P' j ≠ 0 := by linarith
  have := Real.pi_pos.ne'
  simp only [areaFactor, pairAreaUnit]; field_simp

end CriticalFK.P885
