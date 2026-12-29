import CriticalFK.P1161Size
import CriticalFK.P594Cut
import CriticalFK.P594Raw
import CriticalFK.P874Central
import CriticalFK.P874Reserve
import CriticalFK.P505

/-! P1161: the sphere consists of the two central disks and the central ring, and the ring
has no area in the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1161
open S03 I01

/-- The volumes of the cut add up, for the counted starts. -/
theorem code_volume (P : ℝ) : ∀ᵐ x ∂pairLaw P, (P659.readCode x).2.2 ∈
    volumeConstraint (x.1+1) (P659.readCode x).1.1 (P659.readCode x).1.2 := by
  apply Measure.ae_smul_measure
  have h : ∀ n, ∀ᵐ x ∂(palmSource.withDensity (palmWeight P)).restrict (P594.sizeSet n),
      (P659.readCode x).2.2 ∈
        volumeConstraint (n+1) (P659.readCode x).1.1 (P659.readCode x).1.2 := by
    intro n
    rw [restrict_withDensity (P594.measurableSet_size n)]
    refine ae_of_ae_map (p := fun c : P191.CutCode => c.2.2 ∈ volumeConstraint (n+1) c.1.1 c.1.2)
      P659.readCode_measurable.aemeasurable ?_
    rw [size_readCode, ae_iff, ← biUnion_of_singleton {c : P191.CutCode | _},
      measure_biUnion_null_iff (to_countable _)]
    rintro ⟨⟨k, l⟩, q⟩ hc
    rw [P659.biasedIntensity_atom]
    exact ite_eq_right fun h => hc h.2.2
  have h1 : ∀ᵐ x ∂palmSource.withDensity (palmWeight P), ∀ n, x ∈ P594.sizeSet n →
      (P659.readCode x).2.2 ∈
        volumeConstraint (n+1) (P659.readCode x).1.1 (P659.readCode x).1.2 :=
    ae_all_iff.2 fun n => (ae_restrict_iff' (P594.measurableSet_size n)).1 (h n)
  exact h1.mono fun x hx => hx x.1 rfl

/-- The two disks of the embedded cut are the disks of the code. -/
theorem cut_code {x : PalmSample} {pair} (h : embeddedCut (markedLoop x) = some pair) :
    P594.diskSize [] x = diskVolume (P659.readCode x).2.2.1 ∧
      P594.diskSize [0] x = diskVolume (P659.readCode x).2.2.2 ∧
      (P659.readCode x).1 = (palmBlue x, palmRed x) := by
  have h1 : P594.diskSize [] x = diskVolume pair.1.filling.2 := by
    simp [P594.diskSize, finiteCaller, h, freshCaller]
  have h2 : P594.diskSize [0] x = diskVolume pair.2.filling.2 := by
    simp [P594.diskSize, finiteCaller, h, freshCaller, descendCaller]
  rw [h1, h2]
  unfold embeddedCut at h
  dsimp only at h
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at h; simp only [Bind.bind, Option.bind] at h; contradiction
  | some q =>
    rw [hq] at h
    simp only [Bind.bind, Option.bind] at h
    split at h
    · cases Option.some.inj h
      rw [P659.readCode_of_selected hq]
      exact ⟨rfl, rfl, rfl⟩
    · contradiction

theorem sphere_split (P : ℝ) : ∀ᵐ x ∂pairLaw P,
    P594.diskSize [] x + P594.diskSize [0] x + (palmBlue x + palmRed x) = P594.sphereSize x := by
  filter_upwards [code_volume P, P505.pairLaw_cut P505.ring_law P] with x h1 ⟨pair, h2⟩
  obtain ⟨a, b, c⟩ := cut_code h2
  have h3 : (diskVolume (P659.readCode x).2.2.1 : ℤ) + diskVolume (P659.readCode x).2.2.2 =
    2 * ((x.1+1 : ℕ) : ℤ) - ((P659.readCode x).1.1 : ℕ) - ((P659.readCode x).1.2 : ℕ) := h1
  rw [← a, ← b, c] at h3
  unfold P594.sphereSize
  simp only at h3
  push_cast at h3
  omega

theorem window_perimeters (P : ℝ) : ∀ᵐ x ∂pairLaw P, palmRed x ≤ 2 * palmBlue x := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr
  refine .of_forall fun x hx => ?_
  obtain ⟨-, h1, h2⟩ := P659.weight_support hx
  have h3 : (1:ℝ) ≤ palmBlue x := by exact_mod_cast h1
  have h4 : (palmBlue x : ℝ) ^ (3/4 : ℝ) ≤ palmBlue x :=
    (Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)).trans_eq (Real.rpow_one _)
  have h5 := (abs_le.1 h2).2
  have : (palmRed x : ℝ) ≤ 2 * palmBlue x := by linarith
  exact_mod_cast this

/-- P times the area unit goes to zero: a ring of order P triangles has no area. -/
theorem unit_small : Tendsto (fun P : ℝ => pairAreaUnit P * P) atTop (𝓝 0) := by
  have h : Tendsto (fun P : ℝ => Real.log P ^ 2 / P) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h2 := h.const_mul (Real.pi ^ 2 / 8)⁻¹
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  unfold pairAreaUnit
  field_simp

theorem unit_nonneg (P : ℝ) : 0 ≤ pairAreaUnit P := by unfold pairAreaUnit; positivity

theorem area_split (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (hx : IsRawChartExtraction x) :
    ∀ᵐ ω ∂x.primary.law, ENNReal.ofReal (Real.exp (2 * x.height ω)) =
      (x.primary.limit ω).area [] + (x.primary.limit ω).area [0] := by
  obtain ⟨⟨⟨⟨hscale, hlaw, hD, -, -, -, -, hlab, -⟩, -⟩, -, -, -, -, hsp⟩, -⟩ := hx
  have pull : ∀ {q : PalmSample → Prop}, (∀ P, ∀ᵐ z ∂pairLaw P, q z) →
      ∀ᵐ ω ∂x.primary.law, ∀ j, q (x.primary.finite j ω) := fun h => ae_all_iff.2 fun j => by
    have h1 := h (x.primary.scale j)
    rw [← (hlaw j).2.2] at h1
    exact ae_of_ae_map (hlaw j).2.1.aemeasurable h1
  filter_upwards [hlab, hsp, hD.2.2.1, pull sphere_split, pull window_perimeters,
    pull (P505.pairLaw_cut P505.ring_law)] with ω hlab hsp hroot hsplit hwin hcut
  have harea := hsp.2.2.2.2.2.2.2
  obtain ⟨⟨root, hrt⟩, -, -⟩ := hroot
  set u : ℕ → ℝ := fun j => pairAreaUnit (x.primary.scale j) with hu
  -- the perimeter of the blue disk is of the order of the scale
  have hblue : Tendsto (fun j => (palmBlue (x.primary.finite j ω) : ℝ) / x.primary.scale j) atTop
      (𝓝 ((x.primary.limit ω).perimeter [])) := by
    refine P874.length_limit hscale hrt (hlab []).2.2.2 (.of_forall fun j c hc => ?_)
    obtain ⟨pair, hp⟩ := hcut j
    have h1 : finiteCaller (x.primary.finite j ω) [] =
        some (freshCaller (x.primary.finite j ω).2.1 pair.1 true) := by simp [finiteCaller, hp]
    obtain rfl := Option.some.inj (h1.symm.trans hc)
    rw [← (P874.central_split _ hp).2.1]
    rfl
  have hring : Tendsto (fun j => u j * ((palmBlue (x.primary.finite j ω) +
      palmRed (x.primary.finite j ω) : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 := ((unit_small.comp hscale).mul hblue).const_mul 3
    rw [zero_mul, mul_zero] at h1
    refine squeeze_zero (fun j => mul_nonneg (unit_nonneg _) (Nat.cast_nonneg _)) (fun j => ?_) h1
    have h2 : ((palmBlue (x.primary.finite j ω) + palmRed (x.primary.finite j ω) : ℕ) : ℝ) ≤
        3 * palmBlue (x.primary.finite j ω) := by
      exact_mod_cast (by have := hwin j; omega :
        palmBlue (x.primary.finite j ω) + palmRed (x.primary.finite j ω) ≤
          3 * palmBlue (x.primary.finite j ω))
    have h3 := (hlaw j).1.ne'
    calc _ ≤ u j * (3 * palmBlue (x.primary.finite j ω)) :=
          mul_le_mul_of_nonneg_left h2 (unit_nonneg _)
      _ = _ := by simp only [Function.comp, hu]; field_simp
  have hdisk : ∀ a, Tendsto (fun j => ENNReal.ofReal (u j *
      (P594.diskSize a (x.primary.finite j ω) : ℝ))) atTop (𝓝 ((x.primary.limit ω).area a)) := by
    intro a
    rw [P594.limit_area]
    exact ((P594.continuous_nodeArea.tendsto _).comp (hlab a).2.2.2).congr fun j =>
      P594.finite_nodeArea _ _ _ _
  have hsum := (ENNReal.continuous_ofReal.tendsto _).comp (harea.sub hring)
  rw [sub_zero] at hsum
  refine tendsto_nhds_unique (hsum.congr fun j => ?_) ((hdisk []).add (hdisk [0]))
  have h1 := hsplit j
  have h2 : ((P594.diskSize [] (x.primary.finite j ω) : ℝ) +
      P594.diskSize [0] (x.primary.finite j ω)) +
        ((palmBlue (x.primary.finite j ω) + palmRed (x.primary.finite j ω) : ℕ) : ℝ) =
      2 * ((x.primary.finite j ω).1 + 1) := by
    exact_mod_cast h1
  rw [← ENNReal.ofReal_add (mul_nonneg (unit_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (unit_nonneg _) (Nat.cast_nonneg _))]
  simp only [Function.comp]
  congr 1
  rw [← h2]
  simp only [hu]
  ring

end CriticalFK.P1161
