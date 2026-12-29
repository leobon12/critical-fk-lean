import CriticalFK.P661Path

/-! P661: J1 convergence of the scaled side lengths, from `PathNearLate`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S08 F14

/-- The scaled side lengths as a step path in the clock of `P`. -/
def sidesPath (P : ℝ) (c : ℕ → SideLengths) : S12.SidePath :=
  GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime P)) fun i =>
    WithLp.toLp 2 ![((c i).left : ℝ) / P, ((c i).right : ℝ) / P]

theorem sidesPath_apply {P : ℝ} (hP : 1 < P) (c : ℕ → SideLengths) (t : ℝ≥0) : sidesPath P c t =
    WithLp.toLp 2 ![((c ⌊t / P163.clockMesh P⌋₊).left : ℝ) / P, ((c ⌊t / P163.clockMesh P⌋₊).right : ℝ) / P] := by
  have h : 0 < Real.toNNReal (1 / F05.peelingTime P) := P163.clockMesh_pos hP
  unfold sidesPath GMCTilings.stepPath
  rw [dite_eq_left h]
  rfl

theorem limPath_apply (v : S07.CornerPath) (L : ℝ) (t : ℝ≥0) : limPath v L t =
    WithLp.toLp 2 ![L * (v.2.val (Real.toNNReal L⁻¹ * t)).1, L * (v.2.val (Real.toNNReal L⁻¹ * t)).2] := rfl

section one
variable {ε : ℝ} {k : ℕ} {b : SideLengths} {w : List Step} {v : S07.CornerPath} {c : ℕ → SideLengths}

/-- Both sides, at a time of the common clock. -/
theorem sides_near (hk : 1 < (k : ℝ)) (hc : ∀ i, runLengths b (w.take i) = some (c i)) {s u : ℝ≥0}
    (h : dist (vectorEval (sequencePath k b (asSequence w)) s) (v.2.val u) < ε) :
    |((c ⌊s / P163.clockMesh k⌋₊).left : ℝ) / k - (v.2.val u).1| < ε ∧
    |((c ⌊s / P163.clockMesh k⌋₊).right : ℝ) / k - (v.2.val u).2| < ε := by
  have h1 := (P165.side_le_dist (continuumSide .left) _ _).trans_lt h
  have h2 := (P165.side_le_dist (continuumSide .right) _ _).trans_lt h
  rw [P488.path_word hk s .left (hc _)] at h1
  rw [P488.path_word hk s .right (hc _)] at h2
  exact ⟨h1, h2⟩

/-- Behind the time `l h` both sides are small. -/
theorem sides_late (hk : 1 < (k : ℝ)) (hc : ∀ i, runLengths b (w.take i) = some (c i)) (hε : 0 < ε) {η : ℝ} (hη : 0 ≤ η)
    {h : ℝ≥0} (hv : |(v.2.val h).1| ≤ η ∧ |(v.2.val h).2| ≤ η) {l : ℝ≥0 ≃o ℝ≥0}
    (h1 : dist (vectorEval (sequencePath k b (asSequence w)) (l h)) (v.2.val h) < ε)
    (h2 : ∀ (i : ℕ) d, (l h : ℝ) * F05.peelingTime k ≤ i → runLengths b (w.take i) = some d → (d.perimeter : ℝ) < ε * k)
    {n : ℕ} (hn : ⌊l h / P163.clockMesh k⌋₊ ≤ n) :
    |((c n).left : ℝ) / k| ≤ η + ε ∧ |((c n).right : ℝ) / k| ≤ η + ε := by
  have hk0 : (0 : ℝ) < k := by linarith
  rcases hn.eq_or_lt with rfl | hn
  · obtain ⟨a1, a2⟩ := sides_near hk hc h1
    constructor
    · have := abs_sub_abs_le_abs_sub (((c ⌊l h / P163.clockMesh k⌋₊).left : ℝ) / k) (v.2.val h).1
      linarith [hv.1]
    · have := abs_sub_abs_le_abs_sub (((c ⌊l h / P163.clockMesh k⌋₊).right : ℝ) / k) (v.2.val h).2
      linarith [hv.2]
  · have h3 : (l h : ℝ) * F05.peelingTime k ≤ n := by
      have h4 := (Nat.lt_floor_add_one (l h / P163.clockMesh k)).le
      have h5 : ((⌊l h / P163.clockMesh k⌋₊ : ℝ≥0) + 1) ≤ n := by exact_mod_cast hn
      have h6 : (l h : ℝ) / P163.clockMesh k ≤ n := by exact_mod_cast h4.trans h5
      have h7 : (P163.clockMesh k : ℝ) = 1 / F05.peelingTime k :=
        Real.coe_toNNReal _ (by have := P163.clock_pos hk; positivity)
      rwa [h7, div_div_eq_mul_div, div_one] at h6
    have h4 := h2 n _ h3 (hc n)
    rw [P488.perimeter_sides] at h4
    have h5 : (0 : ℝ) ≤ (c n).left := by positivity
    have h6 : (0 : ℝ) ≤ (c n).right := by positivity
    simp only [SideLengths.get] at h4
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), div_le_iff₀ hk0, div_le_iff₀ hk0]
    constructor <;> nlinarith

/-- All side lengths are bounded in the unit `k`. -/
theorem sides_bounded (hk : 1 < (k : ℝ)) (hc : ∀ i, runLengths b (w.take i) = some (c i)) (hε : 0 < ε) {B : ℝ}
    (hB : ∀ u : ℝ≥0, |(v.2.val u).1| ≤ B ∧ |(v.2.val u).2| ≤ B) (H : PathNearLate ε k b w v) (n : ℕ) :
    |((c n).left : ℝ) / k| ≤ B + ε ∧ |((c n).right : ℝ) / k| ≤ B + ε := by
  obtain ⟨⟨h, -, -, -, l, h1, h2⟩, -⟩ := H
  rcases le_total ⌊l h / P163.clockMesh k⌋₊ n with hn | hn
  · exact sides_late hk hc hε ((abs_nonneg _).trans (hB 0).1) (hB h) (h1 h le_rfl).2 h2 hn
  · have hm := P163.clockMesh_pos hk
    let s : ℝ≥0 := n * P163.clockMesh k
    have hs : s ≤ l h := (mul_le_of_le_div₀ zero_le zero_le ((by exact_mod_cast hn : (n : ℝ≥0) ≤ _).trans
      (Nat.floor_le zero_le)))
    have e : ⌊s / P163.clockMesh k⌋₊ = n := by
      rw [mul_div_cancel_right₀ _ hm.ne', Nat.floor_natCast]
    have h3 := (h1 (l.symm s) (by rw [← l.le_iff_le, l.apply_symm_apply]; exact hs)).2
    rw [l.apply_symm_apply] at h3
    obtain ⟨a1, a2⟩ := sides_near hk hc h3
    rw [e] at a1 a2
    constructor
    · have := abs_sub_abs_le_abs_sub (((c n).left : ℝ) / k) (v.2.val (l.symm s)).1
      linarith [(hB (l.symm s)).1]
    · have := abs_sub_abs_le_abs_sub (((c n).right : ℝ) / k) (v.2.val (l.symm s)).2
      linarith [(hB (l.symm s)).2]

theorem scale_diff {x y ρ L ε₁ e B : ℝ} (h1 : |ρ - L| ≤ ε₁) (h2 : |x - y| ≤ e) (hy : |y| ≤ B) (hρ : |ρ| ≤ L + 1)
    (he : 0 ≤ e) (hB : 0 ≤ B) : |ρ * x - L * y| ≤ (L + 1) * e + ε₁ * B := by
  have : ρ * x - L * y = ρ * (x - y) + (ρ - L) * y := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h0 : 0 ≤ ε₁ := (abs_nonneg _).trans h1
  exact add_le_add (mul_le_mul hρ h2 (abs_nonneg _) ((abs_nonneg _).trans hρ)) (mul_le_mul h1 hy (abs_nonneg _) h0)

/-- One finite path against the limit path, with all errors. -/
theorem one_close {P L ε₁ η B : ℝ} (hk : 1 < (k : ℝ)) (hP : 1 < P) (hc : ∀ i, runLengths b (w.take i) = some (c i))
    (hε : 0 < ε) (hL : 0 < L) (hη : 0 ≤ η) (hv : S07.CornerRegular v)
    (hB : ∀ u : ℝ≥0, |(v.2.val u).1| ≤ B ∧ |(v.2.val u).2| ≤ B)
    (he : ∀ u : ℝ≥0, v.1.toReal - ε < u → |(v.2.val u).1| ≤ η ∧ |(v.2.val u).2| ≤ η)
    (h1 : |(k : ℝ) / P - L| ≤ ε₁) (h2 : |F05.peelingTime k / F05.peelingTime P - L| ≤ ε₁) (h3 : ε₁ ≤ 1)
    (H : PathNearLate ε k b w v) :
    ∃ m : ℝ≥0 ≃o ℝ≥0, (∀ t, |(m t : ℝ) - t| ≤ ε₁ * (v.1.toReal + ε) + L * ε) ∧
      ∀ t, dist (sidesPath P c (m t)) (limPath v L t) ≤ 2 * ((L + 1) * (2 * η + ε) + ε₁ * B) := by
  obtain ⟨⟨h, q1, q2, -, l, q4, q5⟩, -⟩ := H
  have hk0 : (0 : ℝ) < k := by linarith
  have hP0 : 0 < P := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have mk := P163.clockMesh_pos hk
  have mP := P163.clockMesh_pos hP
  have tk := P163.clock_pos hk
  have tP := P163.clock_pos hP
  have ck : (P163.clockMesh k : ℝ) = 1 / F05.peelingTime k := Real.coe_toNNReal _ (by positivity)
  have cP : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  let L' : ℝ≥0 := Real.toNNReal L
  have hL' : (L' : ℝ) = L := Real.coe_toNNReal _ hL.le
  have hLp : 0 < L' := Real.toNNReal_pos.2 hL
  have hLi : Real.toNNReal L⁻¹ = L'⁻¹ := Real.toNNReal_inv
  let ρ : ℝ≥0 := P163.clockMesh P / P163.clockMesh k
  have hρp : 0 < ρ := div_pos mP mk
  have hρ : (ρ : ℝ) = F05.peelingTime k / F05.peelingTime P := by
    change ((P163.clockMesh P : ℝ) / P163.clockMesh k) = _
    rw [ck, cP]; field_simp
  let m : ℝ≥0 ≃o ℝ≥0 := ((OrderIso.mulLeft₀ L'⁻¹ (inv_pos.2 hLp)).trans l).trans (OrderIso.mulLeft₀ ρ hρp)
  have hm : ∀ t, m t = ρ * l (L'⁻¹ * t) := fun _ => rfl
  have idx : ∀ s : ℝ≥0, (ρ * s) / P163.clockMesh P = s / P163.clockMesh k := fun s => by
    change P163.clockMesh P / P163.clockMesh k * s / P163.clockMesh P = _
    field_simp
  have back : ∀ t : ℝ≥0, L' * (L'⁻¹ * t) = t := fun t => mul_inv_cancel_left₀ hLp.ne' t
  have hle : ∀ {t : ℝ≥0}, t ≤ L' * h → L'⁻¹ * t ≤ h := fun {t} ht => by
    refine le_of_mul_le_mul_left ?_ hLp
    rwa [back]
  have hr : |(k : ℝ) / P| ≤ L + 1 := by
    rw [abs_of_pos (by positivity)]; linarith [(abs_le.1 h1).2]
  have hhv : (h : ℝ) ≤ v.1.toReal := (ENNReal.ofReal_le_iff_le_toReal hv.2.1.ne).1 (by simpa using q1.le)
  have small := he h (by linarith)
  have resc : ∀ x : ℕ, (x : ℝ) / P = (k : ℝ) / P * ((x : ℝ) / k) := fun x => by field_simp
  refine ⟨GMCTilings.truncIso m (L' * h), GMCTilings.abs_truncIso_sub_le fun t ht => ?_, fun t => ?_⟩
  · have hu := hle ht
    set u := L'⁻¹ * t
    have et : (t : ℝ) = L * u := by rw [← hL', ← NNReal.coe_mul, back]
    have a1 := (q4 u hu).1
    have a2 : (l u : ℝ) ≤ v.1.toReal + ε := by
      have : (u : ℝ) ≤ h := hu
      linarith [(abs_lt.1 a1).2]
    rw [hm, NNReal.coe_mul, et, show (ρ : ℝ) * l u - L * u = (ρ - L) * l u + L * (l u - u) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hL, abs_of_nonneg (NNReal.coe_nonneg (l u)), hρ]
    exact add_le_add (mul_le_mul h2 a2 (NNReal.coe_nonneg (l u)) ((abs_nonneg _).trans h2)) (mul_le_mul_of_nonneg_left a1.le hL.le)
  · rw [sidesPath_apply hP, limPath_apply, hLi, GMCTilings.truncIso_apply]
    refine (dist_vec _ _ _ _).trans ?_
    rcases le_total t (L' * h) with ht | ht
    · have hu := hle ht
      rw [GMCTilings.truncFun_of_le _ ht, hm, idx]
      set u := L'⁻¹ * t
      obtain ⟨a1, a2⟩ := sides_near hk hc (q4 u hu).2
      have b1 := scale_diff h1 a1.le (hB u).1 hr hε.le hB0
      have b2 := scale_diff h1 a2.le (hB u).2 hr hε.le hB0
      rw [← resc] at b1 b2
      have : (0 : ℝ) ≤ (L + 1) * (2 * η) := by positivity
      linarith
    · rw [GMCTilings.truncFun_of_ge _ ht]
      have b0 : ρ * l h ≤ m (L' * h) + (t - L' * h) := by
        rw [hm, inv_mul_cancel_left₀ hLp.ne']; exact le_self_add
      have b1 : ⌊l h / P163.clockMesh k⌋₊ ≤ ⌊(m (L' * h) + (t - L' * h)) / P163.clockMesh P⌋₊ := by
        refine Nat.floor_mono ?_
        rw [← idx]
        exact div_le_div_of_nonneg_right b0 zero_le
      obtain ⟨a1, a2⟩ := sides_late hk hc hε hη small (q4 h le_rfl).2 q5 b1
      have b2 : h ≤ L'⁻¹ * t := by
        refine le_of_mul_le_mul_left ?_ hLp
        rwa [back]
      have b3 := he (L'⁻¹ * t) (by
        have : (h : ℝ) ≤ (L'⁻¹ * t : ℝ≥0) := b2
        linarith)
      have key : ∀ x y : ℝ, |x| ≤ η + ε → |y| ≤ η → |y| ≤ B →
          |(k : ℝ) / P * x - L * y| ≤ (L + 1) * (2 * η + ε) + ε₁ * B := fun x y e1 e2 e3 => by
        refine scale_diff h1 ?_ e3 hr (by linarith) hB0
        exact (abs_sub _ _).trans (by linarith)
      have c1 := key _ _ a1 b3.1 (hB _).1
      have c2 := key _ _ a2 b3.2 (hB _).2
      rw [← resc] at c1 c2
      linarith

end one

section limit
variable {k : ℕ → ℕ} {P : ℕ → ℝ} {L : ℝ} {b : ℕ → SideLengths} {w : ℕ → List Step} {v : S07.CornerPath}
  {c : ℕ → ℕ → SideLengths}

/-- **The scaled side lengths converge in J1**, on the whole time axis. -/
theorem sidesPath_tendsto (hP : Tendsto P atTop atTop) (hk : ∀ᶠ j in atTop, 2 ≤ k j) (hL0 : 0 ≤ L)
    (hL : Tendsto (fun j => (k j : ℝ) / P j) atTop (𝓝 L)) (hv : S07.CornerRegular v)
    (hc : ∀ᶠ j in atTop, ∀ i, runLengths (b j) ((w j).take i) = some (c j i))
    (H : ∀ ε > 0, ∀ᶠ j in atTop, PathNearLate ε (k j) (b j) (w j) v) :
    Tendsto (fun j => sidesPath (P j) (c j)) atTop (𝓝 (limPath v L)) := by
  obtain ⟨B, hB0, hB⟩ := path_bounded hv
  have hT := clock_ratio hP hk hL
  have near : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 L) → ∀ e > 0, ∀ᶠ j in atTop, |f j - L| ≤ e := fun {f} hf e he => by
    filter_upwards [Metric.tendsto_nhds.1 hf e he] with j hj using hj.le
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange]
  intro η hη _
  rcases hL0.eq_or_lt with rfl | hL1
  · filter_upwards [H 1 one_pos, hc, hk, hP.eventually_gt_atTop 1, near hL (η / (2 * (B + 1))) (by positivity)] with j a1 a2 a3 a4 a5
    refine ⟨OrderIso.refl _, fun t => by simp [hη.le], fun t _ => ?_⟩
    have hk1 : (1 : ℝ) < k j := by exact_mod_cast a3
    have hk0 : (0 : ℝ) < k j := by linarith
    have hP0 : 0 < P j := by linarith
    rw [OrderIso.refl_apply, sidesPath_apply a4, limPath_apply]
    refine (dist_vec _ _ _ _).trans ?_
    obtain ⟨b1, b2⟩ := sides_bounded hk1 a2 one_pos hB a1 ⌊t / P163.clockMesh (P j)⌋₊
    have resc : ∀ x : ℕ, |(x : ℝ) / k j| ≤ B + 1 → |(x : ℝ) / P j - 0 * 0| ≤ η / 2 := fun x hx => by
      rw [zero_mul, sub_zero, show (x : ℝ) / P j = (k j : ℝ) / P j * ((x : ℝ) / k j) by field_simp, abs_mul]
      rw [sub_zero] at a5
      calc _ ≤ η / (2 * (B + 1)) * (B + 1) := mul_le_mul a5 hx (abs_nonneg _) (by positivity)
        _ = η / 2 := by field_simp
    have c1 := resc _ b1
    have c2 := resc _ b2
    simp only [zero_mul] at c1 c2 ⊢
    linarith
  · obtain ⟨δ, hδ, hd⟩ := end_small hv (η := η / (16 * (L + 1))) (by positivity)
    set V := v.1.toReal
    have hV : 0 ≤ V := ENNReal.toReal_nonneg
    let ε := min δ (min 1 (η / (16 * (L + 1))))
    have hε : 0 < ε := by positivity
    have e1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have e2 : ε ≤ η / (16 * (L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    let ε₁ := min 1 (min (η / (8 * B)) (η / (2 * (V + 1))))
    have hε₁ : 0 < ε₁ := by positivity
    have f1 : ε₁ ≤ η / (8 * B) := (min_le_right _ _).trans (min_le_left _ _)
    have f2 : ε₁ ≤ η / (2 * (V + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    filter_upwards [H ε hε, hc, hk, hP.eventually_gt_atTop 1, near hL ε₁ hε₁, near hT ε₁ hε₁] with j a1 a2 a3 a4 a5 a6
    obtain ⟨m, m1, m2⟩ := one_close (by exact_mod_cast a3) a4 a2 hε hL1 (by positivity) hv hB
      (fun u hu => hd u (lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) hu)) a5 a6 (min_le_left _ _) a1
    have g1 : (L + 1) * (η / (16 * (L + 1))) = η / 16 := by field_simp
    refine ⟨m, fun t => (m1 t).trans ?_, fun t _ => (m2 t).trans ?_⟩
    · have g2 : ε₁ * (V + ε) ≤ η / 2 := by
        calc _ ≤ η / (2 * (V + 1)) * (V + 1) := mul_le_mul f2 (by linarith) (by positivity) (by positivity)
          _ = η / 2 := by field_simp
      have g3 : L * ε ≤ η / 16 := by
        rw [← g1]; exact mul_le_mul (by linarith) e2 hε.le (by positivity)
      linarith
    · have g2 : ε₁ * B ≤ η / 8 := by
        calc _ ≤ η / (8 * B) * B := mul_le_mul_of_nonneg_right f1 hB0.le
          _ = η / 8 := by field_simp
      have g3 : (L + 1) * ε ≤ η / 16 := by
        rw [← g1]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
      have g4 : (L + 1) * (2 * (η / (16 * (L + 1))) + ε) = 2 * ((L + 1) * (η / (16 * (L + 1)))) + (L + 1) * ε := by ring
      rw [g4, g1]
      linarith

/-- The lifetimes converge. -/
theorem lifetime_tendsto (hP : Tendsto P atTop atTop) (hk : ∀ᶠ j in atTop, 2 ≤ k j)
    (hL : Tendsto (fun j => (k j : ℝ) / P j) atTop (𝓝 L))
    (H : ∀ ε > 0, ∀ᶠ j in atTop, PathNearLate ε (k j) (b j) (w j) v) :
    Tendsto (fun j => ((w j).length : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (L * v.1.toReal)) := by
  have h1 : Tendsto (fun j => ((w j).length : ℝ) / F05.peelingTime (k j)) atTop (𝓝 v.1.toReal) :=
    Metric.tendsto_nhds.2 fun ε hε => by filter_upwards [H ε hε] with j hj using hj.2
  refine ((clock_ratio hP hk hL).mul h1).congr' ?_
  filter_upwards [hk] with j hj
  have := (P163.clock_pos (P := k j) (by exact_mod_cast hj)).ne'
  field_simp

end limit
end CriticalFK.P661
