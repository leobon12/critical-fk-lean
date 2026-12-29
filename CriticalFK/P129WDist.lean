import CriticalFK.P129Weighted

/-! P129: the weighted intrinsic distance is a finite continuous semimetric. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.P120

variable {D : ℂ → ℂ → ℝ≥0∞} {U K : Set ℂ} {w : ℂ → ℝ≥0∞}

theorem wdist_symm_le (hD : SemiMetric U D) {x y : ℂ} :
    weightedDistance U D w y x ≤ weightedDistance U D w x y := by
  refine le_iInf fun p => le_iInf fun p0 => le_iInf fun p1 => ?_
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let q : InteriorPath U := ⟨⟨fun t => p.1 (1 - t), by fun_prop⟩, fun t ht => p.2 _ (hin t ht)⟩
  refine le_trans (iInf_le_of_le q (iInf_le_of_le ?_ (iInf_le_of_le ?_ le_rfl)))
    (weightedLength_reverse_le (D := D) (w := w) (p := p.1) fun s hs t ht =>
      hD.2.1 _ (p.2 s hs) _ (p.2 t ht))
  · show p.1 (1 - 0) = y; simpa using p1
  · show p.1 (1 - 1) = x; simpa using p0

theorem wdist_symm (hD : SemiMetric U D) (x y : ℂ) :
    weightedDistance U D w x y = weightedDistance U D w y x :=
  le_antisymm (wdist_symm_le hD) (wdist_symm_le hD)

theorem wdist_triangle (hD : SemiMetric U D) {x y z : ℂ} :
    weightedDistance U D w x z ≤ weightedDistance U D w x y + weightedDistance U D w y z := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hε2 : (0 : ℝ≥0∞) < (ε / 2 : NNReal) := by exact_mod_cast half_pos hε
  have hf1 := (ENNReal.add_lt_top.mp hfin).1.ne
  have hf2 := (ENNReal.add_lt_top.mp hfin).2.ne
  have h1 := ENNReal.lt_add_right hf1 hε2.ne'
  have h2 := ENNReal.lt_add_right hf2 hε2.ne'
  nth_rewrite 1 [weightedDistance] at h1
  nth_rewrite 1 [weightedDistance] at h2
  simp only [iInf_lt_iff] at h1 h2
  obtain ⟨p, p0, p1, hp⟩ := h1
  obtain ⟨q, q0, q1, hq⟩ := h2
  let r : C(ℝ, ℂ) := ⟨fun t => p.1 (max 0 (min (2 * t) 1)) + q.1 (max 0 (min (2 * t - 1) 1)) - y,
    by fun_prop⟩
  have ha : ∀ t : ℝ, max 0 (min (2 * t) 1) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hb : ∀ t : ℝ, max 0 (min (2 * t - 1) 1) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hr1 : ∀ t ≤ (1 / 2 : ℝ), r t = p.1 (max 0 (min (2 * t) 1)) := by
    intro t ht
    have : max 0 (min (2 * t - 1) 1) = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
    simp [r, this, q0]
  have hr2 : ∀ t ≥ (1 / 2 : ℝ), r t = q.1 (max 0 (min (2 * t - 1) 1)) := by
    intro t ht
    have : max 0 (min (2 * t) 1) = 1 := by
      rw [min_eq_right (by linarith)]; exact max_eq_right zero_le_one
    simp [r, this, p1]
  have hrU : ∀ t, r t ∈ U := by
    intro t
    rcases le_total t (1 / 2) with h | h
    · rw [hr1 t h]; exact p.2 _ (ha t)
    · rw [hr2 t h]; exact q.2 _ (hb t)
  let R : InteriorPath U := ⟨r, fun t _ => hrU t⟩
  have hsplit := wl_split (D := D) (w := w) (p := r) (a := 0) (b := 1) (m := 1 / 2)
    (fun t => hD.1 _ (hrU t)) (fun s t u => hD.2.2 _ (hrU s) _ (hrU t) _ (hrU u))
    (by norm_num) (by norm_num)
  have e1 : wl D w r 0 (1 / 2) ≤ weightedLength D w p.1 := by
    rw [wl_congr (q := fun t => p.1 (2 * t + 0)) fun u hu => ?_]
    · refine (wl_affine_le (p := p.1) two_pos 0 0 (1 / 2)).trans (le_of_eq ?_)
      rw [weightedLength_eq_wl]; norm_num
    · rw [hr1 u hu.2, add_zero, min_eq_left (by linarith [hu.2]), max_eq_right (by linarith [hu.1])]
  have e2 : wl D w r (1 / 2) 1 ≤ weightedLength D w q.1 := by
    rw [wl_congr (q := fun t => q.1 (2 * t + (-1))) fun u hu => ?_]
    · refine (wl_affine_le (p := q.1) two_pos (-1) (1 / 2) 1).trans (le_of_eq ?_)
      rw [weightedLength_eq_wl]; norm_num
    · rw [hr2 u hu.1, min_eq_left (by linarith [hu.2]), max_eq_right (by linarith [hu.1])]
      congr 1
  calc weightedDistance U D w x z ≤ weightedLength D w r :=
        iInf_le_of_le R (iInf_le_of_le
          (by show r 0 = x; rw [hr1 0 (by norm_num)]; simpa using p0) (iInf_le_of_le
          (by show r 1 = z; rw [hr2 1 (by norm_num)]; norm_num; exact q1) le_rfl))
    _ ≤ weightedLength D w p.1 + weightedLength D w q.1 := by
        rw [weightedLength_eq_wl]; exact hsplit.trans (add_le_add e1 e2)
    _ ≤ (weightedDistance U D w x y + (ε / 2 : NNReal)) +
          (weightedDistance U D w y z + (ε / 2 : NNReal)) := add_le_add hp.le hq.le
    _ = _ := by
        have : (ε : ℝ≥0∞) = (ε / 2 : NNReal) + (ε / 2 : NNReal) := by
          rw [← ENNReal.coe_add, add_halves]
        rw [this]; ring

theorem semiMetric_wdist (hD : SemiMetric U D) : SemiMetric U (weightedDistance U D w) :=
  ⟨fun _ hx => const_weighted hD.1 hx, fun x _ y _ => wdist_symm hD x y,
    fun _ _ _ _ _ _ => wdist_triangle hD⟩

theorem SemiMetric.mono {V : Set ℂ} (hD : SemiMetric U D) (h : V ⊆ U) : SemiMetric V D :=
  ⟨fun x hx => hD.1 x (h hx), fun x hx y hy => hD.2.1 x (h hx) y (h hy),
    fun x hx y hy z hz => hD.2.2 x (h hx) y (h hy) z (h hz)⟩

theorem weight_bdd (hw : ContinuousOn w U) (hw1 : ∀ x ∈ U, w x ≠ ⊤) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ M ≠ 0 ∧ ∀ x ∈ K, w x ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, by simp, by simp, by simp⟩
  · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (hw.mono hKU)
    exact ⟨w x + 1, by simp [hw1 x (hKU hx)], by simp, fun y hy => (hmax hy).trans le_self_add⟩

theorem wdist_finite (hD : InteriorMetric U D) (hw : ContinuousOn w U)
    (hw1 : ∀ x ∈ U, w x ≠ ⊤) {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    weightedDistance U D w x y < ⊤ := by
  have h := (hD.2.1 x hx y hy).1
  rw [hD.2.2.2.2.2.2 x hx y hy] at h
  simp only [iInf_lt_iff] at h
  obtain ⟨p, p0, p1, hp⟩ := h
  obtain ⟨M, hM, -, hMw⟩ := weight_bdd hw hw1 (isCompact_Icc.image p.1.continuous)
    (by rintro _ ⟨t, ht, rfl⟩; exact p.2 t ht : p.1 '' Icc (0 : ℝ) 1 ⊆ U)
  refine (iInf_le_of_le p (iInf_le_of_le p0 (iInf_le_of_le p1
    (weightedLength_le_length fun t ht => hMw _ (mem_image_of_mem _ ht))))).trans_lt ?_
  exact ENNReal.mul_lt_top hM.lt_top hp

/-- Close points have small weighted distance. -/
theorem wdist_small (hD : InteriorMetric U D) (hU : IsOpen U) (hw : ContinuousOn w U)
    (hw1 : ∀ x ∈ U, w x ≠ ⊤) {x : ℂ} (hx : x ∈ U) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[U] x, weightedDistance U D w x y < ε := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨M, hM, hM0, hMw⟩ := weight_bdd hw hw1 (isCompact_closedBall x ρ) hball
  obtain ⟨δ, hδ, hsm⟩ := hD.2.2.2.2.2.1 x hx ρ hρ
  have hcont : ContinuousWithinAt (fun y => D x y) U x :=
    (hD.2.2.2.2.1 (x, x) ⟨hx, hx⟩).comp (f := fun y : ℂ => (x, y)) (by fun_prop)
      (fun y hy => ⟨hx, hy⟩)
  have h0 : D x x < min (ENNReal.ofReal δ) (ε / M) := by
    rw [hD.1 x hx]
    exact lt_min (ENNReal.ofReal_pos.mpr hδ) (ENNReal.div_pos hε.ne' hM)
  filter_upwards [hcont (Iio_mem_nhds h0), self_mem_nhdsWithin] with y hy hyU
  have hy : D x y < min (ENNReal.ofReal δ) (ε / M) := hy
  rw [hD.2.2.2.2.2.2 x hx y hyU] at hy
  simp only [iInf_lt_iff] at hy
  obtain ⟨p, p0, p1, hp⟩ := hy
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, w (p.1 t) ≤ M := by
    intro t ht
    refine hMw _ (Metric.mem_closedBall'.mpr (hsm _ (p.2 t ht) ?_).le)
    refine lt_of_le_of_lt ?_ (hp.trans_le (min_le_left _ _))
    have := (dist_le_length D p.1 ht.1).trans (length_mono_Icc D p.1 le_rfl ht.2)
    rwa [p0] at this
  refine (iInf_le_of_le p (iInf_le_of_le p0 (iInf_le_of_le p1
    (weightedLength_le_length hin)))).trans_lt ?_
  have := hp.trans_le (min_le_right _ _)
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hM0) (Or.inl hM)] at this
  rwa [mul_comm]

theorem wdist_continuousOn (hD : InteriorMetric U D) (hU : IsOpen U) (hw : ContinuousOn w U)
    (hw1 : ∀ x ∈ U, w x ≠ ⊤) :
    ContinuousOn (fun q : ℂ × ℂ => weightedDistance U D w q.1 q.2) (U ×ˢ U) := by
  have hS := semiMetric_of_interior hD
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hfin := (wdist_finite hD hw hw1 hx hy).ne
  refine (ENNReal.tendsto_nhds hfin).mpr fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h1 := wdist_small hD hU hw hw1 hx hε2
  have h2 := wdist_small hD hU hw hw1 hy hε2
  rw [nhdsWithin_prod_eq]
  filter_upwards [h1.prod_mk h2] with ⟨a, b⟩ ⟨ha, hb⟩
  simp only at ha hb ⊢
  have hsum : weightedDistance U D w x a + weightedDistance U D w y b ≤ ε :=
    (add_le_add ha.le hb.le).trans (ENNReal.add_halves ε).le
  constructor
  · rw [tsub_le_iff_right]
    calc weightedDistance U D w x y
        ≤ weightedDistance U D w x a + (weightedDistance U D w a b + weightedDistance U D w b y) :=
          (wdist_triangle hS).trans (add_le_add_right (wdist_triangle hS) _)
      _ = weightedDistance U D w a b +
          (weightedDistance U D w x a + weightedDistance U D w y b) := by
          rw [wdist_symm hS b y]; ring
      _ ≤ _ := add_le_add_right hsum _
  · calc weightedDistance U D w a b
        ≤ weightedDistance U D w a x + (weightedDistance U D w x y + weightedDistance U D w y b) :=
          (wdist_triangle hS).trans (add_le_add_right (wdist_triangle hS) _)
      _ = weightedDistance U D w x y +
          (weightedDistance U D w x a + weightedDistance U D w y b) := by
          rw [wdist_symm hS a x]; ring
      _ ≤ _ := add_le_add_right hsum _

end CriticalFK.P129
