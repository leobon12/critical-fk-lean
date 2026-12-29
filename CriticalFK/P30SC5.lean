import CriticalFK.P30SC4
import CriticalFK.P30Conf

/-! P30: the disc and the rectangle: bijection of the open and of the closed domains, arcs to
sides. -/

noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate
namespace CriticalFK.P30

/-- The four arcs of the symmetric position. -/
def arc (θ : ℝ) (i : Fin 4) : Set ℂ :=
  ![cis '' Icc (-θ) θ, cis '' Icc θ (Real.pi - θ), {z | -z ∈ cis '' Icc (-θ) θ},
    {z | -z ∈ cis '' Icc θ (Real.pi - θ)}] i

/-- Open and closed rectangle, and the lines of its sides. -/
def boxO (A B : ℝ) : Set ℂ := {w | (-A < w.re ∧ w.re < A) ∧ -B < w.im ∧ w.im < B}
def boxC (A B : ℝ) : Set ℂ := {w | (-A ≤ w.re ∧ w.re ≤ A) ∧ -B ≤ w.im ∧ w.im ≤ B}
def boxS (A B : ℝ) (i : Fin 4) : Set ℂ :=
  ![{w | w.re = A}, {w | w.im = B}, {w | w.re = -A}, {w | w.im = -B}] i

theorem isOpen_boxO (A B : ℝ) : IsOpen (boxO A B) :=
  ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))

theorem isClosed_boxC (A B : ℝ) : IsClosed (boxC A B) :=
  ((isClosed_le continuous_const continuous_re).inter
    (isClosed_le continuous_re continuous_const)).inter
    ((isClosed_le continuous_const continuous_im).inter
      (isClosed_le continuous_im continuous_const))

theorem convex_boxO (A B : ℝ) : Convex ℝ (boxO A B) := by
  have : boxO A B = (reLm ⁻¹' Ioo (-A) A) ∩ (imLm ⁻¹' Ioo (-B) B) := by
    ext w; simp [boxO, mem_Ioo]
  rw [this]
  exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)

theorem boxO_subset (A B : ℝ) : boxO A B ⊆ boxC A B := fun _ h =>
  ⟨⟨h.1.1.le, h.1.2.le⟩, h.2.1.le, h.2.2.le⟩

theorem box_side {A B : ℝ} {w : ℂ} (h : w ∈ boxC A B) (h' : w ∉ boxO A B) : ∃ i, w ∈ boxS A B i := by
  by_contra hc
  push Not at hc
  have a0 := hc 0; have a1 := hc 1; have a2 := hc 2; have a3 := hc 3
  simp only [boxS, Matrix.cons_val, mem_ofPred_eq] at a0 a1 a2 a3
  exact h' ⟨⟨lt_of_le_of_ne h.1.1 (Ne.symm a2), lt_of_le_of_ne h.1.2 a0⟩,
    lt_of_le_of_ne h.2.1 (Ne.symm a3), lt_of_le_of_ne h.2.2 a1⟩

theorem side_notMem {A B : ℝ} {w : ℂ} {i : Fin 4} (h : w ∈ boxS A B i) : w ∉ boxO A B := by
  intro h'
  fin_cases i <;> simp only [boxS, Matrix.cons_val, mem_ofPred_eq, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at h
  · exact absurd h h'.1.2.ne
  · exact absurd h h'.2.2.ne
  · exact absurd h h'.1.1.ne'
  · exact absurd h h'.2.1.ne'

theorem cis_add_pi (t : ℝ) : cis (t + Real.pi) = -cis t := by
  have := cis_neg_pi (t + Real.pi)
  rw [add_sub_cancel_right] at this; rw [this, neg_neg]

section
variable {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2)
include h0 h1

omit h1 in
theorem arc_cover {z : ℂ} (hz : ‖z‖ = 1) : ∃ i, z ∈ arc θ i := by
  have e := cis_arg hz
  have l1 := neg_pi_lt_arg z
  have l2 := arg_le_pi z
  by_cases c1 : z.arg < -(Real.pi - θ)
  · exact ⟨2, z.arg + Real.pi, ⟨by linarith, by linarith⟩, by rw [cis_add_pi, e]⟩
  by_cases c2 : z.arg < -θ
  · exact ⟨3, z.arg + Real.pi, ⟨by linarith, by linarith⟩, by rw [cis_add_pi, e]⟩
  by_cases c3 : z.arg ≤ θ
  · exact ⟨0, z.arg, ⟨by linarith, c3⟩, e⟩
  by_cases c4 : z.arg ≤ Real.pi - θ
  · exact ⟨1, z.arg, ⟨by linarith, c4⟩, e⟩
  · exact ⟨2, z.arg - Real.pi, ⟨by linarith, by linarith⟩, by rw [cis_neg_pi, e]⟩

omit h0 h1 in
theorem arc_norm {z : ℂ} {i : Fin 4} (h : z ∈ arc θ i) : ‖z‖ = 1 := by
  fin_cases i <;> simp only [arc, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h
  · obtain ⟨t, -, rfl⟩ := h; exact norm_cis t
  · obtain ⟨t, -, rfl⟩ := h; exact norm_cis t
  · obtain ⟨t, -, e⟩ := h; rw [← norm_neg, ← e]; exact norm_cis t
  · obtain ⟨t, -, e⟩ := h; rw [← norm_neg, ← e]; exact norm_cis t

theorem F_arc {z : ℂ} {i : Fin 4} (h : z ∈ arc θ i) :
    scF (cis (2 * θ)) z ∈ boxC (scA θ) (scB θ) ∩ boxS (scA θ) (scB θ) i := by
  have hA := scA_pos h0 h1
  have hB := scB_pos h0 h1
  have k0 : ∀ t ∈ Icc (-θ) θ, (scF (cis (2 * θ)) (cis t)).im ∈ Icc (-scB θ) (scB θ) := fun t ht =>
    image_right h0 h1 ▸ mem_image_of_mem _ ht
  have k1 : ∀ t ∈ Icc θ (Real.pi - θ), -(scF (cis (2 * θ)) (cis t)).re ∈ Icc (-scA θ) (scA θ) :=
    fun t ht => image_top h0 h1 ▸ mem_image_of_mem (fun t => -(scF (cis (2 * θ)) (cis t)).re) ht
  fin_cases i <;> simp only [arc, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h
  · obtain ⟨t, ht, rfl⟩ := h
    have := re_right h0 h1 ht; have k := k0 t ht
    exact ⟨⟨⟨by linarith, by linarith⟩, k⟩, this⟩
  · obtain ⟨t, ht, rfl⟩ := h
    have := im_top h0 h1 ht; have k := k1 t ht
    exact ⟨⟨⟨by linarith [k.2], by linarith [k.1]⟩, by linarith, by linarith⟩, this⟩
  · obtain ⟨t, ht, e⟩ := h
    have e' : z = -cis t := by rw [e, neg_neg]
    have := re_right h0 h1 ht; have k := k0 t ht
    rw [e', scF_neg]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, congrArg Neg.neg this⟩ <;> simp only [neg_re, neg_im] <;>
      linarith [k.1, k.2]
  · obtain ⟨t, ht, e⟩ := h
    have e' : z = -cis t := by rw [e, neg_neg]
    have := im_top h0 h1 ht; have k := k1 t ht
    rw [e', scF_neg]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, congrArg Neg.neg this⟩ <;> simp only [neg_re, neg_im] <;>
      linarith [k.1, k.2]

theorem F_onto_side {w : ℂ} {i : Fin 4} (hw : w ∈ boxC (scA θ) (scB θ))
    (h : w ∈ boxS (scA θ) (scB θ) i) : ∃ z ∈ arc θ i, scF (cis (2 * θ)) z = w := by
  have k0 : ∀ y ∈ Icc (-scB θ) (scB θ), ∃ t ∈ Icc (-θ) θ,
      scF (cis (2 * θ)) (cis t) = ⟨scA θ, y⟩ := fun y hy => by
    rw [← image_right h0 h1] at hy
    obtain ⟨t, ht, e⟩ := hy
    exact ⟨t, ht, Complex.ext (re_right h0 h1 ht) e⟩
  have k1 : ∀ x ∈ Icc (-scA θ) (scA θ), ∃ t ∈ Icc θ (Real.pi - θ),
      scF (cis (2 * θ)) (cis t) = ⟨-x, scB θ⟩ := fun x hx => by
    rw [← image_top h0 h1] at hx
    obtain ⟨t, ht, e⟩ := hx
    refine ⟨t, ht, Complex.ext ?_ (im_top h0 h1 ht)⟩
    simp only at e ⊢; linarith
  fin_cases i <;> simp only [boxS, Matrix.cons_val, mem_ofPred_eq, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at h
  · obtain ⟨t, ht, e⟩ := k0 w.im hw.2
    exact ⟨cis t, ⟨t, ht, rfl⟩, by rw [e]; exact Complex.ext h.symm rfl⟩
  · obtain ⟨t, ht, e⟩ := k1 (-w.re) ⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩
    exact ⟨cis t, ⟨t, ht, rfl⟩, by rw [e]; exact Complex.ext (neg_neg _) h.symm⟩
  · obtain ⟨t, ht, e⟩ := k0 (-w.im) ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩
    refine ⟨-cis t, ⟨t, ht, (neg_neg _).symm⟩, ?_⟩
    rw [scF_neg, e]; exact Complex.ext h.symm (neg_neg _)
  · obtain ⟨t, ht, e⟩ := k1 w.re hw.1
    refine ⟨-cis t, ⟨t, ht, (neg_neg _).symm⟩, ?_⟩
    rw [scF_neg, e]; exact Complex.ext (neg_neg _) h.symm

theorem F_injOn : InjOn (scF (cis (2 * θ))) (Metric.closedBall 0 1) :=
  injOn_scF (norm_cis _) (par_ne h0 h1)

/-- A point of the circle goes to a side exactly if it lies in the arc. -/
theorem F_side_iff {z : ℂ} (hz : ‖z‖ ≤ 1) (i : Fin 4) :
    scF (cis (2 * θ)) z ∈ boxS (scA θ) (scB θ) i ∧ scF (cis (2 * θ)) z ∈ boxC (scA θ) (scB θ) ↔
      z ∈ arc θ i := by
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨y, hy, e⟩ := F_onto_side h0 h1 h3 h2
    have := F_injOn h0 h1 (by simp [arc_norm hy]) (by simpa using hz) e
    rwa [← this]
  · intro h; exact ⟨(F_arc h0 h1 h).2, (F_arc h0 h1 h).1⟩

theorem F_ball : scF (cis (2 * θ)) '' Metric.ball 0 1 = boxO (scA θ) (scB θ) := by
  set F := scF (cis (2 * θ))
  have hA := scA_pos h0 h1
  have hB := scB_pos h0 h1
  have hdiff : DifferentiableOn ℂ F (Metric.ball 0 1) := fun z hz =>
    (hasDerivAt_scF (norm_cis _) (by simpa using hz)).differentiableAt.differentiableWithinAt
  have hbc : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall 0 1 := Metric.ball_subset_closedBall
  have hF0 : F 0 = 0 := by simp [F, scF]
  have h0B : (0 : ℂ) ∈ F '' Metric.ball 0 1 := ⟨0, by simp, hF0⟩
  have h0R : (0 : ℂ) ∈ boxO (scA θ) (scB θ) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hA, hB]
  have hdisj : ∀ w ∈ F '' Metric.ball 0 1, w ∈ boxC (scA θ) (scB θ) → w ∈ boxO (scA θ) (scB θ) := by
    rintro _ ⟨z, hz, rfl⟩ hC
    by_contra hO
    obtain ⟨i, hi⟩ := box_side hC hO
    obtain ⟨y, hy, e⟩ := F_onto_side h0 h1 hC hi
    have := F_injOn h0 h1 (by simp [arc_norm hy]) (hbc hz) e
    rw [← this, mem_ball_zero_iff, arc_norm hy] at hz; exact lt_irrefl _ hz
  have hopen : IsOpen (F '' Metric.ball 0 1) :=
    isOpen_image_holo Metric.isOpen_ball hdiff ((F_injOn h0 h1).mono hbc)
  apply Subset.antisymm
  · have hconn : IsPreconnected (F '' Metric.ball 0 1) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.image _ hdiff.continuousOn
    refine hconn.subset_left_of_subset_union (isOpen_boxO _ _) (isClosed_boxC _ _).isOpen_compl
      (disjoint_left.2 fun w hw hw' => hw' (boxO_subset _ _ hw)) (fun w hw => ?_) ⟨0, h0B, h0R⟩
    by_cases hC : w ∈ boxC (scA θ) (scB θ)
    · exact Or.inl (hdisj w hw hC)
    · exact Or.inr hC
  · have hcl : IsClosed (F '' Metric.closedBall 0 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (contF h0 h1)).isClosed
    refine (convex_boxO _ _).isPreconnected.subset_left_of_subset_union hopen hcl.isOpen_compl
      (disjoint_left.2 fun w hw hw' => hw' (image_mono hbc hw)) (fun w hw => ?_) ⟨0, h0R, h0B⟩
    by_cases hC : w ∈ F '' Metric.closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hC
      rcases lt_or_eq_of_le (by simpa using hz : ‖z‖ ≤ 1) with h | h
      · exact Or.inl ⟨z, by simpa using h, rfl⟩
      · obtain ⟨i, hi⟩ := arc_cover h0 h
        exact absurd hw (side_notMem (F_arc h0 h1 hi).2)
    · exact Or.inr hC

theorem F_closedBall : scF (cis (2 * θ)) '' Metric.closedBall 0 1 = boxC (scA θ) (scB θ) := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rcases lt_or_eq_of_le (by simpa using hz : ‖z‖ ≤ 1) with h | h
    · refine boxO_subset _ _ ?_
      rw [← F_ball h0 h1]; exact ⟨z, by simpa using h, rfl⟩
    · obtain ⟨i, hi⟩ := arc_cover h0 h; exact (F_arc h0 h1 hi).1
  · intro w hw
    by_cases hO : w ∈ boxO (scA θ) (scB θ)
    · rw [← F_ball h0 h1] at hO; exact image_mono Metric.ball_subset_closedBall hO
    · obtain ⟨i, hi⟩ := box_side hw hO
      obtain ⟨z, hz, e⟩ := F_onto_side h0 h1 hw hi
      exact ⟨z, by simp [arc_norm hz], e⟩

end
end CriticalFK.P30
