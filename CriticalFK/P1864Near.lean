import CriticalFK.P1864Det
import CriticalFK.P1864Chart
import CriticalFK.P475Near
import CriticalFK.P464Back

/-! P1864: **two inputs whose signed cells correspond have similar explorations** (`similar_of_show`). The half-plane field of an input is known from
the cells up to one dilation; it is compared with the reference marks 1, -1 for almost all factors, so no canonical scale is needed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1864
open S10 P231
open P110 (Mo)
open P475 (tv Cells GoodC push wimg)
open S04 (DiskAut autMap)
open S44 (levelLaw GoodMarks)

theorem ref_marks : GoodMarks 1 (-1) := by
  refine ⟨by simp [S04.boundaryCircle], by simp [S04.boundaryCircle], fun h => ?_⟩
  have := congrArg Complex.re h; norm_num at this

theorem ref_mid : P101.mid 1 (-1) = Complex.I := by
  have h1 := P101.mid_sq ref_marks.1 ref_marks.2.1
  have h2 := P101.mid_im ref_marks.1 ref_marks.2.1 ref_marks.2.2
  rw [one_mul] at h1
  have h3 : (P101.mid 1 (-1) - Complex.I) * (P101.mid 1 (-1) + Complex.I) = 0 := by linear_combination h1 - Complex.I_sq
  rcases mul_eq_zero.1 h3 with h | h
  · exact sub_eq_zero.1 h
  · rw [eq_neg_of_add_eq_zero_left h] at h2; simp at h2; linarith

/-- The inverse of the reference chart. -/
def W0 (u : ℂ) : ℂ := Complex.I * (1 - u) / (1 + u)

theorem W0_mo {w : ℂ} (hw : 0 ≤ w.im) : W0 (Mo 1 Complex.I w) = w := by
  have hd : w + Complex.I ≠ 0 := P110.mo_den (by simp) hw
  have e : Mo 1 Complex.I w = (Complex.I - w) / (w + Complex.I) := by
    unfold Mo; congr 1; linear_combination w * Complex.I_sq
  have h1 : 1 + Mo 1 Complex.I w = 2 * Complex.I / (w + Complex.I) := by rw [e, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
  have h2 : 1 - Mo 1 Complex.I w = 2 * w / (w + Complex.I) := by rw [e, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]; ring
  unfold W0
  rw [h1, h2, mul_div_assoc', div_div_div_cancel_right₀ hd, div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  ring

/-- The chart of the disk which carries the reference marks to x, y, after the dilation by `exp v`. -/
def phi (x y : ℂ) (v : ℝ) (u : ℂ) : ℂ := Mo x (P101.mid x y) (((Real.exp v : ℝ) : ℂ) * W0 u)

theorem phi_mo (x y : ℂ) (v : ℝ) {w : ℂ} (hw : 0 ≤ w.im) : phi x y v (Mo 1 Complex.I w) = Mo x (P101.mid x y) (((Real.exp v : ℝ) : ℂ) * w) := by
  unfold phi; rw [W0_mo hw]

theorem ref_mem {u : ℂ} (hu : u ∈ points dWin) : ∃ w ∈ points hWin, Mo 1 Complex.I w = u := by
  have := (P464.mo_bij' ref_marks).2.surjOn hu
  rwa [ref_mid] at this

theorem im_pos {w : ℂ} (h : w ∈ points hWin) : 0 < w.im := h

theorem phi_bij {x y : ℂ} (h : GoodMarks x y) (v : ℝ) :
    SupercriticalConformalCovariance.IsConformalBijection (phi x y v) (points dWin) (points dWin) := by
  have hb := P464.mo_bij' h
  have hr := P464.mo_bij' ref_marks
  rw [ref_mid] at hr
  have hv := Real.exp_pos v
  have hs : ∀ {w : ℂ}, w ∈ points hWin → ((Real.exp v : ℝ) : ℂ) * w ∈ points hWin := fun {w} hw => (dil_conf hv).maps hw
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu u' hu' e => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := ref_mem hu
    have h1 : 1 + Mo 1 Complex.I w ≠ 0 := by
      have hd : w + Complex.I ≠ 0 := P110.mo_den (by simp) (im_pos hw).le
      have e : 1 + Mo 1 Complex.I w = 2 * Complex.I / (w + Complex.I) := by
        rw [eq_div_iff hd, add_mul, Mo, div_mul_cancel₀ _ hd]; linear_combination w * Complex.I_sq
      rw [e]; exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hd
    have h2 : DifferentiableAt ℂ (fun u => ((Real.exp v : ℝ) : ℂ) * W0 u) (Mo 1 Complex.I w) := by
      unfold W0
      exact (differentiableAt_const _).mul (((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)).div
        ((differentiableAt_const _).add differentiableAt_id) h1)
    have h3 : DifferentiableAt ℂ (Mo x (P101.mid x y)) (((Real.exp v : ℝ) : ℂ) * W0 (Mo 1 Complex.I w)) := by
      rw [W0_mo (im_pos hw).le]
      exact hb.1.differentiableAt (hWin.isOpen.mem_nhds (hs hw))
    exact (DifferentiableAt.comp (g := Mo x (P101.mid x y)) (f := fun u => ((Real.exp v : ℝ) : ℂ) * W0 u) _ h3 h2).differentiableWithinAt
  · obtain ⟨w, hw, rfl⟩ := ref_mem hu
    rw [phi_mo _ _ _ (im_pos hw).le]; exact hb.2.mapsTo (hs hw)
  · obtain ⟨w, hw, rfl⟩ := ref_mem hu
    obtain ⟨w', hw', rfl⟩ := ref_mem hu'
    rw [phi_mo _ _ _ (im_pos hw).le, phi_mo _ _ _ (im_pos hw').le] at e
    rw [mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hv.ne') (hb.2.injOn (hs hw) (hs hw') e)]
  · obtain ⟨w, hw, rfl⟩ := hb.2.surjOn hz
    have hw2 : ((Real.exp (-v) : ℝ) : ℂ) * w ∈ points hWin := (dil_conf (Real.exp_pos (-v))).maps hw
    refine ⟨_, hr.2.mapsTo hw2, ?_⟩
    rw [phi_mo _ _ _ (im_pos hw2).le, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

theorem phi_conf {x y : ℂ} (h : GoodMarks x y) (v : ℝ) : MoT.Conf (phi x y v) dWin dWin :=
  ⟨(phi_bij h v).1, (phi_bij h v).2.injOn, (phi_bij h v).2.mapsTo⟩

theorem ball_points : Metric.ball (0 : ℂ) 1 = points dWin := (Metric.isOpen_ball.interior_eq).symm

/-- It is an automorphism. -/
theorem phi_aut {x y : ℂ} (h : GoodMarks x y) (v : ℝ) : ∃ B : DiskAut, EqOn (phi x y v) (autMap B) (points dWin) := by
  have hb := phi_bij h v
  rw [← ball_points] at hb ⊢
  exact P100.exists_aut_ball hb.1 hb.2

/-- The field in this chart, with the reference marks, is the dilated chord field. -/
theorem chord_phi {x y : ℂ} (h : GoodMarks x y) (v c : ℝ) (J : Fld dWin) :
    S44.chordField c 1 (-1) (pullAdd dWin (phi x y v) (fun _ => 0) J) = dil (Real.exp v) (S44.chordField c x y J) := by
  have cA := phi_conf h v
  have m1 := P231.mo_conf h
  have m2 := P231.mo_conf ref_marks
  have dl := dil_conf (Real.exp_pos v)
  rw [chord_eq c h, chord_eq c ref_marks, dil,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp cA.diff cA.inj cA.maps continuousOn_const m2.diff m2.inj m2.maps continuousOn_const,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp m1.diff m1.inj m1.maps continuousOn_const dl.diff dl.inj dl.maps continuousOn_const]
  simp only [zero_add, add_zero]
  refine IGBlueprint.Lib.PullAddCongr.pullAdd_congr (V := hWin) (fun z hz => ?_) _ _
  show phi x y v (Mo 1 (P101.mid 1 (-1)) z) = _
  rw [ref_mid]; exact phi_mo x y v (le_of_lt hz)

/-- For almost all factors the field in the chart is good and its cells are those of the field. -/
def NearGood (N : ℝ → Set (Fld dWin)) (c : ℝ) (x y : ℂ) (J : Fld dWin) : Prop :=
  ∀ᵐ v : ℝ, GoodC (phi x y v) c J ∧ pullAdd dWin (phi x y v) (fun _ => 0) J ∈ N c

theorem wimg_phi {x y : ℂ} (h : GoodMarks x y) (v : ℝ) : wimg (phi x y v) = dWin := by
  refine TopologicalSpace.Opens.ext ?_
  show points (wimg _) = points dWin
  rw [P475.wimg_pts (phi_conf h v), (phi_bij h v).2.image_eq]

/-- The cells in the chart. -/
theorem show_phi {x y : ℂ} (h : GoodMarks x y) {v c : ℝ} {J : Fld dWin} (hg : GoodC (phi x y v) c J) :
    push (phi x y v) (Show c (pullAdd dWin (phi x y v) (fun _ => 0) J)) = Show c J := by
  have h1 := hg.cells (phi_conf h v)
  rw [wimg_phi h v, IGBlueprint.Lib.N21_2.restrictField_self] at h1
  unfold Show
  rw [← h1]
  unfold push
  rw [image_image, image_image]

theorem push_push {f g h : ℂ → ℂ} (e : ∀ u ∈ points dWin, f (g u) = h u) {Q : Set (Set ℂ × ℝ)} (hQ : ∀ q ∈ Q, q.1 ⊆ points dWin) :
    push f (push g Q) = push h Q := by
  unfold push
  rw [image_image]
  refine image_congr fun q hq => Prod.ext ?_ rfl
  show f '' (g '' q.1) = h '' q.1
  rw [image_image]; exact image_congr fun u hu => e u (hQ q hq hu)

theorem push_inj {f : ℂ → ℂ} (hf : InjOn f (points dWin)) {Q Q' : Set (Set ℂ × ℝ)} (hQ : ∀ q ∈ Q, q.1 ⊆ points dWin)
    (hQ' : ∀ q ∈ Q', q.1 ⊆ points dWin) (e : push f Q = push f Q') : Q = Q' := by
  have key : ∀ {Q Q' : Set (Set ℂ × ℝ)}, (∀ q ∈ Q, q.1 ⊆ points dWin) → (∀ q ∈ Q', q.1 ⊆ points dWin) → push f Q = push f Q' → Q ⊆ Q' := by
    intro Q Q' hQ hQ' e q hq
    obtain ⟨q', h1, h2⟩ := (e ▸ mem_image_of_mem _ hq : (f '' q.1, q.2) ∈ push f Q')
    have h2 : (f '' q'.1, q'.2) = (f '' q.1, q.2) := h2
    have h3 : f '' q'.1 = f '' q.1 := (Prod.mk.inj h2).1
    have h4 : q'.2 = q.2 := (Prod.mk.inj h2).2
    have h5 : q'.1 = q.1 := (hf.image_eq_image_iff (hQ' q' h1) (hQ q hq)).1 h3
    rwa [show q = q' from Prod.ext h5.symm h4.symm]
  exact Subset.antisymm (key hQ hQ' e) (key hQ' hQ e.symm)

theorem show_sub (c : ℝ) (J : Fld dWin) : ∀ q ∈ Show c J, q.1 ⊆ points dWin := fun q hq => by
  obtain ⟨n, -, rfl⟩ := mem_show.1 hq
  exact P202.cell_le' _ _ _

/-- **Corresponding cells give similar explorations.** The constants may be different. -/
theorem similar_of_show {N : ℝ → Set (Fld dWin)}
    (hN : ∀ c c', ∀ J ∈ N c, ∀ J' ∈ N c', Show c J = Show c' J' → S44.crit (S44.chordField c 1 (-1) J) = S44.crit (S44.chordField c' 1 (-1) J'))
    {c c' : ℝ} {d d' : S05.MarkedD} {J J' : Fld dWin} (h : GoodNode c d J) (h' : GoodNode c' d' J') (g : NearGood N c d.1.2 d.2 J)
    (g' : NearGood N c' d'.1.2 d'.2 J') {A : DiskAut} (hx : autMap A d'.1.2 = d.1.2) (hy : autMap A d'.2 = d.2)
    (hf : S05.unitField 2 d'.1.1 = MoT.chg 2 dWin (autMap A) (S05.unitField 2 d.1.1)) (hs : push (autMap A) (Show c' J') = Show c J) :
    ∃ k : ℝ≥0, P100.Cov 2 A k d d' ∧ Similar k (gm c d J) (gm c' d' J') := by
  obtain ⟨ρ, hρ, k, hz⟩ := cov_of_marks h.marks h'.marks hx hy hf
  refine ⟨_, k, ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w, Real.exp w = ρ := ⟨Real.log ρ, Real.exp_log hρ⟩
  have qp : Measure.QuasiMeasurePreserving (fun v : ℝ => w + v) volume volume := (measurePreserving_add_left volume w).quasiMeasurePreserving
  obtain ⟨v, ⟨⟨a1, a2⟩, b1, b2⟩, s1, s2⟩ := (((qp.ae g).and g').and ((qp.ae h.scale).and h'.scale)).exists
  have e1 : Show c (pullAdd dWin (phi d.1.2 d.2 (w + v)) (fun _ => 0) J) = Show c' (pullAdd dWin (phi d'.1.2 d'.2 v) (fun _ => 0) J') := by
    refine push_inj (phi_bij h.marks (w + v)).2.injOn (show_sub _ _) (show_sub _ _) ?_
    rw [show_phi h.marks a1, ← hs, ← show_phi h'.marks b1]
    refine push_push (fun u hu => ?_) (show_sub _ _)
    obtain ⟨z, hz1, rfl⟩ := ref_mem hu
    have h0 := (im_pos hz1).le
    rw [phi_mo _ _ _ h0, phi_mo _ _ _ h0, hz _ (by rw [Complex.im_ofReal_mul]; exact mul_nonneg (Real.exp_pos v).le h0), ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add]
  have e2 := hN c c' _ a2 _ b2 e1
  rw [chord_phi h.marks, chord_phi h'.marks] at e2
  rw [e2] at s1
  unfold gm
  rw [S44.geometry_eq _ _ _ _ h.marks, S44.geometry_eq _ _ _ _ h'.marks]
  exact s1.cancel s2 (sq_add w v)

end CriticalFK.P1864
