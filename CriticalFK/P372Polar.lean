import CriticalFK.P125Cross
import QuantumZipper.Proofs.Complex.TopoEilenberg

/-! P372. Polar boxes around a point, in four frames turned by a right angle. A path across
the angles of a box meets a path across its radii (`P125.crossing`). -/
noncomputable section
open Set Topology Complex
namespace CriticalFK.P372

/-- Logarithmic polar coordinates in the frame `k`. -/
def polar (z : ℂ) (k : ℕ) (ζ : ℂ) : ℂ := z + I ^ k * exp ζ

def rect (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ := {ζ | (x₁ < ζ.im ∧ ζ.im < x₂) ∧ y₁ < ζ.re ∧ ζ.re < y₂}

def box (z : ℂ) (k : ℕ) (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ := polar z k '' rect x₁ x₂ y₁ y₂

/-- The coordinate in the frame `k`. -/
def coord (z : ℂ) (k : ℕ) (w : ℂ) : ℂ := log ((w - z) / I ^ k)

theorem I_pow_ne (k : ℕ) : (I : ℂ) ^ k ≠ 0 := pow_ne_zero _ I_ne_zero

theorem isOpen_rect (x₁ x₂ y₁ y₂ : ℝ) : IsOpen (rect x₁ x₂ y₁ y₂) :=
  ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)).inter
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const))

theorem convex_rect (x₁ x₂ y₁ y₂ : ℝ) : Convex ℝ (rect x₁ x₂ y₁ y₂) :=
  (((convex_Ioo x₁ x₂).linear_preimage imLm)).inter ((convex_Ioo y₁ y₂).linear_preimage reLm)

theorem continuous_polar (z : ℂ) (k : ℕ) : Continuous (polar z k) := by
  unfold polar; fun_prop

theorem isOpen_box (z : ℂ) (k : ℕ) (x₁ x₂ y₁ y₂ : ℝ) : IsOpen (box z k x₁ x₂ y₁ y₂) := by
  have h : polar z k = (Homeomorph.addLeft z) ∘ (Homeomorph.mulLeft₀ _ (I_pow_ne k)) ∘ exp := rfl
  rw [box, h, image_comp, image_comp]
  exact (Homeomorph.addLeft z).isOpenMap _ ((Homeomorph.mulLeft₀ _ (I_pow_ne k)).isOpenMap _
    (isOpenMap_exp _ (isOpen_rect _ _ _ _)))

theorem isPreconnected_box (z : ℂ) (k : ℕ) (x₁ x₂ y₁ y₂ : ℝ) :
    IsPreconnected (box z k x₁ x₂ y₁ y₂) :=
  (convex_rect _ _ _ _).isPreconnected.image _ (continuous_polar z k).continuousOn

theorem dist_polar (z : ℂ) (k : ℕ) (ζ : ℂ) : dist (polar z k ζ) z = Real.exp ζ.re := by
  simp [polar, dist_eq_norm, norm_exp]

theorem box_dist {z w : ℂ} {k : ℕ} {x₁ x₂ y₁ y₂ : ℝ} (h : w ∈ box z k x₁ x₂ y₁ y₂) :
    Real.exp y₁ < dist w z ∧ dist w z < Real.exp y₂ := by
  obtain ⟨ζ, ⟨-, h1, h2⟩, rfl⟩ := h
  rw [dist_polar]
  exact ⟨Real.exp_lt_exp.2 h1, Real.exp_lt_exp.2 h2⟩

theorem box_mono {z : ℂ} {k : ℕ} {x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ℝ} (h1 : x₁' ≤ x₁)
    (h2 : x₂ ≤ x₂') (h3 : y₁' ≤ y₁) (h4 : y₂ ≤ y₂') :
    box z k x₁ x₂ y₁ y₂ ⊆ box z k x₁' x₂' y₁' y₂' :=
  image_mono fun _ h => ⟨⟨h1.trans_lt h.1.1, h.1.2.trans_le h2⟩,
    ⟨h3.trans_lt h.2.1, h.2.2.trans_le h4⟩⟩

theorem coord_polar (z : ℂ) (k : ℕ) {ζ : ℂ} (h1 : -Real.pi < ζ.im) (h2 : ζ.im < Real.pi) :
    coord z k (polar z k ζ) = ζ := by
  rw [coord, polar, add_sub_cancel_left, mul_div_cancel_left₀ _ (I_pow_ne k), log_exp h1 h2.le]

theorem box_coord {z w : ℂ} {k : ℕ} {x₁ x₂ y₁ y₂ : ℝ} (h1 : -3 ≤ x₁) (h2 : x₂ ≤ 3)
    (h : w ∈ box z k x₁ x₂ y₁ y₂) : coord z k w ∈ rect x₁ x₂ y₁ y₂ ∧
      polar z k (coord z k w) = w ∧ (w - z) / I ^ k ∈ slitPlane := by
  obtain ⟨ζ, h, rfl⟩ := h
  have hp := Real.pi_gt_three
  have a1 : -Real.pi < ζ.im := by linarith [h.1.1]
  have a2 : ζ.im < Real.pi := by linarith [h.1.2]
  rw [coord_polar z k a1 a2]
  refine ⟨h, rfl, ?_⟩
  rw [polar, add_sub_cancel_left, mul_div_cancel_left₀ _ (I_pow_ne k)]
  rw [mem_slitPlane_iff_arg]
  refine ⟨?_, exp_ne_zero _⟩
  rw [← log_im, log_exp a1 a2.le]
  exact a2.ne

theorem polar_succ (z : ℂ) (k : ℕ) (ζ : ℂ) :
    polar z (k + 1) ζ = polar z k (ζ + (Real.pi / 2 : ℝ) * I) := by
  have : exp ((Real.pi / 2 : ℝ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  rw [polar, polar, exp_add, this]; ring

theorem box_succ {z w : ℂ} {k : ℕ} {x₁ x₂ y₁ y₂ : ℝ} (h : w ∈ box z (k + 1) x₁ x₂ y₁ y₂) :
    w ∈ box z k (x₁ + 157 / 100) (x₂ + 158 / 100) y₁ y₂ := by
  obtain ⟨ζ, h, rfl⟩ := h
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  refine ⟨_, ?_, (polar_succ z k ζ).symm⟩
  simp only [rect, Set.mem_ofPred_eq, add_im, add_re, mul_im, mul_re, ofReal_re, ofReal_im, I_re,
    I_im] at h ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

theorem coord_succ {z w : ℂ} {k : ℕ} {y₁ y₂ : ℝ}
    (h : w ∈ box z (k + 1) (-(1 / 10)) (1 / 10) y₁ y₂) :
    coord z k w = coord z (k + 1) w + (Real.pi / 2 : ℝ) * I := by
  obtain ⟨ζ, h, rfl⟩ := h
  have h1 := Real.pi_gt_d2
  rw [coord_polar z (k + 1) (by linarith [h.1.1]) (by linarith [h.1.2]), polar_succ,
    coord_polar]
  · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; linarith [h.1.1]
  · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; linarith [h.1.2]

/-- The coordinate along a path in a box. -/
theorem continuous_coord {z : ℂ} {k : ℕ} {x₁ x₂ y₁ y₂ : ℝ} (h1 : -3 ≤ x₁) (h2 : x₂ ≤ 3)
    {γ : C(unitInterval, ℂ)} (h : ∀ t, γ t ∈ box z k x₁ x₂ y₁ y₂) :
    Continuous fun t => coord z k (γ t) :=
  ((γ.continuous.sub continuous_const).div_const _).clog fun t => (box_coord h1 h2 (h t)).2.2

/-- Across the angles of the frame `k`, inside the radii `(a', b')`. -/
structure Angular (z : ℂ) (a' b' : ℝ) (k : ℕ) (γ : C(unitInterval, ℂ)) : Prop where
  mem : ∀ t, γ t ∈ box z k (-(3 / 10)) (19 / 10) a' b'
  start : γ 0 ∈ box z k (-(3 / 10)) (-(1 / 10)) a' b'
  stop : γ 1 ∈ box z k (17 / 10) (19 / 10) a' b'

/-- Across the radii `(a', b')`, near the first axis of the frame `k`. -/
structure Radial (z : ℂ) (a a' b' b : ℝ) (k : ℕ) (γ : C(unitInterval, ℂ)) : Prop where
  mem : ∀ t, γ t ∈ box z k (-(1 / 10)) (1 / 10) a b
  start : γ 0 ∈ box z k (-(1 / 10)) (1 / 10) a a'
  stop : γ 1 ∈ box z k (-(1 / 10)) (1 / 10) b' b

theorem meet_aux {z : ℂ} {a a' b' b : ℝ} {k : ℕ} {γ δ : C(unitInterval, ℂ)}
    (hγ : Angular z a' b' k γ) (h : ∀ t, δ t ∈ box z k (-(1 / 10)) (17 / 10) a b)
    (h0 : δ 0 ∈ box z k (-(1 / 10)) (17 / 10) a a')
    (h1 : δ 1 ∈ box z k (-(1 / 10)) (17 / 10) b' b) : ∃ s t, γ s = δ t := by
  let sw : ℂ → ℂ := fun ζ => ζ.im + ζ.re * I
  have hsw : Continuous sw := by fun_prop
  have re_sw : ∀ ζ, (sw ζ).re = ζ.im := fun ζ => by simp [sw]
  have im_sw : ∀ ζ, (sw ζ).im = ζ.re := fun ζ => by simp [sw]
  let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hpr : Continuous pr := continuous_projIcc
  have p0 : pr 0 = 0 := projIcc_left _
  have p1 : pr 1 = 1 := projIcc_right _
  have cγ := continuous_coord (by norm_num) (by norm_num) hγ.mem
  have cδ := continuous_coord (by norm_num) (by norm_num) h
  have mγ := fun t => (box_coord (by norm_num) (by norm_num) (hγ.mem t))
  have mδ := fun t => (box_coord (by norm_num) (by norm_num) (h t))
  have e0 := (box_coord (by norm_num) (by norm_num) hγ.start).1
  have e1 := (box_coord (by norm_num) (by norm_num) hγ.stop).1
  have f0 := (box_coord (by norm_num) (by norm_num) h0).1
  have f1 := (box_coord (by norm_num) (by norm_num) h1).1
  obtain ⟨s, -, t, -, he⟩ := P125.crossing (P := fun s => sw (coord z k (γ (pr s))))
    (Q := fun t => sw (coord z k (δ (pr t)))) (hsw.comp (cγ.comp hpr)) (hsw.comp (cδ.comp hpr))
    (fun t _ => by simp only [re_sw, p0]; linarith [e0.1.2, (mδ (pr t)).1.1.1])
    (fun t _ => by simp only [re_sw, p1]; linarith [e1.1.1, (mδ (pr t)).1.1.2])
    (fun s _ => by simp only [im_sw, p0]; linarith [f0.2.2, (mγ (pr s)).1.2.1])
    (fun s _ => by simp only [im_sw, p1]; linarith [f1.2.1, (mγ (pr s)).1.2.2])
  refine ⟨pr s, pr t, ?_⟩
  have hc : coord z k (γ (pr s)) = coord z k (δ (pr t)) :=
    Complex.ext (by simpa only [im_sw] using congrArg im he)
      (by simpa only [re_sw] using congrArg re he)
  rw [← (mγ (pr s)).2.1, ← (mδ (pr t)).2.1, hc]

theorem meet_same {z : ℂ} {a a' b' b : ℝ} {k : ℕ} {γ δ : C(unitInterval, ℂ)}
    (hγ : Angular z a' b' k γ) (hδ : Radial z a a' b' b k δ) : ∃ s t, γ s = δ t :=
  meet_aux hγ (fun t => box_mono le_rfl (by norm_num) le_rfl le_rfl (hδ.mem t))
    (box_mono le_rfl (by norm_num) le_rfl le_rfl hδ.start)
    (box_mono le_rfl (by norm_num) le_rfl le_rfl hδ.stop)

theorem meet_next {z : ℂ} {a a' b' b : ℝ} {k : ℕ} {γ δ : C(unitInterval, ℂ)}
    (hγ : Angular z a' b' k γ) (hδ : Radial z a a' b' b (k + 1) δ) : ∃ s t, γ s = δ t :=
  meet_aux hγ (fun t => box_mono (by norm_num) (by norm_num) le_rfl le_rfl (box_succ (hδ.mem t)))
    (box_mono (by norm_num) (by norm_num) le_rfl le_rfl (box_succ hδ.start))
    (box_mono (by norm_num) (by norm_num) le_rfl le_rfl (box_succ hδ.stop))

end CriticalFK.P372
