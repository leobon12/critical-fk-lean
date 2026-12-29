import CriticalFK.P482Select

/-! The cells of a selection: Jordan quadrilaterals between two crosscuts of the ring, whose open insides are
disjoint; the part of the ring between the two crosscuts lies in the closed inside. -/
noncomputable section
open Set Filter Topology Metric Complex
namespace CriticalFK.P482
open InteractingSLE.WangWu
open LQGMetric.JordanMap (IsJordanCurve)

/-- The boundary of the unit square. -/
def bd : Set ℂ := {z | (z.re ∈ Icc (0:ℝ) 1 ∧ z.im ∈ Icc (0:ℝ) 1) ∧ (z.im = 0 ∨ z.re = 0 ∨ z.re = 1 ∨ z.im = 1)}
def sq : Set ℂ := {z | z.re ∈ Icc (0:ℝ) 1 ∧ z.im ∈ Icc (0:ℝ) 1}
def sqo : Set ℂ := {z | z.re ∈ Ioo (0:ℝ) 1 ∧ z.im ∈ Ioo (0:ℝ) 1}

theorem sq_split {z : ℂ} (hz : z ∈ sq) : z ∈ bd ∨ z ∈ sqo := by
  by_cases h : z.im = 0 ∨ z.re = 0 ∨ z.re = 1 ∨ z.im = 1
  · exact Or.inl ⟨hz, h⟩
  · push Not at h
    exact Or.inr ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm h.2.1), lt_of_le_of_ne hz.1.2 h.2.2.1⟩,
      ⟨lt_of_le_of_ne hz.2.1 (Ne.symm h.1), lt_of_le_of_ne hz.2.2 h.2.2.2⟩⟩

/-- **Schoenflies for the square.** -/
theorem square_ext {φ : ℂ → ℂ} (hc : ContinuousOn φ bd) (hi : InjOn φ bd) :
    ∃ H : ℂ ≃ₜ ℂ, EqOn H φ bd ∧ H '' sqo = jordanIn (φ '' bd) ∧ IsJordanCurve (φ '' bd) := by
  have h1 : interior (Icc (0:ℝ) 1 ×ℂ Icc (0:ℝ) 1) = sqo := by rw [interior_reProdIm, interior_Icc]; rfl
  have hcl : IsClosed (Icc (0:ℝ) 1 ×ℂ Icc (0:ℝ) 1) := isClosed_Icc.reProdIm isClosed_Icc
  have h2 : frontier (Icc (0:ℝ) 1 ×ℂ Icc (0:ℝ) 1) = bd := by
    rw [hcl.frontier_eq, h1]
    ext z
    constructor
    · rintro ⟨h, h'⟩; exact (sq_split h).resolve_right h'
    · rintro ⟨h, h'⟩
      refine ⟨h, fun h3 => ?_⟩
      have a := h3.1.1; have b := h3.1.2; have c := h3.2.1; have d := h3.2.2
      rcases h' with e | e | e | e <;> linarith
  obtain ⟨g, hg1, -, hg2⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := Icc (0:ℝ) 1 ×ℂ Icc (0:ℝ) 1) (((convex_Icc (0:ℝ) 1).is_linear_preimage reLm.isLinear).inter
      ((convex_Icc (0:ℝ) 1).is_linear_preimage imLm.isLinear))
    (by rw [h1]; exact ⟨⟨1/2, 1/2⟩, by norm_num [sqo]⟩) ((isBounded_Icc 0 1).reProdIm (isBounded_Icc 0 1))
  rw [h1] at hg1; rw [h2] at hg2
  have hm : MapsTo g.symm (sphere 0 1) bd := by
    intro z hz; obtain ⟨w, hw, rfl⟩ := hg2 ▸ hz; simpa using hw
  have hc' : ContinuousOn (φ ∘ g.symm) (sphere 0 1) := hc.comp g.symm.continuous.continuousOn hm
  have hi' : InjOn (φ ∘ g.symm) (sphere 0 1) := hi.comp g.symm.injective.injOn hm
  have him : (φ ∘ g.symm) '' sphere 0 1 = φ '' bd := by
    rw [image_comp, ← hg2]; exact congrArg (φ '' ·) (g.symm_image_image bd)
  obtain ⟨E, hE1, hE2⟩ := IGBlueprint.Lib.N30_1Arc.exists_homeo_param hc' hi'
  refine ⟨g.trans E, fun z hz => ?_, ?_, him ▸ ⟨_, hc', hi', rfl⟩⟩
  · have := hE1 (g z) (hg2 ▸ mem_image_of_mem g hz)
    simpa using this
  · rw [← him, ← hE2, ← hg1, image_image]; rfl

theorem closure_sqo : sq ⊆ closure sqo := by
  have h1 : (Ioo (0:ℝ) 1 ×ℂ Ioo (0:ℝ) 1) = sqo := rfl
  rw [← h1, closure_reProdIm, closure_Ioo zero_ne_one]
  exact fun z hz => hz

/-- The ring covers a neighbourhood of the circle in the disc. -/
theorem collar {Q : ℝ → ℝ → ℂ} (h : Ring Q) : ∃ δ > 0, ∀ z : ℂ, ‖z‖ < 1 → 1 - δ < ‖z‖ →
    ∃ θ, ∃ s ∈ Ioo (0:ℝ) 1, Q θ s = z := by
  have hs {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : (1 + s) / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let q : ℝ → ℝ → ℂ := fun θ s => Q θ ((1 + s) / 2)
  have hq : Ring q := by
    refine ⟨h.cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, (1 + p.2) / 2)), fun θ s => h.per _ _,
      fun θ => ?_, fun θ s hs => h.low _ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_, fun u hu => ?_⟩
    · simp only [q]; norm_num; exact h.top θ
    · intro θ θ' s h1 s' h2 e
      obtain ⟨a, b⟩ := h.inj θ θ' _ ⟨by linarith [h1.1], by linarith [h1.2]⟩ _ (hs h2) e
      exact ⟨by linarith, b⟩
    · obtain ⟨θ, e⟩ := h.onto u hu; exact ⟨θ, by simp only [q]; norm_num; exact e⟩
  have he : Embedded q := fun θ θ' e => by
    simp only [q] at e; norm_num at e
    exact (h.inj θ θ' _ (by norm_num) _ (by norm_num) e).2
  obtain ⟨W, hW1, hW2, hW3⟩ := squeeze hq he (ρ := 1/2) (by norm_num) (by norm_num)
  have hK : IsCompact (closedBall (0:ℂ) 1 ∩ {z | ‖W z‖ ≤ 1/2}) :=
    (isCompact_closedBall 0 1).inter_right (isClosed_le W.continuous.norm continuous_const)
  have hK1 : ∀ z ∈ closedBall (0:ℂ) 1 ∩ {z | ‖W z‖ ≤ 1/2}, ‖z‖ < 1 := by
    rintro z ⟨h1, h2⟩
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 h1) fun h3 => ?_
    have : W z ∈ sphere (0:ℂ) 1 := hW2 ▸ mem_image_of_mem W (mem_sphere_zero_iff_norm.2 h3)
    rw [mem_sphere_zero_iff_norm] at this
    have h4 : ‖W z‖ ≤ 1/2 := h2
    linarith
  obtain ⟨r, hr, hr1⟩ : ∃ r < 1, ∀ z ∈ closedBall (0:ℂ) 1 ∩ {z | ‖W z‖ ≤ 1/2}, ‖z‖ ≤ r := by
    rcases (closedBall (0:ℂ) 1 ∩ {z | ‖W z‖ ≤ 1/2}).eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, one_pos, fun z hz => by rw [h0] at hz; exact hz.elim⟩
    · obtain ⟨w, hw, hw'⟩ := hK.exists_isMaxOn h0 continuous_norm.continuousOn
      exact ⟨‖w‖, hK1 w hw, fun z hz => hw' hz⟩
  refine ⟨1 - r, by linarith, fun z hz hz' => ?_⟩
  have h1 : 1/2 < ‖W z‖ := by
    by_contra hn
    have := hr1 z ⟨mem_closedBall_zero_iff.2 hz.le, not_lt.1 hn⟩
    linarith
  have h2 : ‖W z‖ ≤ 1 := mem_closedBall_zero_iff.1 (hW1 ▸ mem_image_of_mem W (mem_closedBall_zero_iff.2 hz.le))
  have hz0 : W z ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith
  have hsm : 2 * ‖W z‖ - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have h3 : W (q (ang hq (W z)) (2 * ‖W z‖ - 1)) = W z := by
    rw [hW3 _ _ hsm, ang_spec hq hz0, show 1 - 1/2 * (1 - (2 * ‖W z‖ - 1)) = ‖W z‖ by ring,
      mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 hz0)]
  have h4 := W.injective h3
  refine ⟨_, _, ⟨by linarith [hsm.1], ?_⟩, h4⟩
  refine lt_of_le_of_ne (by linarith) fun h5 => ?_
  have h6 : ‖q (ang hq (W z)) (2 * ‖W z‖ - 1)‖ = ‖z‖ := by rw [h4]
  simp only [q] at h6
  rw [h5, h.top] at h6
  linarith

section Cell
variable {Q : ℝ → ℝ → ℂ} {k m M : ℤ} {c : ℤ → ℤ}

/-- Angles of the cell `l`. -/
def T (k : ℤ) (c : ℤ → ℤ) (l : ℤ) (x : ℝ) : ℝ := (c l + x * (c (l + 1) - c l)) / k

/-- The boundary of the cell `l`: along the bottom only the selected slot. -/
def φ (Q : ℝ → ℝ → ℂ) (k : ℤ) (c : ℤ → ℤ) (l : ℤ) (z : ℂ) : ℂ :=
  if z.im = 0 then Q ((c l + z.re) / k) 0 else Q (T k c l z.re) z.im

def C (Q : ℝ → ℝ → ℂ) (k : ℤ) (c : ℤ → ℤ) (l : ℤ) : Set ℂ := φ Q k c l '' bd

theorem T_zero (l : ℤ) : T k c l 0 = c l / k := by simp [T]
theorem T_one (l : ℤ) : T k c l 1 = c (l + 1) / k := by simp [T]

variable (h : Good Q k m M c)
include h

theorem Good.kR : (0 : ℝ) < k := by exact_mod_cast h.kpos

theorem Good.lt (l : ℤ) : (c l : ℝ) < c (l + 1) := by exact_mod_cast h.sel.lt l

theorem Good.gap (l : ℤ) : (c (l + 1) : ℝ) - c l < k := by
  have h1 := h.sel.gap l; have h2 := h.short; have h3 := h.sel.lt l
  have : c (l + 1) - c l < k := by omega
  exact_mod_cast this

theorem Good.glue (l : ℤ) : Q ((c l + 1) / k) 0 = Q (c (l + 1) / k) 0 := by
  have := h.sel.glue l; push_cast at this; exact this

theorem Good.shift (l n : ℤ) : (c (l + n * M) : ℝ) = c l + n * k := by exact_mod_cast h.sel.per_mul l n

theorem Good.T_shift (l n : ℤ) (x : ℝ) : T k c (l + n * M) x = T k c l x + n := by
  have := h.kR.ne'
  rw [T, T, show l + n * M + 1 = l + 1 + n * M by ring, h.shift, h.shift]; field_simp; ring

/-- On the crosscuts and the top the boundary is the ring. -/
theorem Good.φ_eq (l : ℤ) {z : ℂ} (hz : z.re = 0 ∨ z.re = 1 ∨ z.im ≠ 0) :
    φ Q k c l z = Q (T k c l z.re) z.im := by
  unfold φ
  split_ifs with h0
  · rcases hz with e | e | e
    · rw [e, T_zero, h0]; simp
    · rw [e, T_one, h0, h.glue]
    · exact (e h0).elim
  · rfl

theorem Good.cell_unique {l j : ℤ} {y : ℝ} (h1 : (c l : ℝ) < y) (h2 : y < c (l + 1)) (h3 : (c j : ℝ) ≤ y)
    (h4 : y ≤ c (j + 1)) : l = j := by
  have e1 : c l < c (j + 1) := by exact_mod_cast h1.trans_le h4
  have e2 : c j < c (l + 1) := by exact_mod_cast h3.trans_lt h2
  have := h.sel.mono.lt_iff_lt.1 e1
  have := h.sel.mono.lt_iff_lt.1 e2
  omega

theorem Good.T_le {l : ℤ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (c l : ℝ) ≤ T k c l x * k ∧ T k c l x * k ≤ c (l + 1) := by
  have := h.lt l
  rw [T, div_mul_cancel₀ _ h.kR.ne']
  constructor <;> nlinarith [hx.1, hx.2]

theorem Good.T_lt {l : ℤ} {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : (c l : ℝ) < T k c l x * k ∧ T k c l x * k < c (l + 1) := by
  have := h.lt l
  rw [T, div_mul_cancel₀ _ h.kR.ne']
  constructor <;> nlinarith [hx.1, hx.2]

theorem Good.φ_cont (l : ℤ) : ContinuousOn (φ Q k c l) bd := by
  have h1 : bd ⊆ (bd ∩ {z | z.im = 0}) ∪ (bd ∩ {z | z.re = 0 ∨ z.re = 1 ∨ z.im = 1}) := by
    rintro z ⟨a, b | b⟩
    · exact Or.inl ⟨⟨a, Or.inl b⟩, b⟩
    · exact Or.inr ⟨⟨a, Or.inr b⟩, b⟩
  have hb : IsClosed bd := by
    have e : bd = sq ∩ {z | z.im = 0 ∨ z.re = 0 ∨ z.re = 1 ∨ z.im = 1} := rfl
    rw [e]
    refine IsClosed.inter (isClosed_Icc.reProdIm isClosed_Icc) ?_
    exact (isClosed_eq continuous_im continuous_const).union ((isClosed_eq continuous_re continuous_const).union
      ((isClosed_eq continuous_re continuous_const).union (isClosed_eq continuous_im continuous_const)))
  refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_ ?_ ?_) h1
  · have : Continuous fun z : ℂ => Q ((c l + z.re) / k) 0 :=
      h.ring.cont.comp (by fun_prop : Continuous fun z : ℂ => ((c l + z.re) / k, (0:ℝ)))
    refine this.continuousOn.congr fun z hz => ?_
    have h0 : z.im = 0 := hz.2
    simp only [φ, h0, ite_true]
  · have : Continuous fun z : ℂ => Q (T k c l z.re) z.im :=
      h.ring.cont.comp (by unfold T; fun_prop : Continuous fun z : ℂ => (T k c l z.re, z.im))
    refine this.continuousOn.congr fun z hz => h.φ_eq l ?_
    rcases hz.2 with a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · refine Or.inr (Or.inr ?_); have a' : z.im = 1 := a; rw [a']; exact one_ne_zero
  · exact hb.inter (isClosed_eq continuous_im continuous_const)
  · exact hb.inter ((isClosed_eq continuous_re continuous_const).union
      ((isClosed_eq continuous_re continuous_const).union (isClosed_eq continuous_im continuous_const)))

/-- Where the ring meets the boundary of a cell, positive height. -/
theorem Good.mem_C {l : ℤ} {θ s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (hm : Q θ s ∈ C Q k c l) :
    ∃ n : ℤ, ∃ x ∈ Icc (0:ℝ) 1, θ = T k c l x + n ∧ (x = 0 ∨ x = 1 ∨ s = 1) := by
  obtain ⟨z, hz, e⟩ := hm
  by_cases h0 : z.im = 0
  · rw [φ, ite_eq_left h0] at e
    exact absurd (h.ring.inj _ _ s hs 0 (by simp) e.symm).1 hs.1.ne'
  · rw [h.φ_eq l (Or.inr (Or.inr h0))] at e
    obtain ⟨e1, n, hn⟩ := h.ring.inj _ _ s hs _ hz.1.2 e.symm
    refine ⟨n, z.re, hz.1.1, by linarith, ?_⟩
    rcases hz.2 with a | a | a | a
    · exact (h0 a).elim
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (e1.trans a))

/-- The same at height zero. -/
theorem Good.mem_C0 {l j : ℤ} {y : ℝ} (hy : y ∈ Ico (0:ℝ) 1) (hm : Q ((c j + y) / k) 0 ∈ C Q k c l) :
    M ∣ l - j ∨ (y = 0 ∧ M ∣ l + 1 - j) := by
  obtain ⟨z, hz, e⟩ := hm
  by_cases h0 : z.im = 0
  · rw [φ, ite_eq_left h0] at e
    rcases hz.1.1.2.eq_or_lt with h1 | h1
    · rw [h1, h.glue, show (c (l + 1) : ℝ) / k = (c (l + 1) + (0:ℝ)) / k by simp] at e
      obtain ⟨a, b⟩ := h.inj _ _ 0 (by simp) y hy e
      exact Or.inr ⟨b.symm, a⟩
    · exact Or.inl (h.inj _ _ _ ⟨hz.1.1.1, h1⟩ y hy e).1
  · rw [h.φ_eq l (Or.inr (Or.inr h0))] at e
    have := (h.ring.inj _ _ _ ⟨lt_of_le_of_ne hz.1.2.1 (Ne.symm h0), hz.1.2.2⟩ 0 (by simp) e).1
    exact (h0 this).elim

theorem Good.φ_inj (l : ℤ) : InjOn (φ Q k c l) bd := by
  have h3 := h.three
  have hw : ∀ z ∈ bd, ∀ w ∈ bd, z.im = 0 → w.im = 0 → z.re < w.re → φ Q k c l z ≠ φ Q k c l w := by
    intro z hz w hw hz0 hw0 hlt e
    simp only [φ, hz0, hw0, ite_true] at e
    rcases hw.1.1.2.eq_or_lt with h1 | h1
    · rw [h1, h.glue, show (c (l + 1) : ℝ) / k = (c (l + 1) + (0:ℝ)) / k by simp] at e
      have := (h.inj _ _ _ ⟨hz.1.1.1, h1 ▸ hlt⟩ 0 (by simp) e).1
      rw [show l - (l + 1) = -1 by ring, dvd_neg] at this
      exact absurd (Int.le_of_dvd one_pos this) (by omega)
    · exact hlt.ne (h.inj _ _ _ ⟨hz.1.1.1, hlt.trans h1⟩ _ ⟨hw.1.1.1, h1⟩ e).2
  have hmix : ∀ z ∈ bd, ∀ w ∈ bd, z.im = 0 → w.im ≠ 0 → φ Q k c l z ≠ φ Q k c l w := by
    intro z _ w hw hz0 hw0 e
    rw [h.φ_eq l (z := w) (Or.inr (Or.inr hw0)), φ, ite_eq_left hz0] at e
    exact hw0 (h.ring.inj _ _ _ ⟨lt_of_le_of_ne hw.1.2.1 (Ne.symm hw0), hw.1.2.2⟩ 0 (by simp) e.symm).1
  intro z hz w hw' e
  by_cases h1 : z.im = 0 <;> by_cases h2 : w.im = 0
  · rcases lt_trichotomy z.re w.re with a | a | a
    · exact (hw z hz w hw' h1 h2 a e).elim
    · exact Complex.ext a (h1.trans h2.symm)
    · exact (hw w hw' z hz h2 h1 a e.symm).elim
  · exact (hmix z hz w hw' h1 h2 e).elim
  · exact (hmix w hw' z hz h2 h1 e.symm).elim
  · rw [h.φ_eq l (Or.inr (Or.inr h1)), h.φ_eq l (Or.inr (Or.inr h2))] at e
    obtain ⟨a, n, hn⟩ := h.ring.inj _ _ _ ⟨lt_of_le_of_ne hz.1.2.1 (Ne.symm h1), hz.1.2.2⟩ _ hw'.1.2 e
    have g1 := h.lt l; have g2 := h.gap l; have g3 := h.kR
    have hd : (z.re - w.re) * (c (l + 1) - c l) = n * k := by
      rw [← hn, T, T]; field_simp; ring
    have b1 := hz.1.1; have b2 := hw'.1.1
    have hn0 : n = 0 := by
      have u1 : (n : ℝ) * k < 1 * k := by rw [← hd]; nlinarith [b1.1, b1.2, b2.1, b2.2]
      have u2 : (-1 : ℝ) * k < n * k := by rw [← hd]; nlinarith [b1.1, b1.2, b2.1, b2.2]
      have v1 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right u1 g3.le
      have v2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right u2 g3.le
      have v1' : n < 1 := by exact_mod_cast v1
      have v2' : -1 < n := by exact_mod_cast v2
      omega
    rw [hn0, Int.cast_zero, zero_mul] at hd
    refine Complex.ext ?_ a
    rcases mul_eq_zero.1 hd with q | q <;> linarith

end Cell
#print axioms Good.φ_inj
end CriticalFK.P482
