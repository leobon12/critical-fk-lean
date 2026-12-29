import CriticalFK.P225Banks

/-!
# P225: the boundary data of a protected test and of the true restart agree

`data_match`: on every interval of the line where the coordinate change between the chart of a test and the chart of the future is
increasing, the word of the test and the word of the restart have the same height at some point which is no mark of either.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap)

/-- The word of a test with an incoming marker. -/
def fw (w : Side → ℝ) : Word := ⟨[(-w .left, -1)], [(w .right, -1)]⟩

theorem sign_sq (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]

theorem fw_data {w : Side → ℝ} (hw : ∀ s, 0 < w s) (s : Side) {x : ℝ} (hx : 0 < x) (hn : x ≠ w s) :
    s.sign * x ∉ (fw w).marks ∧ (fw w).heights 4 (s.sign * x) = if x < w s then s.sign * lam 4 else 0 := by
  have hat : (fw w).atSide s = [(s.sign * w s, -1)] := by cases s <;> simp [fw, Word.atSide, Side.select, Side.sign]
  have hx' : 0 < s.sign * (s.sign * x) := by rwa [sign_sq]
  have hne : ∀ m ∈ (fw w).atSide s, m.1 ≠ s.sign * x := fun m hm => by
    rw [hat, List.mem_singleton] at hm
    rw [hm]
    intro h
    have := congrArg (s.sign * ·) h
    simp only [sign_sq] at this
    exact hn this.symm
  refine ⟨fun hm => ?_, ?_⟩
  · rw [N7_1H.mem_marks] at hm
    have hs := hw .left
    have hs' := hw .right
    rcases hm with h | ⟨m, h, e⟩ | ⟨m, h, e⟩
    · rw [h, mul_zero] at hx'; exact lt_irrefl _ hx'
    · cases s
      · exact hne m h e
      · simp only [fw, List.mem_singleton] at h
        rw [h] at e; simp only [Side.sign] at e; linarith
    · cases s
      · simp only [fw, List.mem_singleton] at h
        rw [h] at e; simp only [Side.sign] at e; linarith
      · exact hne m h e
  · rw [N7_3Fin.heights_side s _ hx' hne, hat]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sign_sq, add_zero]
    by_cases h : x < w s
    · rw [ite_eq_left h, ite_eq_right (not_le.2 h)]; ring
    · rw [ite_eq_right h, ite_eq_left (not_lt.1 h)]; ring

theorem zero_data {z : ℝ} (hz : z ≠ 0) : z ∉ (Word.adjacent (-1) (-1)).marks ∧ (Word.adjacent (-1) (-1)).heights 4 z = 0 := by
  have hm : z ∉ (Word.adjacent (-1) (-1)).marks := fun hm => hz (by
    have h := tw_marks_false (b := (false, 0, 0)) rfl (x := z) (by rwa [tw_false _ rfl])
    exact h)
  obtain ⟨s, hs⟩ := N42_1Fin.exists_side hz
  have hs' : 0 < s.sign * z := hs
  have hat : (Word.adjacent (-1) (-1)).atSide s = [(0, -1)] := by cases s <;> rfl
  refine ⟨hm, ?_⟩
  rw [N7_3Fin.heights_side s _ hs' (by rw [hat]; simp [hz.symm]), hat]
  simp [hs'.le]

variable {X : Stage} {s₀ : ℝ≥0} {f φ : SphereMap} {V O : Set Sph} {u₀ : ℝ} {w : Side → ℝ}

/-- **The data agree at some point of every interval.** -/
theorem data_match (C : CutAt (Word.adjacent (-1) (-1)) X s₀) (hleave : ∀ a b : ℝ≥0, a < b → b ≤ s₀ → ∃ u ∈ Ioo a b, X.η u ∈ H)
    (hfi : InjOn f (closure half)) (hfo : IsOpen (f '' half)) (hu₀ : 0 ≤ u₀)
    (F : Flanks φ V (fun r : ℝ => f (pt (X.η r.toNNReal))) u₀ s₀ w)
    (hlast : ∀ r ≤ s₀, f (pt (X.η r)) ∈ O → f (pt (X.η r)) ∈ (fun r : ℝ => f (pt (X.η r.toNNReal))) '' Icc u₀ s₀)
    {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : StrictMonoOn g (Ioo a b)) {s e : Side} (hs : ∀ t ∈ Ioo a b, t ∈ s.ray) (he : ∀ t ∈ Ioo a b, g t ∈ e.ray)
    (hgr : ∀ t ∈ Ioo a b, f (X.zipChart s₀ (realPt (g t))) = φ (realPt t) ∧ φ (realPt t) ∈ O) :
    ∃ t ∈ Ioo a b, t ∉ (fw w).marks ∧ g t ∉ (X.reword (Word.adjacent (-1) (-1)) s₀).marks ∧
      (fw w).heights 4 t = (X.reword (Word.adjacent (-1) (-1)) s₀).heights 4 (g t) := by
  set c : ℝ → Sph := fun r : ℝ => f (pt (X.η r.toNNReal)) with hc
  have hcl : ∀ r ≤ s₀, pt (X.η r) ∈ closure half := fun r hr => C.geo.sub (C.mem_past.2 ⟨r, hr, rfl⟩)
  have hzcl : ∀ y : ℝ, X.zipChart s₀ (realPt y) ∈ closure half := fun y => C.geo.maps (N9_8.realPt_mem_closure_half y)
  -- the interval in the coordinate of the side
  obtain ⟨a', b', hab', hI⟩ : ∃ a' b' : ℝ, a' < b' ∧ ∀ x, x ∈ Ioo a' b' ↔ s.sign * x ∈ Ioo a b := by
    cases s
    · exact ⟨-b, -a, by linarith, fun x => by simp only [Side.sign, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith⟩
    · exact ⟨a, b, hab, fun x => by simp only [Side.sign, one_mul]⟩
  have hpos : ∀ x ∈ Ioo a' b', 0 < x := fun x hx => by
    have : 0 < s.sign * (s.sign * x) := hs _ ((hI x).1 hx)
    rwa [sign_sq] at this
  have hg0 : ∀ t ∈ Ioo a b, g t ≠ 0 := fun t ht h => by
    have : 0 < e.sign * g t := he t ht
    rw [h, mul_zero] at this; exact lt_irrefl _ this
  by_cases hout : ∃ x ∈ Ioo a' b', w s < x
  · -- beyond the flank
    obtain ⟨x, hx, hwx⟩ := hout
    obtain ⟨y, hy, hy'⟩ := F.off_arc s (a := max a' (w s)) (b := b') (le_max_right _ _) (max_lt hab' (hwx.trans hx.2))
    have hyI : y ∈ Ioo a' b' := ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩
    have hwy : w s < y := (le_max_right _ _).trans_lt hy.1
    have ht := (hI y).1 hyI
    obtain ⟨h1, h2⟩ := hgr _ ht
    have hoff : ∀ r ≤ s₀, X.zipChart s₀ (realPt (g (s.sign * y))) ≠ pt (X.η r) := fun r hr h => hy' (by
      rw [← h1, h] at h2 ⊢
      exact hlast r hr h2)
    obtain ⟨m1, m2⟩ := fw_data F.pos s (hpos y hyI) hwy.ne'
    have htr : X.zipChart s₀ (realPt (g (s.sign * y))) ∉ (X.segment s₀).trace := fun h => by
      obtain ⟨r, hr, h⟩ := C.mem_past.1 h; exact hoff r hr h
    rcases C.geo.bd e _ (he _ ht) with h | ⟨z, hz, h⟩
    · exact absurd h htr
    have hz0 : z ≠ 0 := fun h => by
      have : 0 < e.sign * z := hz
      rw [h, mul_zero] at this; exact lt_irrefl _ this
    have h3 : zipMap X s₀ (g (s.sign * y) : ℝ) = (z : ℂ) := OnePoint.coe_injective ((C.pt_zip' (N59_1Fin.real_mem _)).trans h)
    obtain ⟨-, n1, n2⟩ := C.word_free (k := 4) (hg0 _ ht) h3 (by rintro ⟨r, hr, h4⟩; exact hoff r hr.2 (h.trans (congrArg pt h4.symm))) (zero_data hz0).1
    exact ⟨_, ht, m1, n1, by rw [m2, n2, (zero_data hz0).2, ite_eq_right (not_lt.2 hwy.le)]⟩
  push Not at hout
  -- some point of the flank is over the open domain
  have hfl : ∀ x ∈ Ioo a' b', x < w s := fun x hx => by
    obtain ⟨y, hy1, hy2⟩ := exists_between hx.2
    exact hy1.trans_le (hout y ⟨hx.1.trans hy1, hy2⟩)
  obtain ⟨τ, t1, t2, t3⟩ := F.exists_time s
  have hsub : ∀ x ∈ Ioo a' b', x ∈ Icc 0 (w s) := fun x hx => ⟨(hpos x hx).le, (hfl x hx).le⟩
  have hτs : ∀ x ∈ Ioo a' b', (τ x).toNNReal ≤ s₀ := fun x hx => Real.toNNReal_le_iff_le_coe.2 (t2 x (hsub x hx)).1.2
  obtain ⟨x₀, hx₀, hx₀H⟩ : ∃ x ∈ Ioo a' b', X.η (τ x).toNNReal ∈ H := by
    by_contra hcon
    push Not at hcon
    obtain ⟨m, hm⟩ := exists_between hab'
    refine F.not_const s hab' (φ (realPt (s.sign * m))) fun x hx => ?_
    rw [← (t2 x (hsub x hx)).2, ← (t2 m (hsub m hm)).2]
    by_contra hne
    have hne' : τ x ≠ τ m := fun h => hne (by rw [h])
    have h5 : uIcc (τ x) (τ m) ⊆ τ '' uIcc x m :=
      intermediate_value_uIcc (t1.mono fun y hy => hsub y ((ordConnected_Ioo.uIcc_subset hx hm) hy))
    have h6 : min (τ x) (τ m) < max (τ x) (τ m) := min_lt_max.2 hne'
    have h7 : 0 ≤ min (τ x) (τ m) := hu₀.trans (le_min (t2 x (hsub x hx)).1.1 (t2 m (hsub m hm)).1.1)
    obtain ⟨r, hr, hrH⟩ := hleave (min (τ x) (τ m)).toNNReal (max (τ x) (τ m)).toNNReal ((Real.toNNReal_lt_toNNReal_iff (h7.trans_lt h6)).2 h6)
      (Real.toNNReal_le_iff_le_coe.2 (max_le (t2 x (hsub x hx)).1.2 (t2 m (hsub m hm)).1.2))
    obtain ⟨y, hy, hyr⟩ := h5 (show (r : ℝ) ∈ uIcc (τ x) (τ m) from
      ⟨((Real.toNNReal_lt_iff_lt_coe h7).1 hr.1).le, (Real.lt_toNNReal_iff_coe_lt.1 hr.2).le⟩)
    exact hcon y ((ordConnected_Ioo.uIcc_subset hx hm) hy) (by rw [hyr, Real.toNNReal_coe]; exact hrH)
  obtain ⟨ε, hε, hεI⟩ : ∃ ε > 0, Ioo (x₀ - ε) (x₀ + ε) ⊆ Ioo a' b' ∩ (fun x : ℝ => φ (realPt (s.sign * x))) ⁻¹' (f '' half) := by
    have h1 : (fun x : ℝ => φ (realPt (s.sign * x))) ⁻¹' (f '' half) ∈ 𝓝 x₀ :=
      (F.line_cont.comp (continuous_const.mul continuous_id)).continuousAt.preimage_mem_nhds
        (hfo.mem_nhds ⟨_, ⟨_, hx₀H, rfl⟩, (t2 x₀ (hsub x₀ hx₀)).2⟩)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 (inter_mem (Ioo_mem_nhds hx₀.1 hx₀.2) h1)
    rw [Real.ball_eq_Ioo] at h2
    exact ⟨ε, hε, h2⟩
  have hzip : ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), X.zipChart s₀ (realPt (g (s.sign * x))) = pt (X.η (τ x).toNNReal) ∧ X.η (τ x).toNNReal ∈ H := by
    intro x hx
    obtain ⟨h1, q, hq, h2⟩ := hεI hx
    have h3 := (hgr _ ((hI x).1 h1)).1
    have h4 := (t2 x (hsub x h1)).2
    have h5 : pt (X.η (τ x).toNNReal) = q := hfi (hcl _ (hτs x h1)) (subset_closure hq) (h4.trans h2.symm)
    refine ⟨hfi (hzcl _) (hcl _ (hτs x h1)) (h3.trans h4.symm), ?_⟩
    rw [← h5] at hq
    obtain ⟨z, hz, h6⟩ := hq
    exact OnePoint.coe_injective h6 ▸ hz
  rcases eq_or_ne e s with rfl | hes
  · -- the same side
    have hx₀' : x₀ ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith, by linarith⟩
    have ht := (hI x₀).1 hx₀
    obtain ⟨h1, h2⟩ := hzip x₀ hx₀'
    have h3 : zipMap X s₀ (g (e.sign * x₀) : ℝ) = X.η (τ x₀).toNNReal := OnePoint.coe_injective ((C.pt_zip' (N59_1Fin.real_mem _)).trans h1)
    obtain ⟨n1, n2⟩ := C.word_up (k := 4) (hg0 _ ht) (h3 ▸ h2)
    obtain ⟨m1, m2⟩ := fw_data F.pos e (hpos x₀ hx₀) (hfl x₀ hx₀).ne
    refine ⟨_, ht, m1, n1, ?_⟩
    rw [m2, n2, ite_eq_left (hfl x₀ hx₀)]
    have h4 : 0 < e.sign * g (e.sign * x₀) := he _ ht
    generalize g (e.sign * x₀) = G at h4
    clear * - h4
    cases e
    · simp only [Side.sign] at h4 ⊢; rw [ite_eq_left (by linarith)]; ring
    · simp only [Side.sign] at h4 ⊢; rw [ite_eq_right (by linarith)]; ring
  · -- the other side is impossible
    exfalso
    have hanti : ∀ x ∈ Ioo a' b', ∀ y ∈ Ioo a' b', x < y → e.sign * g (s.sign * y) < e.sign * g (s.sign * x) := by
      intro x hx y hy hxy
      have h1 := (hI x).1 hx
      have h2 := (hI y).1 hy
      cases s <;> cases e <;> simp only [Side.sign] at h1 h2 ⊢ <;> first | exact absurd rfl hes | skip
      · have := hg h2 h1 (by linarith); linarith
      · have := hg h1 h2 (by linarith); linarith
    have key : ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), ∀ y ∈ Ioo (x₀ - ε) (x₀ + ε), x < y → φ (realPt (s.sign * y)) = φ (realPt (s.sign * x)) := by
      intro x hx y hy hxy
      have hx' := (hεI hx).1
      have hy' := (hεI hy).1
      have m1 := t2 x (hsub x hx')
      have m2 := t2 y (hsub y hy')
      have h1 : τ y ≤ τ x := F.mono s (hsub x hx').1 hxy (hsub y hy').2 m2.1 m1.1 m2.2.symm m1.2.symm
      have h2 := C.bank_mono e (x₁ := e.sign * g (s.sign * x)) (x₂ := e.sign * g (s.sign * y)) (he _ ((hI y).1 hy')) (hanti x hx' y hy' hxy)
        (hτs x hx') (hτs y hy') (hzip x hx).2 (by rw [sign_sq]; exact (hzip x hx).1) (by rw [sign_sq]; exact (hzip y hy).1)
      have h3 : τ x = τ y := le_antisymm ((Real.toNNReal_le_toNNReal_iff (hu₀.trans m2.1.1)).1 h2) h1
      rw [← m1.2, ← m2.2, h3]
    refine F.not_const s (a := x₀ - ε) (b := x₀ + ε) (by linarith) (φ (realPt (s.sign * x₀))) fun x hx => ?_
    have hx₀' : x₀ ∈ Ioo (x₀ - ε) (x₀ + ε) := ⟨by linarith, by linarith⟩
    rcases lt_trichotomy x x₀ with h | h | h
    · exact (key x hx x₀ hx₀' h).symm
    · rw [h]
    · exact key x₀ hx₀' x hx h

end CriticalFK.P225
