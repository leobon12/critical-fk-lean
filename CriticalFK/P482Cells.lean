import CriticalFK.P482Cell

/-! The cells of a selection do not overlap, and each contains its part of the ring. -/
noncomputable section
open Set Filter Topology Metric Complex
namespace CriticalFK.P482
open InteractingSLE.WangWu
open LQGMetric.JordanMap (IsJordanCurve)

variable {Q : ℝ → ℝ → ℂ} {k m M : ℤ} {c : ℤ → ℤ} (h : Good Q k m M c)
include h

theorem Good.jordan (l : ℤ) : IsJordanCurve (C Q k c l) :=
  (square_ext (h.φ_cont l) (h.φ_inj l)).choose_spec.2.2

theorem Good.φ_le (l : ℤ) {z : ℂ} (hz : z ∈ bd) : ‖φ Q k c l z‖ ≤ 1 := by
  unfold φ
  split_ifs
  · exact h.ring.le_one _ (by simp)
  · exact h.ring.le_one _ hz.1.2

theorem Good.C_ball (l : ℤ) : C Q k c l ⊆ closedBall 0 1 := by
  rintro _ ⟨z, hz, rfl⟩; exact mem_closedBall_zero_iff.2 (h.φ_le l hz)

theorem Good.In_ball (l : ℤ) : jordanIn (C Q k c l) ⊆ ball 0 1 :=
  IGBlueprint.Lib.N30_1Disk.jordanIn_subset_ball (h.jordan l) (h.C_ball l)

omit h in
theorem C_top {l : ℤ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : Q (T k c l x) 1 ∈ C Q k c l :=
  ⟨⟨x, 1⟩, ⟨⟨hx, by simp⟩, by simp⟩, by simp [φ]⟩

theorem Good.C_left (l : ℤ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Q (c l / k) s ∈ C Q k c l :=
  ⟨⟨0, s⟩, ⟨⟨by simp, hs⟩, by simp⟩, by rw [h.φ_eq l (Or.inl rfl)]; simp [T_zero]⟩

theorem Good.C_right (l : ℤ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Q (c (l + 1) / k) s ∈ C Q k c l :=
  ⟨⟨1, s⟩, ⟨⟨by simp, hs⟩, by simp⟩, by rw [h.φ_eq l (Or.inr (Or.inl rfl))]; simp [T_one]⟩

theorem Good.dvd_of_shift {l j n : ℤ} (e : (c j : ℝ) = c l + n * k) : M ∣ l - j := by
  rw [← h.shift] at e
  have := h.sel.mono.injective (show c j = c (l + n * M) by exact_mod_cast e)
  exact ⟨-n, by rw [this]; ring⟩

/-- A crosscut of the selection which is not a side of the cell `l` is disjoint from its boundary. -/
theorem Good.crosscut_disj {l j : ℤ} (h1 : ¬ M ∣ l - j) (h2 : ¬ M ∣ l + 1 - j) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Q (c j / k) s ∉ C Q k c l := by
  intro hm
  have hk := h.kR
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0, show (c j : ℝ) / k = (c j + (0:ℝ)) / k by simp] at hm
    rcases h.mem_C0 (by simp) hm with a | ⟨-, a⟩
    · exact h1 a
    · exact h2 a
  · obtain ⟨n, x, hx, e, -⟩ := h.mem_C ⟨h0, hs.2⟩ hm
    have e' : (c j : ℝ) = T k c l x * k + n * k := by
      rw [← add_mul, ← e, div_mul_cancel₀ _ hk.ne']
    obtain ⟨a, b⟩ := h.T_le (l := l) hx
    rcases a.eq_or_lt with a | a
    · exact h1 (h.dvd_of_shift (n := n) (by linarith))
    rcases b.eq_or_lt with b | b
    · exact h2 (h.dvd_of_shift (n := n) (by linarith))
    have g1 : c (l + n * M) < c j := by
      have : (c (l + n * M) : ℝ) < c j := by rw [h.shift]; linarith
      exact_mod_cast this
    have g2 : c j < c (l + 1 + n * M) := by
      have : (c j : ℝ) < c (l + 1 + n * M) := by rw [h.shift]; linarith
      exact_mod_cast this
    have := h.sel.mono.lt_iff_lt.1 g1
    have := h.sel.mono.lt_iff_lt.1 g2
    omega

theorem Good.unit_notin (l : ℤ) {u : ℂ} (hu : ‖u‖ = 1) : u ∉ jordanIn (C Q k c l) := by
  intro hi
  have := mem_ball_zero_iff.1 (h.In_ball l hi)
  linarith

/-- A preconnected set off the boundary of the cell which touches the circle does not meet the inside. -/
theorem Good.notin {l : ℤ} {S : Set ℂ} (hS : IsPreconnected S) (hd : ∀ z ∈ S, z ∉ C Q k c l) {u : ℂ} (hu : u ∈ S)
    (hu1 : ‖u‖ = 1) {z : ℂ} (hz : z ∈ S) : z ∉ jordanIn (C Q k c l) := fun hi =>
  disjoint_left.1 (disjoint_jordanIn_jordanOut _) hi
    (outside_of_unit (h.jordan l) (h.C_ball l) hS (disjoint_left.2 hd) hu hu1 hz)

theorem Good.crosscut (l j : ℤ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : Q (c j / k) s ∉ jordanIn (C Q k c l) := by
  have hoff : ∀ {z}, z ∈ C Q k c l → z ∉ jordanIn (C Q k c l) := fun hz hi => hi.1 hz
  by_cases h1 : M ∣ l - j
  · obtain ⟨n, hn⟩ := h1
    have : Q (c j / k) s = Q (c l / k) s := by
      rw [show l = j + n * M by linarith [mul_comm M n], h.shift, add_div, mul_div_cancel_right₀ _ h.kR.ne',
        h.ring.per_int]
    rw [this]; exact hoff (h.C_left l hs)
  by_cases h2 : M ∣ l + 1 - j
  · obtain ⟨n, hn⟩ := h2
    have : Q (c j / k) s = Q (c (l + 1) / k) s := by
      rw [show l + 1 = j + n * M by linarith [mul_comm M n], h.shift, add_div, mul_div_cancel_right₀ _ h.kR.ne',
        h.ring.per_int]
    rw [this]; exact hoff (h.C_right l hs)
  have hS : IsPreconnected ((fun s => Q (c j / k) s) '' Icc 0 1) := isPreconnected_Icc.image _
    (h.ring.cont.comp (by fun_prop : Continuous fun s : ℝ => ((c j : ℝ) / k, s))).continuousOn
  refine h.notin hS ?_ ⟨1, by simp, rfl⟩ (h.ring.top _) ⟨s, hs, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact h.crosscut_disj h1 h2 hr

/-- **The inside of a cell does not meet the boundary of another.** -/
theorem Good.In_C {l j : ℤ} (hlj : ¬ M ∣ l - j) {z : ℂ} (hz : z ∈ C Q k c j) : z ∉ jordanIn (C Q k c l) := by
  have h3 := h.three
  obtain ⟨w, hw, rfl⟩ := hz
  by_cases h0 : w.im = 0
  swap
  · rw [h.φ_eq j (Or.inr (Or.inr h0))]
    rcases hw.2 with a | a | a | a
    · exact (h0 a).elim
    · rw [a, T_zero]; exact h.crosscut l j hw.1.2
    · rw [a, T_one]; exact h.crosscut l (j + 1) hw.1.2
    · rw [a]; exact h.unit_notin l (h.ring.top _)
  rw [φ, ite_eq_left h0]
  have hb : Continuous fun y : ℝ => Q ((c j + y) / k) 0 :=
    h.ring.cont.comp (by fun_prop : Continuous fun y : ℝ => ((c j + y) / k, (0:ℝ)))
  have hcc (j : ℤ) : IsPreconnected ((fun s => Q (c j / k) s) '' Icc 0 1) := isPreconnected_Icc.image _
    (h.ring.cont.comp (by fun_prop : Continuous fun s : ℝ => ((c j : ℝ) / k, s))).continuousOn
  rcases hw.1.1.2.eq_or_lt with h1 | h1
  · rw [h1, h.glue]; exact h.crosscut l (j + 1) (by simp)
  rcases hw.1.1.1.eq_or_lt with h2 | h2
  · rw [← h2, add_zero]; exact h.crosscut l j (by simp)
  by_cases h4 : M ∣ l + 1 - j
  · -- go to the right
    have h5 : ¬ M ∣ l - (j + 1) := by
      intro h5
      have := dvd_sub h4 h5
      rw [show l + 1 - j - (l - (j + 1)) = 2 by ring] at this
      exact absurd (Int.le_of_dvd (by norm_num) this) (by omega)
    have h6 : ¬ M ∣ l + 1 - (j + 1) := by rwa [add_sub_add_right_eq_sub]
    refine h.notin (S := (fun y : ℝ => Q ((c j + y) / k) 0) '' Icc w.re 1 ∪ (fun s => Q (c (j + 1) / k) s) '' Icc 0 1)
      ?_ ?_ (Or.inr ⟨1, by simp, rfl⟩) (h.ring.top _) (Or.inl ⟨w.re, ⟨le_rfl, h1.le⟩, rfl⟩)
    · exact IsPreconnected.union (Q (c (j + 1) / k) 0) ⟨1, ⟨h1.le, le_rfl⟩, h.glue j⟩ ⟨0, by simp, rfl⟩
        (isPreconnected_Icc.image _ hb.continuousOn) (hcc _)
    · rintro _ (⟨y, hy, rfl⟩ | ⟨s, hs, rfl⟩)
      · intro hm
        rcases hy.2.eq_or_lt with h7 | h7
        · dsimp only at hm; rw [h7, h.glue] at hm
          exact h.crosscut_disj h5 h6 (by simp) hm
        · rcases h.mem_C0 ⟨h2.le.trans hy.1, h7⟩ hm with a | ⟨a, -⟩
          · exact hlj a
          · linarith [hy.1]
      · exact h.crosscut_disj h5 h6 hs
  · refine h.notin (S := (fun y : ℝ => Q ((c j + y) / k) 0) '' Icc 0 w.re ∪ (fun s => Q (c j / k) s) '' Icc 0 1)
      ?_ ?_ (Or.inr ⟨1, by simp, rfl⟩) (h.ring.top _) (Or.inl ⟨w.re, ⟨h2.le, le_rfl⟩, rfl⟩)
    · exact IsPreconnected.union (Q (c j / k) 0) ⟨0, ⟨le_rfl, h2.le⟩, by simp⟩ ⟨0, by simp, rfl⟩
        (isPreconnected_Icc.image _ hb.continuousOn) (hcc _)
    · rintro _ (⟨y, hy, rfl⟩ | ⟨s, hs, rfl⟩)
      · intro hm
        rcases h.mem_C0 ⟨hy.1, hy.2.trans_lt h1⟩ hm with a | ⟨-, a⟩
        · exact hlj a
        · exact h4 a
      · exact h.crosscut_disj hlj h4 hs

theorem Good.In_conn (l : ℤ) : IsPreconnected (jordanIn (C Q k c l)) := by
  obtain ⟨H, -, h2, -⟩ := square_ext (h.φ_cont l) (h.φ_inj l)
  change _root_.IsPreconnected (jordanIn (φ Q k c l '' bd))
  rw [← h2]
  have : Convex ℝ sqo := ((convex_Ioo (0:ℝ) 1).is_linear_preimage reLm.isLinear).inter
    ((convex_Ioo (0:ℝ) 1).is_linear_preimage imLm.isLinear)
  have h4 : _root_.IsPreconnected sqo := this.isPreconnected
  exact h4.image _ H.continuous.continuousOn

theorem Good.C_closure (l : ℤ) : C Q k c l ⊆ closure (jordanIn (C Q k c l)) :=
  (frontier_jordanIn (h.jordan l)).symm.subset.trans frontier_subset_closure

theorem Good.mid (l j : ℤ) (hm : Q (T k c l (1/2)) 1 ∈ C Q k c j) : M ∣ l - j := by
  obtain ⟨n, x, hx, e, -⟩ := h.mem_C (by simp) hm
  rw [← h.T_shift] at e
  obtain ⟨a, b⟩ := h.T_lt (l := l) (x := 1/2) (by norm_num)
  obtain ⟨a', b'⟩ := h.T_le (l := j + n * M) hx
  rw [← e] at a' b'
  exact ⟨n, by rw [h.cell_unique a b a' b']; ring⟩

/-- **The insides of two cells are disjoint.** -/
theorem Good.In_In {l j : ℤ} (hlj : ¬ M ∣ l - j) : Disjoint (jordanIn (C Q k c l)) (jordanIn (C Q k c j)) := by
  have hd : Disjoint (jordanIn (C Q k c l)) (C Q k c j) := disjoint_right.2 fun z hz => h.In_C hlj hz
  rcases InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut (h.jordan j) (h.In_conn l) hd
    with h1 | h1
  · exfalso
    have h2 := (h.C_closure l).trans (closure_mono h1) (C_top (l := l) (x := 1/2) (by norm_num))
    rw [closure_jordanIn (h.jordan j)] at h2
    rcases h2 with h2 | h2
    · exact h.unit_notin j (h.ring.top _) h2
    · exact hlj (h.mid l j h2)
  · exact (disjoint_jordanIn_jordanOut _).symm.mono_left h1

/-- **Each cell contains its part of the ring.** -/
theorem Good.cover (l : ℤ) {x s : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    Q (T k c l x) s ∈ C Q k c l ∪ jordanIn (C Q k c l) := by
  let P : Set ℂ := (fun p : ℝ × ℝ => Q (T k c l p.1) p.2) '' (Ioo 0 1 ×ˢ Ioo 0 1)
  have hq : Continuous fun p : ℝ × ℝ => Q (T k c l p.1) p.2 :=
    h.ring.cont.comp (by unfold T; fun_prop : Continuous fun p : ℝ × ℝ => (T k c l p.1, p.2))
  have hP : IsPreconnected P := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hq.continuousOn
  have hPC : Disjoint P (C Q k c l) := by
    rw [disjoint_left]
    rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩ hm
    have hx' : x ∈ Ioo (0:ℝ) 1 := hx
    have hs' : s ∈ Ioo (0:ℝ) 1 := hs
    obtain ⟨n, y, hy, e, h1⟩ := h.mem_C (θ := T k c l x) ⟨hs'.1, hs'.2.le⟩ hm
    rw [← h.T_shift] at e
    obtain ⟨a, b⟩ := h.T_lt (l := l) hx'
    obtain ⟨a', b'⟩ := h.T_le (l := l + n * M) hy
    rw [← e] at a' b'
    have h2 := h.cell_unique a b a' b'
    rw [← h2] at e
    have h3 : x = y := by
      have := h.lt l; have hk := h.kR
      rw [T, T, div_left_inj' hk.ne'] at e
      have h4 : (x - y) * (c (l + 1) - c l) = 0 := by linear_combination e
      rcases mul_eq_zero.1 h4 with q | q <;> linarith
    rcases h1 with h1 | h1 | h1
    · linarith [hx'.1]
    · linarith [hx'.2]
    · linarith [hs'.2]
  have hPin : P ⊆ jordanIn (C Q k c l) := by
    refine (InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut (h.jordan l) hP hPC).resolve_right
      fun h1 => ?_
    obtain ⟨δ, hδ, hcol⟩ := collar h.ring
    have hu := h.C_closure l (C_top (l := l) (x := 1/2) (by norm_num))
    obtain ⟨z, hz, hz'⟩ := Metric.mem_closure_iff.1 hu δ hδ
    have hz1 : 1 - δ < ‖z‖ := by
      have h2 := h.ring.top (T k c l (1/2))
      have h3 := norm_sub_norm_le (Q (T k c l (1/2)) 1) z
      rw [← dist_eq_norm] at h3; linarith
    obtain ⟨θ, s, hs, rfl⟩ := hcol z (mem_ball_zero_iff.1 (h.In_ball l hz)) hz1
    have hray : IsPreconnected ((fun s => Q θ s) '' Ioc 0 1) := isPreconnected_Ioc.image _
      (h.ring.cont.comp (by fun_prop : Continuous fun s : ℝ => (θ, s))).continuousOn
    by_cases h4 : ∃ r ∈ Ioc (0:ℝ) 1, Q θ r ∈ C Q k c l
    · obtain ⟨r, hr, hr'⟩ := h4
      obtain ⟨n, x, hx, rfl, -⟩ := h.mem_C hr hr'
      rw [h.ring.per_int] at hz
      rcases hx.1.eq_or_lt with h5 | h5
      · rw [← h5, T_zero] at hz; exact hz.1 (h.C_left l ⟨hs.1.le, hs.2.le⟩)
      rcases hx.2.eq_or_lt with h6 | h6
      · rw [h6, T_one] at hz; exact hz.1 (h.C_right l ⟨hs.1.le, hs.2.le⟩)
      exact disjoint_left.1 (disjoint_jordanIn_jordanOut _) hz (h1 ⟨(x, s), ⟨⟨h5, h6⟩, hs⟩, rfl⟩)
    · push Not at h4
      refine h.notin hray ?_ ⟨1, by simp, rfl⟩ (h.ring.top θ) ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩ hz
      rintro _ ⟨r, hr, rfl⟩; exact h4 r hr
  have h1 : Q (T k c l x) s ∈ closure P := by
    have h2 : ((x, s) : ℝ × ℝ) ∈ closure (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
      rw [closure_prod_eq, closure_Ioo zero_ne_one]; exact ⟨hx, hs⟩
    exact image_closure_subset_closure_image hq ⟨(x, s), h2, rfl⟩
  have h2 := closure_mono hPin h1
  rw [closure_jordanIn (h.jordan l)] at h2
  exact h2.symm

#print axioms Good.cover
end CriticalFK.P482
