import CriticalFK.P1192Defs

/-! P1192: ε-close labels, sizes and arcs give convergence of the scaled entry data, also of the
discrete parts (flags and order), at good labels. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1192
open I01 P564

theorem tendsto_inr {X : Type*} {l : Filter X} {f : X → Unit ⊕ ℝ} {r : ℝ}
    (h : ∀ ε > 0, ∀ᶠ x in l, ∃ a, f x = .inr a ∧ |a - r| < ε) : Tendsto f l (𝓝 (.inr r)) := by
  rw [nhds_inr]
  intro U hU
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hU)
  change ∀ᶠ x in l, f x ∈ U
  filter_upwards [h ε hε] with x ⟨a,ha,hr⟩
  rw [ha]
  exact hb (by rwa [Metric.mem_ball, Real.dist_eq])

theorem LabelNear.trans {ε δ : ℝ} {a b d : Unit ⊕ ℝ} (h1 : LabelNear ε a b)
    (h2 : LabelNear δ b d) : LabelNear (ε + δ) a d := by
  rcases a with a | a <;> rcases b with b | b <;> rcases d with d | d <;>
    simp only [LabelNear] at h1 h2 ⊢
  refine ⟨?_,h1.2.1,h1.2.2.trans h2.2.2⟩
  have := abs_sub_le a b d
  linarith [h1.1, h2.1]

/-- All labels converge, with their flags. -/
def LabelsTend {X : Type*} (l : Filter X) (f : X → ℕ → Unit ⊕ ℝ) (b : ℕ → Unit ⊕ ℝ) : Prop :=
  ∀ k, ∀ ε > 0, ∀ᶠ x in l, LabelNear ε (f x k) (b k)

/-- Labels inside of the disk are different. -/
def Distinct (b : ℕ → Unit ⊕ ℝ) : Prop := ∀ k n r, b k = .inr r → b n = .inr r → r ≠ 1 → k = n

section
variable {X : Type*} {l : Filter X} {f : X → ℕ → Unit ⊕ ℝ} {b : ℕ → Unit ⊕ ℝ}

theorem LabelsTend.label (h : LabelsTend l f b) (k : ℕ) : Tendsto (fun x => f x k) l (𝓝 (b k)) := by
  cases hb : b k with
  | inl u =>
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [h k 1 one_pos] with x hx
    rw [hb] at hx
    cases hf : f x k with
    | inl v => rfl
    | inr v => rw [hf] at hx; exact hx.elim
  | inr r =>
    refine tendsto_inr fun ε hε => ?_
    filter_upwards [h k ε hε] with x hx
    rw [hb] at hx
    cases hf : f x k with
    | inl v => rw [hf] at hx; exact hx.elim
    | inr v => rw [hf] at hx; exact ⟨v,rfl,hx.1⟩

theorem LabelsTend.inside (h : LabelsTend l f b) (hb1 : ∀ k r, b k = .inr r → r ≤ 1) (k : ℕ) :
    ∀ᶠ x in l, insideLabel (f x k) = insideLabel (b k) := by
  filter_upwards [h k 1 one_pos] with x hx
  cases hb : b k with
  | inl u => cases hf : f x k with
    | inl v => rfl
    | inr v => rw [hb, hf] at hx; exact hx.elim
  | inr r => cases hf : f x k with
    | inl v => rw [hb, hf] at hx; exact hx.elim
    | inr v =>
      rw [hb, hf] at hx
      have h1 : v < 1 ↔ r < 1 := by
        rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ne_eq, ne_eq, hx.2.2]
        exact ⟨fun q => ⟨hb1 k r hb,q.2⟩,fun q => ⟨hx.2.1,q.2⟩⟩
      simp only [insideLabel, h1]

theorem LabelsTend.order (h : LabelsTend l f b) (hb : Distinct b) :
    Tendsto (fun x => orderOf (f x)) l (𝓝 (orderOf b)) := by
  refine tendsto_pi_nhds.2 fun n => tendsto_nhds_of_eventually_eq ?_
  obtain ⟨i,k⟩ : ∃ i k, (i,k) = n.unpair := ⟨_,_,rfl⟩
  suffices H : ∀ i k, ∀ᶠ x in l, (match f x i, f x k with
      | .inr a, .inr b => (.inr (if a ≤ b then 0 else 1) : Unit ⊕ ℕ)
      | _, _ => .inl ()) = match b i, b k with
      | .inr a, .inr b => .inr (if a ≤ b then 0 else 1)
      | _, _ => .inl () from H _ _
  intro i k
  cases hi : b i with
  | inl u =>
    filter_upwards [h i 1 one_pos] with x hx
    rw [hi] at hx
    cases hf : f x i with
    | inl v => rfl
    | inr v => rw [hf] at hx; exact hx.elim
  | inr r => cases hk : b k with
    | inl u =>
      filter_upwards [h k 1 one_pos] with x hx
      rw [hk] at hx
      cases hf : f x k with
      | inl v => cases f x i <;> rfl
      | inr v => rw [hf] at hx; exact hx.elim
    | inr s =>
      by_cases hrs : r = s
      · subst hrs
        by_cases hr : r = 1
        · filter_upwards [h i 1 one_pos, h k 1 one_pos] with x h1 h2
          rw [hi] at h1
          rw [hk] at h2
          cases hf : f x i with
          | inl v => rw [hf] at h1; exact h1.elim
          | inr v => cases hg : f x k with
            | inl w => rw [hg] at h2; exact h2.elim
            | inr w =>
              rw [hf] at h1
              rw [hg] at h2
              simp [h1.2.2.2 hr, h2.2.2.2 hr]
        · obtain rfl := hb i k r hi hk hr
          filter_upwards [h i 1 one_pos] with x h1
          rw [hi] at h1
          cases hf : f x i with
          | inl v => rw [hf] at h1; exact h1.elim
          | inr v => simp
      · have hd : 0 < |r - s| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hrs))
        filter_upwards [h i _ hd, h k _ hd] with x h1 h2
        rw [hi] at h1
        rw [hk] at h2
        cases hf : f x i with
        | inl v => rw [hf] at h1; exact h1.elim
        | inr v => cases hg : f x k with
          | inl w => rw [hg] at h2; exact h2.elim
          | inr w =>
            rw [hf] at h1
            rw [hg] at h2
            have e1 := abs_lt.1 h1.1
            have e2 := abs_lt.1 h2.1
            have h3 : v ≤ w ↔ r ≤ s := by
              rcases lt_or_gt_of_ne hrs with q | q
              · rw [abs_of_neg (sub_neg.2 q)] at e1 e2
                exact iff_of_true (by linarith) q.le
              · rw [abs_of_pos (sub_pos.2 q)] at e1 e2
                exact iff_of_false (by linarith) (by linarith)
            simp only [h3]

theorem tendsto_size {f : X → Unit ⊕ ℝ} {b : Unit ⊕ ℝ}
    (h : ∀ ε > 0, ∀ᶠ x in l, SizeNear ε (f x) b) : Tendsto f l (𝓝 b) := by
  cases b with
  | inl u =>
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [h 1 one_pos] with x hx
    cases hf : f x with
    | inl v => rfl
    | inr v => rw [hf] at hx; exact hx.elim
  | inr r =>
    refine tendsto_inr fun ε hε => ?_
    filter_upwards [h ε hε] with x hx
    cases hf : f x with
    | inl v => rw [hf] at hx; exact hx.elim
    | inr v => rw [hf] at hx; exact ⟨v,rfl,hx⟩

theorem tendsto_real {f : X → ℝ} {b : ℝ} (h : ∀ ε > 0, ∀ᶠ x in l, |f x - b| < ε) :
    Tendsto f l (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  simpa only [Real.dist_eq] using h

end

/-! ### The limit entry as a function of the labels -/

/-- The labels of the pool of g avoid the ends of its arc and are different. -/
def Avoids (g : EntryFrame) (w : World) : Prop :=
  g.present = true → g.fresh = false →
    (∀ k, w.1 g.pool k ≠ g.lo ∧ w.1 g.pool k ≠ g.hi) ∧ Function.Injective (w.1 g.pool)

theorem place_lt {g : EntryFrame} (hg : g.Arc) {u : ℝ} (h : g.lo < u ∧ u < g.hi) :
    g.place u < 1 := by
  obtain ⟨-,-,-,-,h1,h2⟩ := hg
  rw [EntryFrame.place, ite_eq_left h]
  have := mul_lt_mul_of_pos_left (sub_lt_sub_right h.2 g.lo) h1
  unfold EntryFrame.stop at h2
  linarith

theorem place_le {g : EntryFrame} (hg : g.Arc) (u : ℝ) : g.place u ≤ 1 := by
  by_cases h : g.lo < u ∧ u < g.hi
  · exact (place_lt hg h).le
  · rw [EntryFrame.place, ite_eq_right h]

theorem place_eq_one {g : EntryFrame} (hg : g.Arc) (u : ℝ) :
    g.place u = 1 ↔ ¬ (g.lo < u ∧ u < g.hi) := by
  by_cases h : g.lo < u ∧ u < g.hi
  · exact iff_of_false (place_lt hg h).ne (not_not.2 h)
  · rw [EntryFrame.place, ite_eq_right h]; exact iff_of_true rfl h

/-- Near a point which is no end of the arc the places are close, with their flags. -/
theorem place_near {g : EntryFrame} (hg : g.Arc) {u : ℝ} (h1 : u ≠ g.lo) (h2 : u ≠ g.hi)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 u, LabelNear ε (.inr (g.place v)) (.inr (g.place u)) := by
  have hs : ∀ᶠ v in 𝓝 u, (g.lo < v ∧ v < g.hi ↔ g.lo < u ∧ u < g.hi) := by
    have a : ∀ᶠ v in 𝓝 u, (g.lo < v ↔ g.lo < u) := by
      rcases lt_or_gt_of_ne h1 with q | q
      · filter_upwards [gt_mem_nhds q] with v hv
        exact iff_of_false (not_lt.2 (le_of_lt hv)) (not_lt.2 q.le)
      · filter_upwards [lt_mem_nhds q] with v hv
        exact iff_of_true hv q
    have b : ∀ᶠ v in 𝓝 u, (v < g.hi ↔ u < g.hi) := by
      rcases lt_or_gt_of_ne h2 with q | q
      · filter_upwards [gt_mem_nhds q] with v hv
        exact iff_of_true hv q
      · filter_upwards [lt_mem_nhds q] with v hv
        exact iff_of_false (not_lt.2 (le_of_lt hv)) (not_lt.2 q.le)
    filter_upwards [a, b] with v ha hb
    rw [ha, hb]
  have hc : ∀ᶠ v in 𝓝 u, |g.slope * (v - u)| < ε := by
    have : Continuous fun v => |g.slope * (v - u)| := by fun_prop
    exact this.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hs, hc] with v hv hd
  refine ⟨?_,place_le hg v,by rw [place_eq_one hg, place_eq_one hg, hv]⟩
  by_cases h : g.lo < u ∧ u < g.hi
  · rw [EntryFrame.place, EntryFrame.place, ite_eq_left h, ite_eq_left (hv.2 h)]
    convert hd using 2
    ring
  · rw [EntryFrame.place, EntryFrame.place, ite_eq_right h, ite_eq_right (mt hv.1 h), sub_self, abs_zero]
    exact hε

theorem labels_le {g : EntryFrame} (hg : g.present = true → g.fresh = false → g.Arc) (w : World)
    (k : ℕ) (r : ℝ) (h : g.labels w k = .inr r) : r ≤ 1 := by
  unfold EntryFrame.labels at h
  split_ifs at h with q
  rw [← Sum.inr.inj h]
  exact place_le (hg q.1 q.2) _

theorem labels_distinct {g : EntryFrame} (hg : g.present = true → g.fresh = false → g.Arc)
    {w : World} (hw : Avoids g w) : Distinct (g.labels w) := by
  intro k n r h1 h2 hr
  unfold EntryFrame.labels at h1 h2
  split_ifs at h1 h2 with q
  have e1 := Sum.inr.inj h1
  have e2 := Sum.inr.inj h2
  have hA := hg q.1 q.2
  have i1 := not_not.1 (mt (place_eq_one hA _).2 (e1 ▸ hr))
  have i2 := not_not.1 (mt (place_eq_one hA _).2 (e2 ▸ hr))
  rw [EntryFrame.place, ite_eq_left i1] at e1
  rw [EntryFrame.place, ite_eq_left i2] at e2
  refine (hw q.1 q.2).2 ?_
  have h3 : g.slope * (w.1 g.pool k - g.lo) = g.slope * (w.1 g.pool n - g.lo) := by linarith
  have := mul_left_cancel₀ hA.2.2.2.2.1.ne' h3
  linarith

section
variable {X : Type*} {l : Filter X} {W : X → World} {w : World} {g : EntryFrame}

theorem labels_tend (hg : g.present = true → g.fresh = false → g.Arc) (hw : Avoids g w)
    (h : Tendsto W l (𝓝 w)) : LabelsTend l (fun x => g.labels (W x)) (g.labels w) := by
  intro k ε hε
  by_cases q : g.present = true ∧ g.fresh = false
  · have h1 : Tendsto (fun x => (W x).1 g.pool k) l (𝓝 (w.1 g.pool k)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto w).comp h) g.pool) k
    have h2 := (hw q.1 q.2).1 k
    simpa only [EntryFrame.labels, q, and_self, ite_true] using
      h1.eventually (place_near (hg q.1 q.2) h2.1 h2.2 hε)
  · simp only [EntryFrame.labels, q, ite_false]
    exact .of_forall fun _ => trivial

/-- Data which are close to the mode of g converge to it. -/
theorem mode_tendsto {R : X → EntryMode} (hg : g.present = true → g.fresh = false → g.Arc)
    (hw : Avoids g w) (hW : Tendsto W l (𝓝 w))
    (h1 : ∀ᶠ x in l, (R x).1 = (g.mode (W x)).1 ∧ (R x).2.1 = (g.mode (W x)).2.1)
    (h2 : LabelsTend l (fun x => (R x).2.2.1) (g.labels w))
    (h3 : ∀ x, (R x).2.2.2 = orderOf (R x).2.2.1) : Tendsto R l (𝓝 (g.mode w)) := by
  have hb : ∀ᶠ x in l, (W x).2 g.coin = w.2 g.coin :=
    ((tendsto_pi_nhds.1 ((continuous_snd.tendsto w).comp hW) g.coin).eventually
      (mem_nhds_discrete.2 rfl)).mono fun _ hx => Eq.symm hx
  have hl : (g.mode w).2.2.1 = g.labels w := by
    unfold EntryFrame.mode EntryFrame.labels
    split_ifs with a b b
    · rfl
    · rfl
    · exact absurd b.1 a
    · rfl
  have ho : (g.mode w).2.2.2 = orderOf (g.labels w) := by
    unfold EntryFrame.mode EntryFrame.labels
    split_ifs with a b b
    · rfl
    · rfl
    · exact absurd b.1 a
    · rfl
  have e1 : Tendsto (fun x => (R x).1) l (𝓝 (g.mode w).1) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [h1] with x hx
    rw [hx.1]
    unfold EntryFrame.mode
    split_ifs <;> rfl
  have e2 : Tendsto (fun x => (R x).2.1) l (𝓝 (g.mode w).2.1) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [h1, hb] with x hx hy
    rw [hx.2]
    unfold EntryFrame.mode
    split_ifs
    · simp only [EntryFrame.signs, hy]
    · rfl
  have e3 : Tendsto (fun x => (R x).2.2.1) l (𝓝 (g.mode w).2.2.1) := by
    rw [hl]; exact tendsto_pi_nhds.2 fun k => h2.label k
  have e4 : Tendsto (fun x => (R x).2.2.2) l (𝓝 (g.mode w).2.2.2) := by
    rw [ho]; simp only [h3]; exact h2.order (labels_distinct hg hw)
  exact e1.prodMk_nhds (e2.prodMk_nhds (e3.prodMk_nhds e4))

end

#print axioms mode_tendsto
end CriticalFK.P1192
