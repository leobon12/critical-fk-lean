import CriticalFK.P2124Slack
import CriticalFK.P1880Fan

/-! P2124: places of the labels on the two sides at the start of a route: they converge to `hgt`, and the labels which are present are
dense among the old slots. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2124
open S03 S08 S48 I01 P656 P799 P1153 P1291 P1879
open P1691 (exists_side Goes Here)
open P1880 (lb)

/-! ### Places on a side -/

/-- Number of the slot of the side s which has the place b on the boundary; `a` = length of the left side. -/
def ord (a b : ℝ) : F14.Side → ℝ
  | .left => a - b
  | .right => b - a - 2

section
variable {k : ℕ} {x : FiniteSample k} {d : FanCaller (ST1.representative x.1.1)} {t : ℕ}

structure Spots (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (t : ℕ) (a : ℕ) : Prop where
  nodup : d.disk.boundary.Nodup
  first : (P661.callerSides x d 0).left = a
  size : d.disk.filling.1 = a + (P661.callerSides x d 0).right + 2
  length : d.disk.boundary.length = a + (P661.callerSides x d 0).right + 2
  target : t ∈ d.disk.boundary ∧ d.disk.boundary.idxOf t = a + 1
  left : ∀ m u, ((P872.start x d).frame.sideList .left)[m]? = some u ↔ m < a ∧ u ∈ d.disk.boundary ∧ d.disk.boundary.idxOf u = a - m
  right : ∀ m u, ((P872.start x d).frame.sideList .right)[m]? = some u ↔ u ∈ d.disk.boundary ∧ d.disk.boundary.idxOf u = a + 2 + m

theorem spots (hc : CallerValid d) (ht : d.target x = some t) (h0 : d.sourceIndex = 0) : ∃ a, Spots x d t a := by
  set z := P872.start x d with hz
  have hb : frameRim z.frame = d.disk.boundary := by rw [start_rim hc ht, h0, List.rotate_zero]
  have hn := boundary_nodup d.disk hc.1
  have e0 : P661.callerSides x d 0 = z.frame.lengths := by rw [sides_zero]; simp [callerSplit, ht, P872.start, hz]
  have hl : d.disk.boundary.length = z.frame.left.length + z.frame.right.length + 2 := by rw [← hb, frameRim_length]; rfl
  have hget : ∀ {i u : ℕ}, d.disk.boundary[i]? = some u ↔ u ∈ d.disk.boundary ∧ d.disk.boundary.idxOf u = i := fun {i u} => by
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
      exact ⟨List.mem_of_getElem? h, by rw [← h2]; exact hn.idxOf_getElem _ h1⟩
    · rintro ⟨h1, rfl⟩; exact List.getElem?_idxOf h1
  have htt : z.frame.target = t := start_target_frame hc ht
  refine ⟨z.frame.left.length, hn, by rw [e0]; rfl, ?_, ?_, ?_, fun m u => ?_, fun m u => ?_⟩
  · rw [← boundary_length, hl, e0]; rfl
  · rw [hl, e0]; rfl
  · have := frameRim_target z.frame
    rw [hb, htt] at this
    exact hget.1 this
  · constructor
    · intro h
      have h1 := (List.getElem?_eq_some_iff.1 h).1
      have h2 := P1232.rim_left z.frame h
      rw [hb] at h2
      exact ⟨h1, hget.1 h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : z.frame.left[m]? = some z.frame.left[m] := List.getElem?_eq_getElem h1
      have h4 := P1232.rim_left z.frame h3
      rw [hb, hget.2 h2] at h4
      change z.frame.left[m]? = some u
      rw [h3]; exact h4.symm
  · constructor
    · intro h
      have h2 := P1232.rim_right z.frame h
      rw [hb] at h2
      exact hget.1 h2
    · intro h2
      have h1 : m < z.frame.right.length := by
        have := List.idxOf_lt_length_iff.2 h2.1
        omega
      have h3 : z.frame.right[m]? = some z.frame.right[m] := List.getElem?_eq_getElem h1
      have h4 := P1232.rim_right z.frame h3
      rw [hb, hget.2 h2] at h4
      change z.frame.right[m]? = some u
      rw [h3]; exact h4.symm

/-- The number of a slot on its side. -/
theorem Spots.num {a : ℕ} (S : Spots x d t a) {s : F14.Side} {m u : ℕ} (h : ((P872.start x d).frame.sideList s)[m]? = some u) :
    (m : ℝ) = ord a (d.disk.boundary.idxOf u) s := by
  cases s with
  | left =>
    obtain ⟨h1, -, h2⟩ := (S.left m u).1 h
    simp only [ord]; rw [h2, Nat.cast_sub h1.le]; ring
  | right =>
    obtain ⟨-, h2⟩ := (S.right m u).1 h
    simp only [ord]; rw [h2]; push_cast; ring

/-- A slot with a positive number is on the side. -/
theorem Spots.find {a : ℕ} (S : Spots x d t a) {s : F14.Side} {u : ℕ} (hu : u ∈ d.disk.boundary) (h0 : 0 < d.disk.boundary.idxOf u)
    (h : 0 ≤ ord a (d.disk.boundary.idxOf u) s) : ∃ m : ℕ, ((P872.start x d).frame.sideList s)[m]? = some u := by
  cases s with
  | left =>
    simp only [ord] at h
    have h : d.disk.boundary.idxOf u ≤ a := by exact_mod_cast sub_nonneg.1 h
    exact ⟨a - d.disk.boundary.idxOf u, (S.left _ u).2 ⟨by omega, hu, by omega⟩⟩
  | right =>
    simp only [ord] at h
    have h : a + 2 ≤ d.disk.boundary.idxOf u := by
      have : (a : ℝ) + 2 ≤ d.disk.boundary.idxOf u := by linarith
      exact_mod_cast this
    exact ⟨d.disk.boundary.idxOf u - (a + 2), (S.right _ u).2 ⟨hu, by omega⟩⟩
end

/-! ### Limits -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem start_near (H : Calm p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d → ∀ s : F14.Side,
      |((P661.callerSides (p.finite j ω).2.1 d 0).get s : ℝ) / p.scale j - sideV (path v) s 0| ≤ ε := by
  obtain ⟨-, -, h3⟩ := node_parts H.good.scale hv (H.good.node A) (H.good.life A v hv)
  filter_upwards [h3 ε hε 0, H.good.scale.eventually_gt_atTop 1] with j k3 hj d hd s
  obtain ⟨l, -, l2⟩ := k3 d hd
  have h := l2 0 le_rfl
  have h1 := caller_side (x := (p.finite j ω).2.1) d hj s (l 0)
  rw [show l 0 = 0 from l.map_bot] at h h1
  rw [NNReal.coe_zero, zero_mul, Nat.floor_zero] at h1
  rw [← h1]; exact (sideV_dist _ _ _ _ _).trans h

/-- **The number of a label converges to its height.** -/
theorem label_height (H : Calm p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) (s : F14.Side) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d → ∀ t a, Spots (p.finite j ω).2.1 d t a → ∀ u,
      d.targetAt (p.finite j ω).2.1 k = some u → |ord a (d.disk.boundary.idxOf u) s / p.scale j - hgt v s k| ≤ ε := by
  have hlim := P1697.label_lim' H.typ A k
  have e1 : P560.labelAt (p.limit ω).tree A k = lb v k := by unfold P560.labelAt; rw [hv]; rfl
  rw [e1] at hlim
  let f : ℝ × ℝ × ℝ × ℝ → ℝ := fun q => match s with
    | .left => q.2.1 - (q.2.1 + q.2.2.1 + q.2.2.2) * q.1
    | .right => (q.2.1 + q.2.2.1 + q.2.2.2) * q.1 - q.2.1 - q.2.2.2
  have hf : Continuous f := by cases s <;> · simp only [f]; fun_prop
  have hf0 : f (lb v k, path v 0 0, path v 0 1, 0) = hgt v s k := by cases s <;> simp only [f, hgt] <;> ring
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := (lb v k, path v 0 0, path v 0 1, 0))) ε hε
  filter_upwards [Metric.tendsto_nhds.1 hlim δ hδ, start_near H hv (half_pos hδ), H.good.scale.eventually_gt_atTop (max 1 (2 / δ))]
    with j h1 h2 h3 d hd t a S u hu
  have hP1 : 1 < p.scale j := (le_max_left _ _).trans_lt h3
  have hP0 : 0 < p.scale j := by linarith
  have hP2 : 2 / p.scale j < δ := by
    rw [div_lt_iff₀ hP0]
    have := (le_max_right 1 (2 / δ)).trans_lt h3
    rw [div_lt_iff₀ hδ] at this; linarith
  have h4 := P1697.label_fin (P := p.scale j) (U := pairAreaUnit (p.scale j)) hd hu
  have h1 : dist (P560.labelAt (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j))) A k) (lb v k) < δ := h1
  rw [h4] at h1
  have k1 := h2 d hd .left
  have k2 := h2 d hd .right
  rw [← hf0]
  have hD : (0 : ℝ) < d.disk.filling.1 := by rw [S.size]; positivity
  have key : ord a (d.disk.boundary.idxOf u) s / p.scale j = f ((d.disk.boundary.idxOf u : ℝ) / d.disk.filling.1, (a : ℝ) / p.scale j,
      ((P661.callerSides (p.finite j ω).2.1 d 0).right : ℝ) / p.scale j, 2 / p.scale j) := by
    have e : (a : ℝ) / p.scale j + ((P661.callerSides (p.finite j ω).2.1 d 0).right : ℝ) / p.scale j + 2 / p.scale j = d.disk.filling.1 / p.scale j := by
      rw [S.size]; push_cast; ring
    cases s <;> simp only [f, ord, e] <;> field_simp
  rw [key]
  have := h (x := ((d.disk.boundary.idxOf u : ℝ) / d.disk.filling.1, (a : ℝ) / p.scale j,
      ((P661.callerSides (p.finite j ω).2.1 d 0).right : ℝ) / p.scale j, 2 / p.scale j)) (by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    refine max_lt h1 (max_lt ?_ (max_lt ?_ ?_))
    · change dist ((a : ℝ) / p.scale j) (path v 0 0) < δ
      rw [Real.dist_eq, ← S.first]; exact lt_of_le_of_lt k1 (half_lt_self hδ)
    · rw [Real.dist_eq]; exact lt_of_le_of_lt k2 (half_lt_self hδ)
    · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; exact hP2)
  rw [Real.dist_eq] at this
  exact this.le

end CriticalFK.P2124
