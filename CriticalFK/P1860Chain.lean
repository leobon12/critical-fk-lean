import CriticalFK.P1860Rank

/-! P1860, part 6: the visits of a tour. Going down at the pieces which go on with the list, from the blue root to the piece whose first label is n:
the route of the last one runs to the target number n of the blue root. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1860
open K13 I01 P1153
open P560 (LabelFine labelAt Present Inherits sourceOf)
open P1823 (IsRest)

/-- What is used of one realized tour. `t` is the tree of the input. -/
structure Tour (D : Data) (V : S12.Address → Visit) (t : S12.PrimaryInput) : Prop where
  tour : IsTour D V
  fan : ∀ n, Met D.1 n → NiceFan D.1 n
  node : ∀ a, ∃ p, t a = .inr p ∧ (V a).Shows D.1 a p

theorem component_spec {b : S07.CriticalBranch} {t : ℝ≥0} {s : S07.Side} {x : S05.PinchDisk S05.D} (h : S07.jumpComponent b t s = some x) :
    ∃ n, b.exploration.offspring n = some x ∧ x.time = t := by
  unfold S07.jumpComponent at h
  split_ifs at h with h1
  obtain ⟨y, h2, h3⟩ := Nat.find_spec h1
  rw [h] at h2
  exact ⟨_, h, (Option.some.inj h2) ▸ h3.1⟩

theorem kid_child (a : S12.Address) (k : ℕ) : kid a k = P873.child a k := by
  unfold kid below' P873.child
  split_ifs <;> rfl

theorem aim_eq (σ : Slice) (n j : ℕ) : (branchOf σ n j).parent.chart (branchOf σ n j).parent.target = target σ n j := rfl

variable {D : Data} {V : S12.Address → Visit} {t : S12.PrimaryInput}

theorem child_met {σ : Slice} {W W' : Visit} {j : ℝ≥0 × S07.Side} (h : Child σ W j W') (hm : Met σ W.caller) :
    Met σ W'.caller ∧ (W'.fresh = false → W'.caller = W.caller) ∧ (W'.fresh = true → W'.start = 0 ∧ W'.touch ∈ S04.boundaryCircle) := by
  obtain ⟨c, -, h⟩ := h
  dsimp only at h
  split_ifs at h with h1 h2
  · obtain ⟨n, hn, he⟩ := h
    rw [he.caller]
    exact ⟨hn.1.1, fun h => (by rw [he.fresh] at h; cases h), fun _ => ⟨he.start, he.circle⟩⟩
  · subst h
    exact ⟨hm, fun _ => rfl, fun h => (by cases h)⟩
  · obtain ⟨n, hn, he⟩ := h
    rw [he.caller]
    exact ⟨hn.1.1, fun h => (by rw [he.fresh] at h; cases h), fun _ => ⟨he.start, he.circle⟩⟩

theorem Tour.cut (T : Tour D V t) (a : S12.Address) (k : ℕ) : ∃ j, (V a).Cut D.1 k j ∧ Child D.1 (V a) j (V (P873.child a k)) := by
  rw [← kid_child]; exact T.tour.children a k

theorem Tour.met (T : Tour D V t) (a : S12.Address) : Met D.1 (V a).caller := by
  induction h : a.length using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    rcases P1311.address_cases a with rfl | rfl | ⟨l, s, rfl⟩
    · rw [T.tour.blue.caller]; exact (T.tour.roots true).1
    · rw [T.tour.red.caller]; exact (T.tour.roots false).1
    · obtain ⟨j, -, h1⟩ := T.cut l s
      refine (child_met h1 (ih l.length ?_ l rfl)).1
      rw [← h]; unfold P873.child
      split_ifs with h0
      · simp [h0]
      · simp

theorem Tour.nice (T : Tour D V t) (a : S12.Address) : NiceFan D.1 (V a).caller := T.fan _ (T.met a)

theorem Tour.label (T : Tour D V t) (a : S12.Address) (i : ℕ) : labelAt t a i = (V a).label D.1 i := by
  obtain ⟨p, h1, h2⟩ := T.node a
  unfold labelAt
  rw [h1, Sum.elim_inr, h2.labels]; rfl

theorem Tour.source (T : Tour D V t) (a : S12.Address) : sourceOf (t a) = (V a).sourceNumber D.1 := by
  obtain ⟨p, h1, h2⟩ := T.node a
  rw [h1]; exact h2.source

theorem Tour.left (T : Tour D V t) (a : S12.Address) : P560.leftOf (t a) = (V a).len D.1 .left (V a).start := by
  obtain ⟨p, h1, h2⟩ := T.node a
  rw [h1]; exact (h2.sides 0).1.trans (by rw [add_zero])

theorem Tour.perim (T : Tour D V t) (a : S12.Address) :
    P594.perimOf (t a) = (V a).len D.1 .left (V a).start + (V a).len D.1 .right (V a).start := by
  obtain ⟨p, h1, h2⟩ := T.node a
  rw [h1]; exact congrArg₂ (· + ·) ((h2.sides 0).1.trans (by rw [add_zero])) ((h2.sides 0).2.trans (by rw [add_zero]))

/-- A child which inherits is a visit of the same caller. -/
theorem Tour.inherits (T : Tour D V t) (hL : LabelFine t) {a : S12.Address} {k : ℕ} (h : Inherits t (P873.child a k)) :
    (V (P873.child a k)).fresh = false ∧ (V (P873.child a k)).caller = (V a).caller := by
  obtain ⟨j, -, h1⟩ := T.cut a k
  obtain ⟨-, h2, h3⟩ := child_met h1 (T.met a)
  have hf : (V (P873.child a k)).fresh = false := by
    by_contra hf
    have hf : (V (P873.child a k)).fresh = true := by simpa using hf
    obtain ⟨i, -, -, h4, -⟩ := hL.target a
    refine h4 k h ?_
    change labelAt t (P873.child a k) i < 1
    rw [T.label]
    exact fresh_present (T.nice _) hf (h3 hf).1 (h3 hf).2 i
  exact ⟨hf, h2 hf⟩

theorem Tour.chain (T : Tour D V t) (hL : LabelFine t) (h0 : ¬ Inherits t [0]) (d : S12.Address)
    (h : ∀ d', d' <+: d → d' ≠ [] → Inherits t d') : (V d).caller = rootCaller D.1 true ∧ (d ≠ [] → (V d).fresh = false) := by
  induction d using List.reverseRecOn with
  | nil => exact ⟨T.tour.blue.caller, fun h => absurd rfl h⟩
  | append_singleton l k ih =>
    have h1 := ih fun d' q1 q2 => h d' (q1.trans (List.prefix_append _ _)) q2
    have h2 := h (l ++ [k]) List.prefix_rfl (by simp)
    obtain ⟨i, e⟩ : ∃ i, l ++ [k] = P873.child l i := by
      by_cases hl : l = []
      · subst hl
        cases k with
        | zero => exact absurd h2 h0
        | succ k => exact ⟨k, rfl⟩
      · exact ⟨k, by unfold P873.child; rw [ite_eq_right hl]⟩
    rw [e] at h2 ⊢
    obtain ⟨h3, h4⟩ := T.inherits hL h2
    exact ⟨h4.trans h1.1, fun _ => h3⟩

/-- **The route of the last piece runs to the target n.** -/
theorem Tour.rest_goal (T : Tour D V t) (hL : LabelFine t) (h0 : ¬ Inherits t [0]) {n : ℕ} {d : S12.Address} (hd : IsRest t [] n d)
    (hp : 0 < P594.perimOf (t d))
    (h1 : ∃ z : ℤ, labelAt t d n * P594.perimOf (t d) - (sourceOf (t d) * P594.perimOf (t d) + P560.leftOf (t d)) = z * P594.perimOf (t d)) :
    (V d).caller = rootCaller D.1 true ∧ (V d).goal = n := by
  obtain ⟨-, h2, h3, h4⟩ := hd
  obtain ⟨h5, h6⟩ := T.chain hL h0 d fun d' q1 q2 => h2 d' List.nil_prefix q1 q2
  refine ⟨h5, ?_⟩
  rcases eq_or_ne d [] with rfl | hne
  · rw [T.tour.blue.goal]
    by_contra hn
    refine h4 0 (Nat.pos_of_ne_zero (Ne.symm hn)) ?_
    unfold Present
    rw [T.label]
    exact fresh_present (T.nice _) T.tour.blue.fresh T.tour.blue.start T.tour.blue.circle 0
  · have hs : (V d).sourceNumber D.1 = 0 := by
      unfold Visit.sourceNumber; rw [h6 hne]; rfl
    unfold Present at h3
    rw [T.label] at h3 h1
    rw [T.source, T.left, T.perim, hs, zero_mul, zero_add] at h1
    rw [T.perim] at hp
    exact goal_eq (T.nice d) hs hp h3 h1

/-- **A piece which is cut off is near the trunk** at the time of the cut. -/
theorem Tour.touches (T : Tour D V t) {a : S12.Address} {k : ℕ} {j : ℝ≥0 × S07.Side} (h : Child D.1 (V a) j (V (P873.child a k))) :
    (quantum D.1 (V a).caller).embed (((V a).branch D.1).exploration.geometry.trunk j.1) ∈
      closure ((quantum D.1 (V (P873.child a k)).caller).embed '' (V (P873.child a k)).part) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨i, h1, h2⟩ := component_spec hc
  have h3 := ((T.nice a).run (V a).goal).root i c h1
  rw [h2] at h3
  have h4 := image_closure_subset_closure_image (quantum D.1 (V a).caller).continuous_embed (mem_image_of_mem _ h3)
  have fresh : ∀ {pos : Bool} {n : ℕ} {u : Bool} {z : _}, Names D.1 ((quantum D.1 (V a).caller).embed '' (c.chart '' Metric.ball 0 1)) pos n →
      (V (P873.child a k)).Enters D.1 n pos u z → (quantum D.1 (V (P873.child a k)).caller).embed '' (V (P873.child a k)).part =
        (quantum D.1 (V a).caller).embed '' (c.chart '' Metric.ball 0 1) := fun hn he => by
    rw [he.caller, he.part]; exact hn.1.2.2
  dsimp only at h
  split_ifs at h with h5 h6
  · obtain ⟨n, hn, he⟩ := h
    rw [fresh hn he]; exact h4
  · rw [h]; exact h4
  · obtain ⟨n, hn, he⟩ := h
    rw [fresh hn he]; exact h4

/-- **The trunk ends at the target of the route.** -/
theorem trunk_end {σ : Slice} {n g : ℕ} (F : NiceFan σ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ≥0, (u : ℝ≥0∞) < (branchOf σ n g).exploration.lifetime ∧ ∀ s : ℝ≥0, u < s → (s : ℝ≥0∞) < (branchOf σ n g).exploration.lifetime →
      dist ((quantum σ n).embed ((branchOf σ n g).exploration.geometry.trunk s)) ((quantum σ n).embed (target σ n g)) < ε := by
  set B := branchOf σ n g with hB
  have N := F.run g
  have hl : (B.exploration.lifetime.toNNReal : ℝ≥0∞) = B.exploration.lifetime := ENNReal.coe_toNNReal N.dies.ne
  have h0 : 0 < B.exploration.lifetime.toNNReal := ENNReal.toNNReal_pos N.born.ne' N.dies.ne
  have h1 := (N.trunk.1 _ (right_mem_Icc.2 zero_le))
  have h2 : S07.completedTrunk B B.exploration.lifetime.toNNReal = target σ n g := by
    rw [S07.completedTrunk_after _ _ hl.ge]; exact aim_eq σ n g
  have h3 := (quantum σ n).continuous_embed.continuousAt.comp_continuousWithinAt h1
  obtain ⟨δ, hδ, h4⟩ := Metric.continuousWithinAt_iff.1 h3 ε hε
  set L := B.exploration.lifetime.toNNReal
  set u : ℝ≥0 := L - ⟨min δ L / 2, by positivity⟩ with hu
  have hm : 0 < min δ (L : ℝ) := lt_min hδ h0
  have hmle : (⟨min δ L / 2, by positivity⟩ : ℝ≥0) ≤ L := by
    refine NNReal.coe_le_coe.1 (show min δ (L : ℝ) / 2 ≤ L from ?_); linarith [min_le_right δ (L : ℝ)]
  have huc : (u : ℝ) = L - min δ L / 2 := by rw [hu, NNReal.coe_sub hmle]; rfl
  refine ⟨u, ?_, fun s h5 h6 => ?_⟩
  · rw [← hl, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, huc]; linarith
  · have h7 : s < L := by rw [← ENNReal.coe_lt_coe, hl]; exact h6
    have h8 := h4 (x := s) ⟨zero_le, h7.le⟩ (by
      have h9 := NNReal.coe_lt_coe.2 h5
      have h10 := NNReal.coe_lt_coe.2 h7
      rw [NNReal.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left δ (L : ℝ)])
    simp only [Function.comp_apply] at h8
    rwa [h2, S07.completedTrunk_before _ _ h6] at h8

end CriticalFK.P1860
