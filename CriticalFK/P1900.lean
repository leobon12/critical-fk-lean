import CriticalFK.P1900Side
import CriticalFK.P1889Read
import CriticalFK.P1862Plan

/-! P1900: **`P1862.Gap1`**, the false walls of the signed field of a typical exploration are the loops of its sphere, and callers of kind 0 are their
sides. The signed field is that of a painted sample (`P1889.exploration_walls`); the rest is deterministic (`facts`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1900
open S10 K13 P1832 P1862

variable {r : Tour}

section Walls
variable {w : WallSample} (hw : w.1 = r.2.1.1.1) (hP : P1827.Painted .marks r.1.2.1.1 w)

include hw hP

theorem valids : ∀ p, ValidSystem p (walls p r.2.1.1.1) := hw ▸ hP.good.nice.valid

theorem slot {n : ℕ} {W : S10.Wall} (h1 : S11.comparisonWalls r.2.1.1.1 n = some W) (h2 : WallParity false W) :
    walls false r.2.1.1.1 (n / 2) = some W ∧ n % 2 = 1 := P223.comparison_parity (valids hw hP) h1 h2

theorem valid_wall {n : ℕ} {W : S10.Wall} (h1 : S11.comparisonWalls r.2.1.1.1 n = some W) (h2 : WallParity false W) : W.Valid :=
  ((valids hw hP false).1 W ⟨_, (slot hw hP h1 h2).1⟩).1

theorem one_wall {n m : ℕ} {W W' : S10.Wall} (h1 : S11.comparisonWalls r.2.1.1.1 n = some W) (h2 : WallParity false W)
    (g1 : S11.comparisonWalls r.2.1.1.1 m = some W') (g2 : WallParity false W') (h : W.loop.trace = W'.loop.trace) : n = m := by
  obtain ⟨a1, a2⟩ := slot hw hP h1 h2
  obtain ⟨b1, b2⟩ := slot hw hP g1 g2
  have := (valids hw hP false).2.1 _ _ W W' a1 b1
    (P192.simple_eq_of_trace (valid_wall hw hP h1 h2).1 (valid_wall hw hP g1 g2).1 h)
  omega

theorem apart_walls {n m : ℕ} {W W' : S10.Wall} (h1 : S11.comparisonWalls r.2.1.1.1 n = some W) (h2 : WallParity false W)
    (g1 : S11.comparisonWalls r.2.1.1.1 m = some W') (g2 : WallParity false W') (h : n ≠ m) : Disjoint W.loop.trace W'.loop.trace :=
  (valids hw hP false).2.2.2 W W' ⟨_, (slot hw hP h1 h2).1⟩ ⟨_, (slot hw hP g1 g2).1⟩
    fun e => h (one_wall hw hP h1 h2 g1 g2 (congrArg ST3.Loop.trace e))

omit hw in
theorem enum : Enumerates w.2 (loops r.1) := by
  have h := hP.good.enum
  rw [← hP.loops] at h
  exact h

theorem wall_loop {n : ℕ} {W : S10.Wall} (h1 : S11.comparisonWalls r.2.1.1.1 n = some W) (h2 : WallParity false W) :
    ∃ a, (loops r.1).multiplicity a ≠ 0 ∧ a.val.trace = W.loop.trace := by
  obtain ⟨V, ⟨k, hk⟩, e⟩ := hP.good.same.2 W (hw ▸ ⟨_, (slot hw hP h1 h2).1⟩)
  have hd : 0 < W.loop.diameter :=
    Metric.diam_pos (P209.simple_trace_nontrivial (valid_wall hw hP h1 h2).1) (P170.trace_isClosed _).isCompact.isBounded
  refine ⟨⟨W.loop, hd⟩, fun h0 => ?_, rfl⟩
  have h3 := enum hP ⟨W.loop, hd⟩
  rw [h0, Nat.cast_zero, eq_comm, encard_eq_zero] at h3
  exact eq_empty_iff_forall_notMem.1 h3 k ⟨V, hk, e.1⟩

theorem loop_wall {a : ST3.NonconstantLoop} (ha : (loops r.1).multiplicity a ≠ 0) :
    ∃ n W, S11.comparisonWalls r.2.1.1.1 n = some W ∧ WallParity false W ∧ a.val.trace = W.loop.trace := by
  have hne : {n | ∃ W, w.2 n = some W ∧ W.loop = a.val}.Nonempty := by
    rw [← encard_ne_zero, ← enum hP a]
    exact_mod_cast ha
  obtain ⟨k, V, hk, hV⟩ := hne
  obtain ⟨W, hW, e⟩ := hP.good.same.1 V ⟨k, hk⟩
  rw [hw] at hW
  obtain ⟨m, hm⟩ := hW
  refine ⟨2 * m + 1, W, ?_, ((valids hw hP false).1 W ⟨m, hm⟩).2.1, by rw [← hV, e.1]⟩
  have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp only [S11.comparisonWalls, h1, ite_false, h2, hm]

end Walls

/-- The node of a caller of kind 0 is a side of the wall which its index selects. -/
theorem root_node {σ : Slice} {n : ℕ} (hk : (caller σ n).kind = 0) :
    (caller σ n).node.domain = sideWindow (selectedWall (S11.comparisonWalls σ.1.1) (S11.callerIndex n).1) (sideName (S11.callerIndex n).2.1) ∧
      (caller σ n).node.mean =
        (selectedWall (S11.comparisonWalls σ.1.1) (S11.callerIndex n).1).datum (sideName (S11.callerIndex n).2.1) / heightGap := by
  have hroot : (caller σ n).node = (caller σ n).root := by
    unfold S11.UnroutedCaller.node
    have : (caller σ n).address = [] := kind_zero hk
    rw [this]; rfl
  rw [hroot]
  exact ⟨rfl, rfl⟩

theorem datum_div (W : S10.Wall) (s : Side) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ W.datum s / heightGap = ((W.level + e : ℤ) : ℝ) := by
  have hg := P705.heightGap_pos.ne'
  cases s
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [div_eq_iff hg]; simp only [Wall.datum, sideHeight, integerHeight, Side.sign]; push_cast; ring
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [div_eq_iff hg]; simp only [Wall.datum, sideHeight, integerHeight, Side.sign]; push_cast; ring

/-- A caller with a chart whose window is a side of a wall is this side. -/
theorem region_side {n : ℕ} (hv : S11.ValidQuantumChart depth (alone r.2.1).1 0 n) {T A B : Set Sph} (h : P209.TwoSides T A B)
    (hD : points (caller r.2.1 n).node.domain = pt ⁻¹' A) : region r n = A := by
  obtain ⟨⟨R, hR, hu⟩, -, -⟩ := hv
  exact (P223.embed_image hu).trans (region_of_window h (hR.trans hD) hu)

theorem side_facts {w : WallSample} (hw : w.1 = r.2.1.1.1) (hP : P1827.Painted .marks r.1.2.1.1 w) (hr : Realizes r.1 r.2)
    {n : ℕ} (hn : Met r.2.1 n) (hk : (caller r.2.1 n).kind = 0) :
    ∃ W, S11.comparisonWalls r.2.1.1.1 (S11.callerIndex n).1 = some W ∧ WallParity false W ∧
      region r n = W.side (sideName (S11.callerIndex n).2.1) ∧
        ((S11.callerIndex n).1 = r.2.1.1.2.2.1 ∨ Disjoint (central r) (region r n)) := by
  obtain ⟨d1, d2⟩ := root_node hk
  obtain ⟨m, t, a, V, hC, e⟩ := P231.slot_at hn.1
  change caller r.2.1 n = S11.callerFrom depth r.2.1.1.1 r.2.1.1.2.2.1 m t a at e
  have ha : a = [] := by
    have h1 := congrArg S11.UnroutedCaller.address e
    exact h1.symm.trans (kind_zero hk)
  subst ha
  have hsel : selectedWall (S11.comparisonWalls r.2.1.1.1) m = V := by
    have := hC.wall
    change S11.comparisonWalls r.2.1.1.1 m = some V at this
    simp only [selectedWall, this, Option.getD_some]
  have hnode : (caller r.2.1 n).node.domain = sideWindow V t ∧ (caller r.2.1 n).node.mean = V.datum t / heightGap := by
    rw [e, ← hsel]; exact ⟨rfl, rfl⟩
  have hVv : V.Valid := valid_wall hw hP hC.wall hC.parity
  -- the index of n names a wall of the first kind too
  obtain ⟨W, h1, h2⟩ : ∃ W, S11.comparisonWalls r.2.1.1.1 (S11.callerIndex n).1 = some W ∧ WallParity false W := by
    have hodd : (selectedWall (S11.comparisonWalls r.2.1.1.1) (S11.callerIndex n).1).level % 2 = 1 := by
      obtain ⟨e1, he1, k1⟩ := datum_div (selectedWall (S11.comparisonWalls r.2.1.1.1) (S11.callerIndex n).1) (sideName (S11.callerIndex n).2.1)
      obtain ⟨e2, he2, k2⟩ := datum_div V t
      have h3 := k1.symm.trans (d2.symm.trans (hnode.2.trans k2))
      have h4 := Int.cast_injective h3
      have h5 : V.level % 2 = 1 := by simpa [WallParity] using hC.parity
      omega
    cases h : S11.comparisonWalls r.2.1.1.1 (S11.callerIndex n).1 with
    | none => rw [selectedWall, h] at hodd; simp [defaultWall] at hodd
    | some W => exact ⟨W, rfl, by rw [selectedWall, h] at hodd; simpa [WallParity] using hodd⟩
  have hWv : W.Valid := valid_wall hw hP h1 h2
  have hW : selectedWall (S11.comparisonWalls r.2.1.1.1) (S11.callerIndex n).1 = W := by simp only [selectedWall, h1, Option.getD_some]
  rw [hW] at d1
  have r1 : region r n = W.side (sideName (S11.callerIndex n).2.1) :=
    region_side (hr.charts n hn) (P209.sides hWv _) (by rw [d1, P209.points_sideWindow hWv])
  have r2 : region r n = V.side t :=
    region_side (hr.charts n hn) (P209.sides hVv _) (by rw [hnode.1, P209.points_sideWindow hVv])
  refine ⟨W, h1, h2, r1, ?_⟩
  have hi : (S11.callerIndex n).1 = m := one_wall hw hP h1 h2 hC.wall hC.parity (by
    rw [← (P209.sides hWv _).frontierA, ← r1, r2, (P209.sides hVv _).frontierA])
  refine hC.root.imp (fun h => hi.trans h) fun h => ?_
  obtain ⟨W₀, c1, -, c3⟩ := hr.central
  have h2 : S11.wallTrace (S11.comparisonWalls r.2.1.1.1) r.2.1.1.2.2.1 = W₀.loop.trace := by simp [S11.wallTrace, c1]
  rw [r2]
  change Disjoint (frame r.1.2.1.1.1 '' r.1.2.1.1.2.1.trace) _
  rw [← c3, ← h2]; exact h

/-- **A painted field with its realization shows the walls.** -/
theorem facts (h : P1889.GoodDraw r) : WallFacts r := by
  obtain ⟨-, hr, ⟨w, hw, hP⟩, hG⟩ := h
  have hside := fun n hn hk => side_facts hw hP hr (n := n) hn hk
  have hroots : ∀ b, IsRoot r.2.1 b (rootCaller r.2.1 b) := by
    obtain ⟨V, hV, -⟩ := hr.tour
    exact hV.roots
  obtain ⟨⟨-, hg⟩, ⟨i, hi⟩, hm⟩ := id hG
  have hsi : r.1.2.1.1.2.1.IsSimple := hi ▸ (hg i).1
  have hin : (OnePoint.infty : ST3.Sphere) ∉ r.1.2.1.1.2.1.trace := hi ▸ (hg i).2.1
  have hpos : ∀ b, 0 < (r.1.2.1.1.1.1.1.2 : Measure Sph) (S08.sideDomain r.1.2.1.1.2.1 b) := hi ▸ (hm i).2.1
  have hT := (domain_two hsi hin r.1.2.1.1.2.2).image (frame r.1.2.1.1.1)
  have hblue : region r (rootCaller r.2.1 true) = frame r.1.2.1.1.1 '' S08.sideDomain r.1.2.1.1.2.1 r.1.2.1.1.2.2 := by
    refine region_side (hr.charts _ (hroots true).1) hT ?_
    rw [P1889.root_window hw hP hG hr.central (hroots true)]
    exact (hT.openA.preimage OnePoint.continuous_coe).interior_eq
  have hred : region r (rootCaller r.2.1 false) = frame r.1.2.1.1.1 '' S08.sideDomain r.1.2.1.1.2.1 !r.1.2.1.1.2.2 := by
    obtain ⟨W, a1, a2, a3, -⟩ := hside _ (hroots true).1 (hroots true).2.1
    obtain ⟨W', b1, b2, b3, -⟩ := hside _ (hroots false).1 (hroots false).2.1
    obtain ⟨W₀, c1, -, c3⟩ := hr.central
    rw [(hroots true).2.2.1, c1] at a1
    rw [(hroots false).2.2.1, c1] at b1
    obtain rfl := Option.some.inj a1
    obtain rfl := Option.some.inj b1
    have ho := roots_opposite (hroots true) (hroots false)
    rw [side_eq, side_eq] at ho
    have hv := valid_wall hw hP c1 a2
    have h1 := P209.sides hv (sideName (S11.callerIndex (rootCaller r.2.1 true)).2.1)
    have h2 : (sideName (S11.callerIndex (rootCaller r.2.1 true)).2.1).opp = sideName (S11.callerIndex (rootCaller r.2.1 false)).2.1 := by
      rw [ho]; cases (S11.callerIndex (rootCaller r.2.1 true)).2.1 <;> rfl
    rw [h2, ← a3, ← b3, hblue, c3] at h1
    exact other_unique h1 hT
  refine ⟨fun n W => valid_wall hw hP, fun n m W W' => one_wall hw hP, fun n m W W' => apart_walls hw hP, fun n W => wall_loop hw hP,
    fun a => loop_wall hw hP, hside, hblue, fun b => ?_⟩
  cases b
  · rw [hred]
    exact (hpos _).trans_eq (area_image r.1.2.1.1.1 (domain_two hsi hin r.1.2.1.1.2.2).openB).symm
  · rw [hblue]
    exact (hpos _).trans_eq (area_image r.1.2.1.1.1 (domain_two hsi hin r.1.2.1.1.2.2).openA).symm

/-- **The walls of a typical exploration.** -/
theorem Gap1_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hd : CriticalFK.S10.U6_1c_disk) (hr : CriticalFK.S10.U6_1c_removal) (hs : CriticalFK.S43.U6_1a) (ht : CriticalFK.S43.U6_1a_signs) :
    CriticalFK.P1862.Gap1 := by
  intro Λ q _ hΛ hq
  filter_upwards [P1889.good_draw ⟨hs, ht, hC, hd, hr, h6⟩ h9 hΛ hq] with r h using facts h

end CriticalFK.P1900
#print axioms CriticalFK.P1900.Gap1_of
