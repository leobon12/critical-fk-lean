import CriticalFK.P220Large

/-! Every occupied slot is at finite graph depth from every occupied root. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P220
open S11 S10 P209 P202
variable {J : AuxiliaryField}

/-- Two slots which are at finite depth from the same roots. -/
def Linked (S : WallSystem) (i j : ℕ) : Prop :=
  ∀ d, IsGraphDepth d → ∀ root, d S root i < ⊤ ↔ d S root j < ⊤

theorem Linked.symm {S : WallSystem} {i j : ℕ} (h : Linked S i j) : Linked S j i :=
  fun d hd r => (h d hd r).symm

theorem Linked.trans {S : WallSystem} {i j k : ℕ} (h : Linked S i j) (h' : Linked S j k) :
    Linked S i k := fun _ hd r => (h _ hd r).trans (h' _ hd r)

theorem linked_contact {S : WallSystem} {i j : ℕ}
    (h : (wallTrace S i ∩ wallTrace S j).Nonempty) : Linked S i j := fun _ hd r =>
  ⟨graphDepth_finite_of_contact hd S r i j h,
    graphDepth_finite_of_contact hd S r j i (inter_comm _ _ ▸ h)⟩

theorem linked_walk {S : WallSystem} {G : WallGraph}
    (hverts : ∀ L, G.vertex L → ∃ i, wallTrace S i = L.trace) {L M : ST3.Loop} {n : ℕ}
    (hw : WallWalk G L M n) (i j : ℕ) (hi : wallTrace S i = L.trace) (hj : wallTrace S j = M.trace) :
    Linked S i j := by
  induction hw generalizing i j with
  | nil L hL =>
    exact linked_contact (by rw [hi, hj, inter_self]; exact (P39.traceCompact L).nonempty)
  | @cons L M N n h rest ih =>
    obtain ⟨k, hk⟩ := hverts M h.2.1
    exact (linked_contact (by rw [hi, hk]; exact h.2.2.2)).trans (ih k j hk hj)

theorem plane_compact {a : ST3.Loop} (hp : pole ∉ a.trace) : IsCompact (pt ⁻¹' a.trace) :=
  hcoe.isInducing.isCompact_preimage' (P39.traceCompact a).isCompact fun x hx => by
    cases x using OnePoint.rec with
    | infty => exact (hp hx).elim
    | coe z => exact ⟨z, rfl⟩

theorem trace_of_slot {S : WallSystem} {i : ℕ} {W : Wall} (h : S i = some W) :
    wallTrace S i = W.loop.trace := by simp [wallTrace, h]

/-- The base and every vertex of a gasket graph are linked. -/
theorem linked_gasket (N : Nice J) {W : Wall} {s : Side} (hW : IsDisk (walls false J) W s)
    {L : ST3.Loop} (hL : (graphAt J W s).vertex L) {i j : ℕ}
    (hi : wallTrace (comparisonWalls J) i = W.loop.trace)
    (hj : wallTrace (comparisonWalls J) j = L.trace) : Linked (comparisonWalls J) i j := by
  have hr := N.reach W hW.1 s (disk_jordan (valid_of (N.valid false) hW.1)
    (N.noPole false _ hW.1) hW.2) L hL
  obtain ⟨b, ⟨n, rfl, hn⟩, -⟩ := sInf_lt_iff.mp hr
  exact linked_walk (graphAt_vertex_trace J W s hW.1) hn i j hi hj

/-- Bounded sides of nested loops are nested. -/
theorem nest_side {Y Z : Wall} {u t : Side} (hY : Y.Valid) (hZ : Z.Valid)
    (h : Y.loop.trace ⊆ Z.side t) (hu : pole ∉ Y.side u) (ht : pole ∉ Z.side t)
    (hp : pole ∉ Y.loop.trace) : Y.side u ⊆ Z.side t := by
  have h1 : (Z.side t)ᶜ = Z.side (opp t) ∪ Z.loop.trace := by
    have h3 := opp_sides hZ t
    ext x
    have h4 : x ∈ Z.side t ∪ Z.side (opp t) ↔ x ∉ Z.loop.trace := by rw [h3.union]; rfl
    have h5 : x ∈ Z.side t → x ∉ Z.side (opp t) := fun a b => h3.disj.le_bot ⟨a, b⟩
    simp only [mem_union, mem_compl_iff] at h4 ⊢
    tauto
  have hc : IsPreconnected (Z.side t)ᶜ := by
    rw [h1]; exact (side_union_connected hZ _).isPreconnected
  have h2 : pole ∈ Y.side (opp u) := by
    have : pole ∈ Y.side u ∪ Y.side (opp u) := by rw [(opp_sides hY u).union]; exact hp
    exact this.resolve_left hu
  have h3 := sub_side hY hc (disjoint_compl_left.mono_right h) ⟨pole, ht, h2⟩
  intro x hx
  by_contra hn
  exact (opp_sides hY u).disj.le_bot ⟨hx, h3 hn⟩

/-- The disks between the wall `V` and the disk `(W, s)`. -/
def Between (S : WallSystem) (W : Wall) (s : Side) (A : Set Sph) (Y : Wall) (u : Side) : Prop :=
  IsDisk S Y u ∧ Y.side u ⊆ W.side s ∧ A ⊆ Y.side u

theorem between_finite (N : Nice J) {W : Wall} {s : Side} (hW : IsDisk (walls false J) W s)
    {A : Set Sph} (hA : A.Nontrivial) :
    {n | ∃ Y u, walls false J n = some Y ∧ Between (walls false J) W s A Y u}.Finite := by
  have hS := N.valid false
  have hK := disk_compact (valid_of hS hW.1) (N.noPole false _ hW.1) hW.2
  obtain ⟨x, hx, y, hy, hxy⟩ := hA
  by_cases hp : pole ∈ A
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro n ⟨Y, u, -, hY⟩
    exact hY.1.2 (hY.2.2 hp)
  cases x using OnePoint.rec with
  | infty => exact (hp hx).elim
  | coe x =>
  cases y using OnePoint.rec with
  | infty => exact (hp hy).elim
  | coe y =>
  have hne : x ≠ y := fun h => hxy (congrArg pt h)
  refine (large_finite hS (N.noPole false) hK (dist_pos.2 hne)).subset ?_
  rintro n ⟨Y, u, hn, hY⟩
  have hsub : disk Y u ⊆ disk W s := disk_mono (valid_of hS hW.1) (valid_of hS ⟨n, hn⟩) hY.2.1
  exact ⟨Y, u, hn, hY.1.2, hsub,
    dist_le_diam_of_mem (hK.isBounded.subset hsub) (Or.inl (hY.2.2 hx)) (Or.inl (hY.2.2 hy))⟩

/-- A wall inside a disk is linked to the wall of the disk. -/
theorem linked_inside (N : Nice J) {W : Wall} {s : Side} (hW : IsDisk (walls false J) W s) {i : ℕ}
    (hi : wallTrace (comparisonWalls J) i = W.loop.trace) (m : ℕ) : ∀ (V : Wall) (j : ℕ),
    Occurs (walls false J) V → V.loop.trace ⊆ W.side s →
    {n | ∃ Y u, walls false J n = some Y ∧ Between (walls false J) W s V.loop.trace Y u}.ncard = m →
    wallTrace (comparisonWalls J) j = V.loop.trace → Linked (comparisonWalls J) i j := by
  have hS := N.valid false
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V j hV hVW hcard hj
  have hVv := valid_of hS hV
  have hfin := between_finite N hW (simple_trace_nontrivial hVv.1)
  obtain ⟨Y, u, hY, hmin⟩ := exists_least (P := Between (walls false J) W s V.loop.trace)
    ⟨W, s, hW, Subset.rfl, hVW⟩ (fun Y u h => h.1.1) hfin
  have hYv := valid_of hS hY.1.1
  -- `V` is a direct child of the least disk
  have hchild : DirectChild (walls false J) Y u V := by
    refine ⟨hV, hY.2.2, ?_⟩
    rintro ⟨X, hX, hXV, hXY, t, h1, h2⟩
    have h3 := hmin X t ⟨⟨hX, fun h => hY.1.2 (h2 h)⟩, h2.trans hY.2.1, h1⟩ h2
    obtain ⟨x, hx⟩ := (trace_connected (valid_of hS hX)).nonempty
    exact (side_disj (valid_of hS hX) t).le_bot ⟨h3 ▸ hXY hx, hx⟩
  obtain ⟨n, hn⟩ := hY.1.1
  have hk : comparisonWalls J (2 * n + 1) = some Y := (comparisonWalls_odd J n).trans hn
  have h1 : Linked (comparisonWalls J) (2 * n + 1) j :=
    linked_gasket N hY.1 (Or.inr (Or.inl ⟨V, hchild, rfl⟩)) (trace_of_slot hk) hj
  refine Linked.trans ?_ h1
  by_cases he : Y.loop = W.loop
  · exact linked_contact (by
      rw [hi, trace_of_slot hk, he, inter_self]; exact (trace_connected (valid_of hS hW.1)).nonempty)
  have hYW : Y.loop.trace ⊆ W.side s := by
    have h2 := (opp_sides hYv u).clA.trans (closure_mono hY.2.1)
    rw [closure_side (valid_of hS hW.1)] at h2
    intro x hx
    exact (h2 hx).resolve_right fun h3 => (disj_of hS hY.1.1 hW.1 he).le_bot ⟨hx, h3⟩
  refine ih _ ?_ Y _ hY.1.1 hYW rfl (trace_of_slot hk)
  rw [← hcard]
  refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ hfin
  · rintro k ⟨Z, t, hZ, h2, h3, h4⟩
    exact ⟨Z, t, hZ, h2, h3, hY.2.2.trans (nest_side hYv (valid_of hS h2.1) h4 hY.1.2 h2.2
      (N.noPole false _ hY.1.1))⟩
  · obtain ⟨Z, t, hZ, -, -, h4⟩ := hsub ⟨Y, u, hn, hY⟩
    rw [hn] at hZ
    obtain rfl := Option.some.inj hZ
    obtain ⟨x, hx⟩ := (trace_connected hYv).nonempty
    exact (side_disj hYv t).le_bot ⟨h4 hx, hx⟩

/-- A wall of the shifted system is linked to an ordinary wall. -/
theorem linked_shifted (N : Nice J) {V : Wall} (hV : Occurs (walls true J) V) {j : ℕ}
    (hj : wallTrace (comparisonWalls J) j = V.loop.trace) :
    ∃ n Y, walls false J n = some Y ∧ Linked (comparisonWalls J) (2 * n + 1) j := by
  have hS := N.valid false
  have hVv := valid_of (N.valid true) hV
  by_cases hc : ∃ X, Occurs (walls false J) X ∧ (X.loop.trace ∩ V.loop.trace).Nonempty
  · obtain ⟨X, ⟨n, hn⟩, hX⟩ := hc
    exact ⟨n, X, hn, linked_contact (by
      rw [trace_of_slot ((comparisonWalls_odd J n).trans hn), hj]; exact hX)⟩
  push Not at hc
  have hd : ∀ X, Occurs (walls false J) X → Disjoint V.loop.trace X.loop.trace := fun X hX => by
    rw [disjoint_iff_inter_eq_empty, inter_comm]; exact hc X hX
  obtain ⟨W, s, hW, hsub⟩ := exists_large N (plane_compact (N.noPole true V hV))
  have hVW : V.loop.trace ⊆ W.side s := fun x hx => by
    cases x using OnePoint.rec with
    | infty => exact (N.noPole true V hV hx).elim
    | coe z => exact hsub ⟨z, hx, rfl⟩
  obtain ⟨Y, u, hY, hmin⟩ := exists_least (P := Between (walls false J) W s V.loop.trace)
    ⟨W, s, hW, Subset.rfl, hVW⟩ (fun Y u h => h.1.1)
    (between_finite N hW (simple_trace_nontrivial hVv.1))
  obtain ⟨n, hn⟩ := hY.1.1
  refine ⟨n, Y, hn, linked_gasket N hY.1 (Or.inr (Or.inr ⟨V, hV, rfl, fun x hx => ?_, ?_⟩))
    (trace_of_slot ((comparisonWalls_odd J n).trans hn)) hj⟩
  · refine mem_gasket.2 ⟨subset_closure (hY.2.2 hx), fun Z t hZ hxZ => ?_⟩
    have h1 := sub_side (valid_of hS hZ.1.1) (trace_connected hVv).isPreconnected (hd Z hZ.1.1)
      ⟨x, hx, hxZ⟩
    exact child_ne hS hZ (hmin Z t ⟨child_disk hY.1.2 hZ, hZ.2.trans hY.2.1, h1⟩ hZ.2)
  · obtain ⟨x, hx⟩ := (trace_connected hVv).nonempty
    exact ⟨x, hx, hY.2.2 hx⟩

theorem linked_all (N : Nice J) {i j : ℕ} (hi : (comparisonWalls J i).isSome)
    (hj : (comparisonWalls J j).isSome) : Linked (comparisonWalls J) i j := by
  have hS := N.valid false
  -- first two ordinary walls
  have key : ∀ m n W V, walls false J m = some W → walls false J n = some V →
      Linked (comparisonWalls J) (2 * m + 1) (2 * n + 1) := fun m n W V hW hV => by
    obtain ⟨X, s, hX, hsub⟩ := exists_large N
      ((plane_compact (N.noPole false W ⟨m, hW⟩)).union (plane_compact (N.noPole false V ⟨n, hV⟩)))
    obtain ⟨k, hk⟩ := hX.1
    have h1 : ∀ V n, walls false J n = some V → pt '' (pt ⁻¹' V.loop.trace) ⊆ X.side s →
        Linked (comparisonWalls J) (2 * k + 1) (2 * n + 1) := fun V n hV h => by
      refine linked_inside N hX (trace_of_slot ((comparisonWalls_odd J k).trans hk)) _ V _ ⟨n, hV⟩
        (fun x hx => ?_) rfl (trace_of_slot ((comparisonWalls_odd J n).trans hV))
      cases x using OnePoint.rec with
      | infty => exact (N.noPole false V ⟨n, hV⟩ hx).elim
      | coe z => exact h ⟨z, hx, rfl⟩
    exact (h1 W m hW ((image_mono subset_union_left).trans hsub)).symm.trans
      (h1 V n hV ((image_mono subset_union_right).trans hsub))
  have red : ∀ i, (comparisonWalls J i).isSome → ∃ n Y, walls false J n = some Y ∧
      Linked (comparisonWalls J) (2 * n + 1) i := fun i hi => by
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 hi
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · exact linked_shifted N ⟨k, (comparisonWalls_even J k).symm.trans hV⟩ (trace_of_slot hV)
    · exact ⟨k, V, (comparisonWalls_odd J k).symm.trans hV, fun _ _ _ => Iff.rfl⟩
  obtain ⟨m, W, hW, h1⟩ := red i hi
  obtain ⟨n, V, hV, h2⟩ := red j hj
  exact (h1.symm.trans (key m n W V hW hV)).trans h2

/-- **Finite reachability** of all occupied slots. -/
theorem depth_finite (N : Nice J) {d : DepthReader} (hd : IsGraphDepth d) {root i : ℕ}
    (hr : (comparisonWalls J root).isSome) (hi : (comparisonWalls J i).isSome) :
    d (comparisonWalls J) root i < ⊤ := by
  refine (linked_all N hr hi d hd root).1 ?_
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hr
  rw [graphDepth_self_zero hd _ _ (by
    rw [trace_of_slot hW]; exact (P39.traceCompact W.loop).nonempty)]
  exact ENat.natCast_lt_top 0

end CriticalFK.P220
