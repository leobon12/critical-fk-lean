import CriticalFK.P231Nodes
import CriticalFK.P223Walls
import CriticalFK.P220Lift

/-! P231, part (1), deterministic: a terminal cell of the sweep of a wall side is the side of a wall;
no active cell is one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P231
open S10 P214 P223 P202

/-- What is used of one field. -/
structure Fair (J : AuxiliaryField) : Prop where
  good : GoodJ J
  fine : ∀ W, Occurs (walls false J) W → ∀ s, WallFine J W s

theorem ae_fair (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) : ∀ᵐ J ∂auxiliaryLaw, Fair J := by
  filter_upwards [ae_goodJ h1 hb hh, ae_wallFine h1 hb hh false] with J a b using ⟨a, b⟩

/-- The sweep of a side. -/
def swp (J : AuxiliaryField) (W : Wall) (s : Side) (a : List ℕ) : HalfNode :=
  from' (baseMean W s) (sideWindow W s) (baseMean W s) (baseField J W s) a

theorem fine_facts {J : AuxiliaryField} (hJ : Fair J) {W : Wall} (hW : Occurs (walls false J) W) (s : Side) :
    Out (sideWindow W s) (baseMean W s) (baseField J W s) ∧ (∀ a, Live (swp J W s a) → NodeFine (swp J W s a)) ∧
      ∀ n, baseField J W s ∉ ev bad (baseMean W s + 1 / 2) n (sideWindow W s) (baseMean W s) := by
  obtain ⟨z, hz⟩ := P211.mean_int W s
  have h := hJ.fine W hW s z (by rw [hz])
  unfold swp
  rw [hz]; exact h

theorem swp_append {J : AuxiliaryField} {W : Wall} {s : Side} (a b : List ℕ) :
    swp J W s (a ++ b) = b.foldl (nextHalf (baseMean W s)) (swp J W s a) := from_append a b

theorem swp_le (J : AuxiliaryField) (W : Wall) (s : Side) (a : List ℕ) :
    points (swp J W s a).domain ⊆ points (sideWindow W s) := from_domain_le _ _ _ _ a

section
variable {J : AuxiliaryField} (hJ : Fair J) {W : Wall} (hW : Occurs (walls false J) W) {s : Side} {a : List ℕ}
  (hp : (swp J W s a).present = true) (hn : ¬ Live (swp J W s a))
include hJ hW hp hn

/-- A terminal cell misses all drawn layers. -/
theorem terminal_off {b : List ℕ} (hb : Live (swp J W s b)) :
    Disjoint (points (swp J W s a).domain) (lay (swp J W s b)).trace := by
  rw [disjoint_left]
  intro z hz hzb
  have hcl := ((fine_facts hJ hW s).2.1 b hb).2.1 hzb
  obtain ⟨y, hya, hyb⟩ := _root_.mem_closure_iff.1 hcl _ (swp J W s a).domain.isOpen hz
  rcases fold_prefix a b _ hp hb.1 y hya hyb with h | h
  · obtain ⟨r, rfl⟩ := h
    cases r with
    | nil => rw [List.append_nil] at hb; exact hn hb
    | cons j r =>
      have h1 := hb.1
      rw [swp_append] at h1
      exact hn (fold_child h1).1
  · obtain ⟨r, rfl⟩ := h
    cases r with
    | nil => rw [List.append_nil] at hn; exact hn hb
    | cons j r =>
      have h2 : z ∈ points (cell (swp J W s b).domain (lay (swp J W s b)) j) := by
        rw [swp_append] at hz
        exact fold_domain_le r (nextHalf (baseMean W s) (swp J W s b) j) hz
      have h3 := P202.cell_le _ _ _ h2
      change z ∈ points (P202.offL _ _) at h3
      rw [P202.points_offL] at h3
      exact h3.2 hzb

theorem terminal_off_full :
    Disjoint (points (swp J W s a).domain) (fullLayer (sideWindow W s) (baseMean W s) (baseField J W s)).trace := by
  rw [disjoint_left]
  intro z hz hzF
  obtain ⟨k, hk, hs⟩ := P201.exists_bl (swp J W s a).domain.isOpen hz
  obtain ⟨n, b, -, hb, x, hx, hxk⟩ := (fine_facts hJ hW s).1 k (hs.trans (swp_le J W s a)) ⟨z, hzF, hk⟩
  exact disjoint_left.1 (terminal_off hJ hW hp hn (b := b) hb) (hs hxk) hx

/-- **A terminal cell is the side of a wall.** -/
theorem terminal_wall : ∃ X t, Occurs (walls false J) X ∧ X.side t ⊆ W.side s ∧
    points (sideWindow X t) = points (swp J W s a).domain := by
  have hS := hJ.good.valid false
  have hWv := valid_of hS hW
  obtain ⟨b, j, rfl⟩ : ∃ b j, a = b ++ [j] := by
    rcases List.eq_nil_or_concat a with h0 | ⟨b, i, h0⟩
    · subst h0; exact absurd ⟨rfl, rfl⟩ hn
    · exact ⟨b, i, by simpa using h0⟩
  set E := (swp J W s (b ++ [j])).domain with hE
  set F := fullLayer (sideWindow W s) (baseMean W s) (baseField J W s) with hF
  have hp' := hp
  rw [swp_append] at hp'
  obtain ⟨hbl, hj⟩ := fold_child hp'
  have hEc : E = cell (swp J W s b).domain (lay (swp J W s b)) j := by
    rw [hE, swp_append]; rfl
  have hoff := terminal_off_full hJ hW hp hn
  have hcar := hJ.good.carpet W hW s
  have hcar : pt '' F.trace = sideCarpet (walls false J) W s \ {pole} := hcar
  -- the rim of the cell is in the full layer
  have hfr : frontier (points E) ⊆ F.trace := by
    rw [hEc]
    refine (P211.frontier_cell ((fine_facts hJ hW s).2.1 b hbl).1 j).trans ?_
    refine (sub_closed_iff F.closed.isClosed).2 fun k hk => ?_
    exact (ok_facts hJ.good hW s).1 b.length k ⟨b, rfl, hbl, hk⟩
  have hne : (points E).Nonempty := by rw [hEc]; exact ⟨_, P211.cell_nonempty hj⟩
  have hcn : IsPreconnected (points E) := by rw [hEc]; exact P211.cell_preconn _ _ _
  obtain ⟨z, hz⟩ := hne
  have hzW : pt z ∈ W.side s := by
    have h := swp_le J W s _ hz
    rwa [P209.points_sideWindow hWv] at h
  have hzc : pt z ∉ sideCarpet (walls false J) W s := fun h => by
    have h1 : pt z ∈ pt '' F.trace := hcar ▸ ⟨h, OnePoint.coe_ne_infty z⟩
    exact disjoint_left.1 hoff hz (P211.pt_mem.1 h1)
  have h4 : pt z ∈ ⋃ V, ⋃ (_ : DirectChild (walls false J) W s V), ⋃ t, ⋃ (_ : V.side t ⊆ W.side s), V.side t := by
    by_contra h; exact hzc ⟨subset_closure hzW, h⟩
  simp only [mem_iUnion, exists_prop] at h4
  obtain ⟨X, hX, t, ht, hzX⟩ := h4
  have hXv := valid_of hS hX.1
  refine ⟨X, t, hX.1, ht, Subset.antisymm ?_ ?_⟩
  · -- the side is connected and misses the full layer
    have hc : IsPreconnected (points (sideWindow X t)) := by
      rcases P220.sideWindow_dirichlet hXv (hJ.good.ok X hX.1).1 t with h | h
      · exact (P201.dirichlet_iff1.1 h).1.isPreconnected
      · exact (P201.dirichlet_iff2.1 h).1.isPreconnected
    have hd : ∀ y ∈ points (sideWindow X t), y ∉ F.trace := fun y hy hyF => by
      have h1 : pt y ∈ sideCarpet (walls false J) W s := (hcar ▸ P211.pt_mem.2 hyF :
        pt y ∈ sideCarpet (walls false J) W s \ {pole}).1
      refine h1.2 ?_
      simp only [mem_iUnion, exists_prop]
      rw [P209.points_sideWindow hXv] at hy
      exact ⟨X, hX, t, ht, hy⟩
    intro y hy
    by_contra hyE
    have hz2 : z ∈ points (sideWindow X t) := by rw [P209.points_sideWindow hXv]; exact hzX
    obtain ⟨x, hx, hxf⟩ := ball_frontier hc ⟨z, hz2, hz⟩ ⟨y, hy, hyE⟩
    exact hd x hx (hfr hxf)
  · rw [P209.points_sideWindow hXv]
    have h1 : pt '' points E ⊆ X.side t := by
      refine sub_side hXv (hcn.image _ OnePoint.continuous_coe.continuousOn) ?_ ⟨pt z, ⟨z, hz, rfl⟩, hzX⟩
      rw [disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ hyX
      have h2 : pt y ∈ pt '' F.trace := hcar ▸ ⟨trace_sub_sideCarpet hS hX hyX, OnePoint.coe_ne_infty y⟩
      exact disjoint_left.1 hoff hy (P211.pt_mem.1 h2)
    exact fun y hy => h1 ⟨y, hy, rfl⟩
end

/-- The points of a loop near which a side is seen are limits of the side in the plane. -/
theorem trace_closure {X : Wall} (hX : X.Valid) (hp : pole ∉ X.loop.trace) (t : Side) {U : Window}
    (h : closure (points (sideWindow X t)) ⊆ points U) : X.loop.trace ⊆ onSphere U := by
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact (hp hx).elim
  | coe z =>
    refine ⟨z, h ?_, rfl⟩
    rw [_root_.mem_closure_iff]
    intro O hO hz
    obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := _root_.mem_closure_iff.1 ((P209.sides hX t).clA hx) (pt '' O)
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO) ⟨z, hz, rfl⟩
    exact ⟨w, hw, by rw [P209.points_sideWindow hX]; exact hy⟩

/-- **An active cell is not the side of a wall.** -/
theorem active_not_wall {J : AuxiliaryField} (hJ : Fair J) {W : Wall} (hW : Occurs (walls false J) W) {s : Side}
    {a : List ℕ} (ha : a ≠ []) (hl : Live (swp J W s a)) {X : Wall} (hX : Occurs (walls false J) X) {t : Side}
    (he : points (sideWindow X t) = points (swp J W s a).domain) : False := by
  have hS := hJ.good.valid false
  have hWv := valid_of hS hW
  have hXv := valid_of hS hX
  have hno := (hJ.good.ok X hX).1
  have hsub : points (sideWindow X t) ⊆ points (sideWindow W s) := he ▸ swp_le J W s a
  have hT := (ok_facts hJ.good hW s).2
  -- the domain has a rim point
  obtain ⟨j, b, hbj⟩ : ∃ j b, a = b ++ [j] := by
    rcases List.eq_nil_or_concat a with h0 | ⟨b, i, h0⟩
    · exact absurd h0 ha
    · exact ⟨i, b, by simpa using h0⟩
  have hne : (points (swp J W s a).domain).Nonempty := by
    have h1 := hl.1
    rw [hbj, swp_append] at h1 ⊢
    exact ⟨_, P211.cell_nonempty (fold_child h1).2⟩
  obtain ⟨y, hy⟩ : (frontier (points (swp J W s a).domain)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    have h1 : IsClopen (points (swp J W s a).domain) := isClopen_iff_frontier_eq_empty.2 h0
    have h2 := h1.eq_univ hne
    obtain ⟨x, hx⟩ := (trace_connected hXv).nonempty
    cases x using OnePoint.rec with
    | infty => exact hno hx
    | coe z =>
      have h3 : z ∈ points (sideWindow X t) := by rw [he, h2]; trivial
      rw [P209.points_sideWindow hXv] at h3
      exact (side_disj hXv t).le_bot ⟨h3, hx⟩
  obtain ⟨i, hyi, -⟩ := P201.exists_bl (O := (univ : Set ℂ)) isOpen_univ (mem_univ y)
  obtain ⟨z, hz⟩ := hne
  have hzX : pt z ∈ X.side t := by
    have h : z ∈ points (sideWindow X t) := he ▸ hz
    rwa [P209.points_sideWindow hXv] at h
  have hzW : pt z ∈ W.side s := by
    have h := swp_le J W s a hz
    rwa [P209.points_sideWindow hWv] at h
  -- the loop is not the base loop
  have hloop : W.loop ≠ X.loop := by
    intro h
    have h1 : X.side t ⊆ W.side s :=
      sub_side hWv (P209.sides hXv t).connA.isPreconnected (h ▸ side_disj hXv t) ⟨_, hzX, hzW⟩
    have h2 : W.side s ⊆ X.side t :=
      sub_side hXv (P209.sides hWv s).connA.isPreconnected (h ▸ side_disj hWv s) ⟨_, hzW, hzX⟩
    have h3 : points (swp J W s a).domain = points (from' (baseMean W s) (sideWindow W s) (baseMean W s)
        (baseField J W s) []).domain := by
      show _ = points (sideWindow W s)
      rw [← he, P209.points_sideWindow hXv, P209.points_sideWindow hWv, Subset.antisymm h1 h2]
    exact ha (same_sweep (i := i) hT hl.1 rfl (by rw [h3.symm]; rfl) hy hyi)
  have hdis : Disjoint (X.side t) W.loop.trace := by
    rw [disjoint_left]
    intro x hx hxW
    cases x using OnePoint.rec with
    | infty => exact (hJ.good.ok W hW).1 hxW
    | coe u =>
      have h1 : u ∈ points (sideWindow W s) := hsub (by rw [P209.points_sideWindow hXv]; exact hx)
      rw [P209.points_sideWindow hWv] at h1
      exact (side_disj hWv s).le_bot ⟨h1, hxW⟩
  have hin : X.side t ⊆ W.side s :=
    sub_side hWv (P209.sides hXv t).connA.isPreconnected hdis ⟨_, hzX, hzW⟩
  have hmiss := drawn_miss hJ.good hW hX hloop hin a hl
  rw [he] at hmiss
  -- the window is one cell
  obtain ⟨n, hn⟩ := P202.exists_cell (V := (swp J W s a).domain) (A := lay (swp J W s a)) ⟨hz, disjoint_left.1 hmiss hz⟩
  have hidx := P202.index_of_mem hn
  have hcn : IsPreconnected (points (swp J W s a).domain) := by
    have h1 := hl.1
    rw [hbj, swp_append]; exact P211.cell_preconn _ _ _
  refine no_bad hT hl (bad_of (i := i) hy hyi (D := points (swp J W s a).domain) ?_ (fun x hx => hx.1) hidx)
  rw [P202.points_cell hidx] at hn
  show points (swp J W s a).domain ⊆ points (cell (swp J W s a).domain (lay (swp J W s a)) n)
  rw [P202.points_cell hidx, connectedComponentIn_eq hn]
  exact hcn.subset_connectedComponentIn hz fun x hx => ⟨hx, disjoint_left.1 hmiss hx⟩

/-- **Two copies**: a cell inside the common window is active in both or in none. -/
theorem active_common {J J' : AuxiliaryField} (hJ : Fair J) (hJ' : Fair J') {U : Window}
    (hloc : P209.SameIn (onSphere U) (walls false J) (walls false J')) {W W' : Wall}
    (hW : Occurs (walls false J) W) (hW' : Occurs (walls false J') W') {s s' : Side} {a a' : List ℕ} (ha' : a' ≠ [])
    (hp : (swp J W s a).present = true) (he : (swp J W s a).domain = (swp J' W' s' a').domain)
    (hU : closure (points (swp J W s a).domain) ⊆ points U) (hl : Live (swp J' W' s' a')) : Live (swp J W s a) := by
  by_contra hn
  obtain ⟨X, t, hX, -, hXE⟩ := terminal_wall hJ hW hp hn
  have hXv := valid_of (hJ.good.valid false) hX
  obtain ⟨Y, hY, hXY⟩ := hloc.1 X hX
    (trace_closure hXv (hJ.good.ok X hX).1 t (hXE ▸ hU))
  refine active_not_wall hJ' hW' ha' hl hY (t := t) ?_
  rw [← he, ← hXE]
  unfold sideWindow
  rw [P220.sameWall_side hXY]

end CriticalFK.P231
