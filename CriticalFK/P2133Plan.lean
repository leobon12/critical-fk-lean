import CriticalFK.P2133Mesh
import CriticalFK.P2133Bushy
import CriticalFK.P2051Plan

/-! P2133: PLAN of `P2051.Gap7` (rims are fine). True as typed.

First half (`PortMesh`). `portMesh_of` (`P2133Mesh`, proved) asks for one piece k of the block and almost every sample: `Fine C k`. Open: `Gap3` (rings), `Gap4` (central ring), `Gap5` (sweeps). `EndMesh` is not needed, since
a sweep ends before the lifetime. The path property which `Gap5` needs is proved already: `P1644.Fine` (part of `P1644.Set3`) forbids that a side comes back a second time to one level which it has not passed below.

Second half (`ShortTrees`). A stretch of slots without a triangle behind is a stretch of the rim of a disk of the exploration in which all slots are glued to one another (`TreeRun`). Proved: a critical disk of perimeter p has such a stretch
of length m with probability at most p (31/32)^m (`P2133Tree.crit_treeRun`), and with large probability NO disk of the explorations at finitely many addresses has one of length δ P (`P2133Bushy.bushy_likely`, both kinds of surface). So `Bushy` is typical,
and what is left is finite, for ONE scene: `Gap1` (slots without a triangle nearby), `Gap2` (labels which nobody uses up). The five pieces are independent. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2133
open I01 P1856 P2051

/-- The addresses which matter for a code: those of its pieces, and all addresses above them. -/
def addrs (c : FiniteChartCode) : List S12.Address := [] :: [0] :: (mosaicRequests c.key.requests).flatMap fun r => r.address.inits

/-- No disk of the explorations at the addresses of the code has a stretch of δ P slots which are all glued to one another. This is typical (`bushy_likely`). -/
def Bushy (δ : ℝ) (S : Scene) : Prop := BushyAt (addrs S.code) δ S.real.scale S.real.sample

/-- The label at the place a is used up in the block. -/
def Used (S : Scene) (a : Spot) : Prop := ∃ t, S.flag a = some t ∧ ∃ k y n, Slot S k y n (label S t)

/-- SLOTS WITHOUT A TRIANGLE NEARBY. Finite, one scene. Let the label of a be used up at the slot (k,y,n), and no slot (k,y,m), |m - n| ≤ ρ P, have a triangle of k behind it. Let D be the disk `before` of the sweep k, or the terminal disk. The slots of k on the side y are the
numbers 0..M-1, consecutive on the boundary of D (`PeelState.Valid`, `P2129Ports`, `P1804Kept`, `P2128Slots`). A slot which is used up and not glued to another slot of D has a triangle T of D behind it (`P2130Side.base_in`); T is not in the disk at the end, else the slot
would still be on its boundary (`P2130Side.in_off`, `flip_mem`); so T is in a child or a ring of a step of k (`step_cover`), hence at a place of k: `Behind`. So all slots in the window are `Paired` in D, and `Bushy` (D is one of the disks of `Arises`, first clause) gives less than δ P + 1 of them. As δ < ρ,
the window is the whole side: M < δ P + 1. Two sides for each piece, two flags for each label, at most 4 places of a flag in a piece (`P2130Count.triangle_places`; for rings the flags of the panel are different): N = 100 (number of requests + 1)^2 is enough. `TreeRun`, `Paired`: `P2133Tree`; change of root: `treeRun_rer` (`P2133Spot`).
Already compiled and very near: `P2129Slots` (`Num.swept`, `fresh_iff`, `on_label`), `P2129Open` (`Num.slot_iff`, `Swept.cons`, `Num.term`), `P2129Cell`, `P2129Count.sides_once`. -/
def Gap1 : Prop := ∃ N : FiniteChartCode → ℕ, ∀ (S : Scene) (δ ρ : ℝ), 0 < δ → δ < ρ → S.Fit → Plain S → Bushy δ S →
  ({a | (∃ y p, Open S a y p) ∧ Used S a ∧ ¬ Anchored S ρ a}.encard : ℝ≥0∞) ≤ ENNReal.ofReal (N S.code * (δ * S.real.scale + 1))

/-- LABELS WHICH NOBODY USES UP. Finite, one scene. The label v of an open place a near Z stands on the boundary of the disk D which its piece leaves (end of a sweep or ring) or of its child (inner side of a ring; the two disks of the central ring). Follow v through the steps of the address of D, and into the child whose boundary has v.
(1) v is used up by a step of a sweep p', or stands on a terminal disk p': then v is at a slot of p' (first or last slot, the target, excepted), and p' is in the block: the cells contain the edges (`activeEdgeTrace`, `DiskCell`) and the stars all flags with a corner in the cell (`MosaicPiece.star`, second half of `Scene.Covers`, `P2129Cell`, `P2129Open`).
(2) v is used up by a bridge or ring which is a piece of its own: at most 2 labels for each. (3) v is used up by steps which belong to no piece (ghost steps), or never. The pieces cover all triangles (`finiteMosaicAdmissible`), so such steps are bridges, and the children without a piece and a last disk without a piece have no triangle.
So the slots used up between two pieces of one address, without the children whose address is above a piece, are glued to one another: finitely many stretches (number: addresses in `addrs` and pieces), each shorter than δ P + 1 by `Bushy` (the children are in `Arises`, second clause). N depends on the code only. Tools: `P2129Cell` (darts used up at a step: `At`, `St`), `P2129Meet` (`Cons`, `sep_steps`, `cons_sub`), `P2129Ends.root_once`, `P2129Open`, `P2130Side`,
`P2130Count.own_once`, `P1684Use`, `P1118Pieces`. -/
def Gap2 : Prop := ∃ N : FiniteChartCode → ℕ, ∀ (S : Scene) (Z : Set ℂ) (δ : ℝ), 0 < δ → S.Fit → Plain S → S.Covers Z → Bushy δ S →
  ({a | S.Near Z a ∧ (∃ y p, Open S a y p) ∧ ¬ Used S a}.encard : ℝ≥0∞) ≤ ENNReal.ofReal (N S.code * (δ * S.real.scale + 1))

/-- RINGS ARE FINE. A designated ring or a slice of it, almost every sample. The address of the piece follows an address of the limit tree (`P1374.follow`; same trace: `trace_same`), so `RingMesh` and `SliceBalance` (`ExplorationMesh`, a.e.) speak of its panel. Outer rim: the positions p of `RingPanel.interface` are base numbers minus the start, so two places
with |p - p'| ≤ ρ P lie in a slice with at most ρ P + 1 outer bases, which is small for ρ < s. Inner rim: between them are at most ρ P inner bases, so by `SliceBalance` at most (ρ + ε) P + 2 outer ones; again a short slice. The tile at a place is a flag of the panel (`RingPanel.sides`, `crossedFlag`), so it lies in the slice of its base number (`RingPanel.sliceFlags`).
From the placement to the drawing: `P2044.drawing_image`, uniform continuity of `P2044.view` as in `P2044.fine_ae`. Admissible for large j: definition of `stableChartEvent`, `ae_allCharts`. Facts on the panel: `P2129Ring.face_ringed`, `P2129Slice` (`Ringed.side_iff`, `interface_iff`, `Num.sliced`), `P1343` (`Tidy`, `slots_nodup`). -/
def Gap3 : Prop := Base → ∀ (C : Case) (k : ℕ), ((∃ b ε, asked C k = some (.face b ε)) ∨ ∃ b ε t u, asked C k = some (.chunk b ε t u)) → Fine C k

/-- THE CENTRAL RING IS FINE. As for the rings of a step, with the first halves of `RingMesh` and `SliceBalance` (`centralPanel`; there the number of ALL bases with base number in [lo,hi) is 2 (hi - lo) up to ε P). No address to follow. The word of the ring can begin with inner letters; they have the base number 0 like the first run, and the raw order of the sides
(`P2128Raw.headSides`, `raw_central`) is only a permutation of `RingPanel.sides`, which does not matter here. Positions of the outer rim are base numbers minus the start; between two inner bases with |p - p'| ≤ ρ P there are at most (ρ + ε) P + 2 outer ones. `P2129Ring.central_ringed`, `P2129Slice.interface_iff`. -/
def Gap4 : Prop := Base → ∀ (C : Case) (k : ℕ) (t u : MosaicTime), asked C k = some (.central t u) → Fine C k

/-- SWEEPS ARE FINE. Almost every sample; `P2130Stage.sweep_small` is a model for the whole first part (`P1644.set3_ae`, `follow`, `cut_all`, `Win`, `sideLen_eq`). If the claim fails, there are sizes j_n and two labels on one side of the last state r, with heights h_n ≤ h'_n ≤ h_n + P/n and places at distance > κ. For a height y let c(y) be the last step before r
where the side has length ≤ y: the label at y was made by the ring step c(y) (`P2130Place.left_low`, `P1804Kept`, `P866Heights`), c is monotone, so all labels between them are new too. Go to an ultrafilter: c(h_n) → θ, c(h'_n) → θ', all lengths there → h. Any y_n in between has c(y_n) → θ or θ': else at this time θ'' the side takes the value h
and is ≥ h just before and just after, so `Spec` holds at θ'' and `Val` at θ', against `P1644.Fine` (`seen`, `Seen.val`, `above`). So the labels between h_n and h'_n fall into at most 6 consecutive groups: near θ before, at, after the big step (if there is one), the same for θ'. A group at one step is a short slice of its ring (`RingMesh`); the others lie in
`exploredCell` of a run which avoids the big step: small by `P1374.run_small`. Consecutive slots have a common corner, so the two places are within 6 κ/7. The active slot (n = 0) is a group for itself (`P2044.fine_ae`). Drawing: as in `Gap3`. -/
def Gap5 : Prop := Base → ∀ (C : Case) (k : ℕ) (b : S12.Address) (t u : MosaicTime), asked C k = some (.sweep b t u) → Fine C k

/-- Second half of `P2051.Gap7`. -/
theorem shortTrees_of (h1 : CriticalFK.P2133.Gap1) (h2 : CriticalFK.P2133.Gap2) (C : Case) (hC : PlainCase C) {Z : Set ℂ} (hZ : IsCompact Z) (bound : ℕ) {θ : ℝ≥0∞} (hθ : θ ≠ 0)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) : Likely C Z bound θ (ShortTrees Z ε ρ) := by
  obtain ⟨N₁, h1⟩ := h1
  obtain ⟨N₂, h2⟩ := h2
  set K : ℝ := N₁ C.c + N₂ C.c + 1 with hK
  have hK0 : 0 < K := by positivity
  set δ : ℝ := min (ρ / 2) (ε / (2 * K)) with hδ
  have h0 : 0 < δ := by positivity
  have hδρ : δ < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hδε : K * δ ≤ ε / 2 := by
    calc K * δ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK0.le
      _ = ε / 2 := by field_simp
  have hθ2 : θ / 2 ≠ 0 := (ENNReal.half_pos hθ).ne'
  have l1 : Likely C Z bound (θ / 2) fun S => S.Covers Z ∧ S.Fit :=
    Likely.of_two (covers_likely C hZ bound (ENNReal.half_pos hθ2).ne') (fit_likely C Z bound _) fun S a b => ⟨a, b⟩
  have l2 := bushy_likely C (addrs C.c) bound h0 hθ2
  have l3 := (scale_tendsto C).eventually_ge_atTop (2 * K / ε)
  filter_upwards [l1, l2, l3] with j a1 a2 a3
  refine (measure_mono (t := {s | s ∈ C.Protects Z ∧ ¬ ((C.scene j s).Covers Z ∧ (C.scene j s).Fit)} ∪
    {s | ¬ BushyAt (addrs C.c) δ (C.scene j s).real.scale (C.scene j s).real.sample}) fun s hs => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add a1 a2).trans (ENNReal.add_halves θ).le))
  by_contra hn
  obtain ⟨n1, n2⟩ := not_or.1 hn
  obtain ⟨hcov, hfit⟩ : (C.scene j s).Covers Z ∧ (C.scene j s).Fit := by_contra fun h => n1 ⟨hs.1, h⟩
  have hb : Bushy δ (C.scene j s) := by_contra fun h => n2 h
  refine hs.2 ?_
  have b1 := h1 (C.scene j s) δ ρ h0 hδρ hfit hC hb
  have b2 := h2 (C.scene j s) Z δ h0 hfit hC hcov hb
  set S := C.scene j s with hS
  have hP : S.real.scale = C.x.primary.scale j := rfl
  have hP0 : 0 < S.real.scale := by rw [hP]; exact lt_of_lt_of_le (by positivity) a3
  have hsub : {a | S.Near Z a ∧ (∃ y p, Open S a y p) ∧ ¬ Anchored S ρ a} ⊆
      {a | (∃ y p, Open S a y p) ∧ Used S a ∧ ¬ Anchored S ρ a} ∪ {a | S.Near Z a ∧ (∃ y p, Open S a y p) ∧ ¬ Used S a} := by
    rintro a ⟨c1, c2, c3⟩
    by_cases hu : Used S a
    · exact .inl ⟨c2, hu, c3⟩
    · exact .inr ⟨c1, c2, hu⟩
  have b3 : ({a | S.Near Z a ∧ (∃ y p, Open S a y p) ∧ ¬ Anchored S ρ a}.encard : ℝ≥0∞) ≤
      ({a | (∃ y p, Open S a y p) ∧ Used S a ∧ ¬ Anchored S ρ a}.encard : ℝ≥0∞) + ({a | S.Near Z a ∧ (∃ y p, Open S a y p) ∧ ¬ Used S a}.encard : ℝ≥0∞) := by
    exact_mod_cast (encard_le_encard hsub).trans (encard_union_le _ _)
  refine b3.trans ((add_le_add b1 b2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : S.code = C.c := rfl
  rw [hc]
  have c1 : 2 * K ≤ S.real.scale * ε := (div_le_iff₀ hε).1 (by rw [hP]; exact a3)
  have c2 : K * δ * S.real.scale ≤ ε / 2 * S.real.scale := mul_le_mul_of_nonneg_right hδε hP0.le
  have c3 : (N₁ C.c : ℝ) + N₂ C.c ≤ K := by linarith
  have c4 : 0 ≤ δ * S.real.scale + 1 := by positivity
  calc (N₁ C.c : ℝ) * (δ * S.real.scale + 1) + N₂ C.c * (δ * S.real.scale + 1) = (N₁ C.c + N₂ C.c) * (δ * S.real.scale + 1) := by ring
    _ ≤ K * (δ * S.real.scale + 1) := mul_le_mul_of_nonneg_right c3 c4
    _ ≤ ε * S.real.scale := by linarith

/-- **`P2051.Gap7` from the five pieces.** -/
theorem Gap7_plan (h1 : CriticalFK.P2133.Gap1) (h2 : CriticalFK.P2133.Gap2) (h3 : CriticalFK.P2133.Gap3) (h4 : CriticalFK.P2133.Gap4) (h5 : CriticalFK.P2133.Gap5) :
    CriticalFK.P2051.Gap7 := fun hB C hC Z hZ bound _ hθ =>
  ⟨fun _ hκ => portMesh_of C (fun k b t u h => h5 hB C k b t u h) (fun k b ε h => h3 hB C k (.inl ⟨b, ε, h⟩)) (fun k b ε t u h => h3 hB C k (.inr ⟨b, ε, t, u, h⟩))
      (fun k t u h => h4 hB C k t u h) Z bound hθ hκ,
    fun _ _ hε hρ => shortTrees_of h1 h2 C hC hZ bound hθ hε hρ⟩

end CriticalFK.P2133
#print axioms CriticalFK.P2133.Gap7_plan
