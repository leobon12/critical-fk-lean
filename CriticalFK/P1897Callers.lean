import CriticalFK.P1897Field
import CriticalFK.P1897Chart
import CriticalFK.P1896

/-! P1897: callers after a similarity, for two fixed frames. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1897
open S10 S11 P1759 P1018 P1895
open P1896 (Typ baseOf)
open IGBlueprint.Lib.N21_2Fin (CodeIx)

variable {z a : ℂ}

/-- A canonical side of an ordinary wall. -/
def Can (b : Base) (W : S10.Wall) (s : Side) : Prop :=
  Occurs (walls false b.1) W ∧ (W.loop.trace = rootTrace b ∨ Disjoint (rootTrace b) (W.side s))

/-- The node on the side s of the wall W with the address x. -/
abbrev nd (b : Base) (W : S10.Wall) (s : Side) (x : List ℕ) : HalfNode := P231.swp b.1 W s x

/-- What is used of one frame. -/
structure Ready (ε : Finset ℕ → Option CodeIx → ℕ → ℝ) (u : Frame) : Prop where
  typ : Typ u
  nice : P209.Nice u.2.1
  fine : Fine ε u.2.1
  pair : Paired u.1.1.2 u.2.1
  read : ∀ n, K13.Met (idle u.2) n → ∃ k, (K13.quantum (idle u.2) n).Pulls 0 (callerOf u.2 n).node.field k ∧
    P231.Tr (shift k (-((callerOf u.2 n).node.mean * heightGap)))

/-- What is used of one frame and one similarity. -/
structure Movable (ε : Finset ℕ → Option CodeIx → ℕ → ℝ) (z a : ℂ) (ha : a ≠ 0) (u : Frame) : Prop where
  fine : Fine ε (P1915.pull z a u.2.1)
  sys : SameSystem (mapSystem (P1917.aff z a ha).symm (walls false u.2.1)) (walls false (P1915.pull z a u.2.1))
  add : SameSystem (mapSystem (P1917.aff z a ha).symm (walls false u.1.1.2)) (walls false (P1915.pull z a u.1.1.2))
  same : ∀ (k : ℤ) W, Occurs (walls false u.2.1) W → ∀ s x, (nd u.2 W s x).present = true → P227.atNode (Same z a k) (nd u.2 W s x)

variable {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} {u u' : Frame}

theorem can_of (h : Typ u) {n : ℕ} {s : Side} {x : List ℕ} {W : S10.Wall}
    (hC : P223.CallerAt P598.depth u.2.1 u.2.2.2.1 n s x W) : Can u.2 W s ∧ (nd u.2 W s x).present = true := by
  obtain ⟨h1, h2, h3, h4⟩ := hC
  have hv := h.good.nice.valid
  obtain ⟨w, -⟩ := P223.comparison_parity hv h1 h2
  refine ⟨⟨⟨_, w⟩, h3.imp (fun e => ?_) id⟩, (congrArg HalfNode.present (P231.caller_node (d := P598.depth) (r := u.2.2.2.1) h1)).symm.trans h4⟩
  unfold rootTrace wallTrace; rw [← e, h1]

theorem at_of (h : Typ u) {s : Side} {x : List ℕ} {W : S10.Wall} (hC : Can u.2 W s) (hp : (nd u.2 W s x).present = true) :
    ∃ n, P223.CallerAt P598.depth u.2.1 u.2.2.2.1 n s x W := by
  obtain ⟨⟨j, hj⟩, h2⟩ := hC
  have hv := h.good.nice.valid false
  have par := (hv.1 W ⟨j, hj⟩).2.1
  have hn : comparisonWalls u.2.1 (2 * j + 1) = some W := (P220.comparisonWalls_odd _ _).trans hj
  rcases h2 with h2 | h2
  · obtain ⟨R, r1, r2, -⟩ := h.central
    obtain ⟨w, -⟩ := P223.comparison_parity h.good.nice.valid r1 r2
    have e : rootTrace u.2 = R.loop.trace := by unfold rootTrace wallTrace; rw [r1]
    have e2 : W = R := P208.occurs_eq_of_loop_eq hv ⟨j, hj⟩ ⟨_, w⟩
      (P209.loop_eq_of_trace_eq (hv.1 W ⟨j, hj⟩).1.1 (hv.1 R ⟨_, w⟩).1.1 (h2.trans e))
    subst e2
    exact ⟨_, r1, r2, Or.inl rfl, by rw [P231.caller_node r1]; exact hp⟩
  · exact ⟨_, hn, par, Or.inr h2, by rw [P231.caller_node hn]; exact hp⟩

def kindOf (x : List ℕ) : Fin 3 := if x = [] then 0 else if Even x.length then 2 else 1

/-- The present callers are the present nodes on canonical sides. -/
theorem slot (h : Typ u) {n : ℕ} (hn : isPresent u.2 n) : ∃ W s x, Can u.2 W s ∧ (nd u.2 W s x).present = true ∧
    (callerOf u.2 n).node = nd u.2 W s x ∧ (callerOf u.2 n).kind = kindOf x ∧ (callerOf u.2 n).interiorSide = decide (s = .left) := by
  obtain ⟨m, t, x, W, h1, h2⟩ := P231.slot_at (d := P598.depth) (b := baseOf u.2) (s := 0) hn
  obtain ⟨c1, c2⟩ := can_of h h1
  refine ⟨W, t, x, c1, c2, ?_, ?_, ?_⟩
  · exact (congrArg UnroutedCaller.node h2).trans (P231.caller_node h1.wall)
  · exact congrArg UnroutedCaller.kind h2
  · exact congrArg UnroutedCaller.interiorSide h2

theorem back (h : Typ u) {W : S10.Wall} {s : Side} {x : List ℕ} (hC : Can u.2 W s) (hp : (nd u.2 W s x).present = true) :
    ∃ n, isPresent u.2 n ∧ (callerOf u.2 n).node = nd u.2 W s x ∧ (callerOf u.2 n).kind = kindOf x ∧
      (callerOf u.2 n).interiorSide = decide (s = .left) := by
  obtain ⟨n, hn⟩ := at_of h hC hp
  obtain ⟨m, m1, m2⟩ := P1896.slot_of (d := P598.depth) (b := baseOf u.2) (s := 0) h.fair h.rooted
    ⟨n, s, x, W, hn.wall, hn.parity, hn.root, rfl, hn.present⟩
  refine ⟨m, m1, ?_, ?_, ?_⟩
  · exact (congrArg UnroutedCaller.node m2).trans (P231.caller_node hn.wall)
  · exact congrArg UnroutedCaller.kind m2
  · exact congrArg UnroutedCaller.interiorSide m2

/-- One side of every ordinary wall is canonical. -/
theorem exists_can (h : Typ u) {W : S10.Wall} (hW : Occurs (walls false u.2.1) W) : ∃ s, Can u.2 W s := by
  have hv := h.good.nice.valid false
  by_cases h1 : W.loop.trace = rootTrace u.2
  · exact ⟨.left, hW, Or.inl h1⟩
  obtain ⟨R, r1, r2, -⟩ := h.central
  obtain ⟨w, -⟩ := P223.comparison_parity h.good.nice.valid r1 r2
  have e : rootTrace u.2 = R.loop.trace := by unfold rootTrace wallTrace; rw [r1]
  have hd : Disjoint R.loop.trace W.loop.trace := hv.2.2.2 R W ⟨_, w⟩ hW fun e' => h1 (by rw [e, e'])
  obtain ⟨s, hs⟩ := P202.exists_side (hv.1 W hW).1 (P223.loop_trace_connected R.loop).isPreconnected hd
  refine ⟨s.opp, hW, Or.inr ?_⟩
  rw [e]
  exact (P209.sides (hv.1 W hW).1 s).disj.mono_left hs

/-! ### Two frames -/

/-- The wall W' is the wall W before the similarity. -/
def Mate (e : ST3.Sphere ≃ₜ ST3.Sphere) (W W' : S10.Wall) : Prop := e '' W'.loop.trace = W.loop.trace ∧ e '' W'.left = W.left

theorem mate_side {e : ST3.Sphere ≃ₜ ST3.Sphere} {W W' : S10.Wall} (h : Mate e W W') (s : Side) : e '' W'.side s = W.side s := by
  cases s
  · exact h.2
  · show e '' (W'.loop.traceᶜ \ W'.left) = W.loop.traceᶜ \ W.left
    rw [image_sdiff e.injective, image_compl_eq e.bijective, h.1, h.2]

theorem mate_window (ha : a ≠ 0) {W W' : S10.Wall} (h : Mate (P1917.aff z a ha) W W') (v : W.Valid) (v' : W'.Valid) (s : Side) :
    sideWindow W' s = bk z a (sideWindow W s) := by
  refine TopologicalSpace.Opens.ext ?_
  show points (sideWindow W' s) = af z a ⁻¹' points (sideWindow W s)
  rw [P209.points_sideWindow v, P209.points_sideWindow v']
  ext w
  show pt w ∈ W'.side s ↔ pt (af z a w) ∈ W.side s
  rw [← mate_side h s, show pt (af z a w) = P1917.aff z a ha (pt w) from (P1917.aff_pt z ha w).symm]
  exact ((P1917.aff z a ha).injective.mem_set_image).symm

theorem can_mate {e : ST3.Sphere ≃ₜ ST3.Sphere} {b b' : Base} {W W' : S10.Wall} (h : Mate e W W') (hW : Occurs (walls false b.1) W)
    (hW' : Occurs (walls false b'.1) W') (hr : e '' rootTrace b' = rootTrace b) (s : Side) : Can b W s ↔ Can b' W' s := by
  unfold Can
  rw [← hr, ← mate_side h s, ← h.1, e.injective.image_injective.eq_iff, disjoint_image_iff e.injective]
  simp only [hW, hW']

/-- **The lifts at mates** differ by the similarity and a whole number of gaps. -/
theorem lift_mate (ha : a ≠ 0) {J K : AuxiliaryField} {j : ℤ} (hj : K.rep = shift (P1915.pull z a J).rep (j * heightGap)) {l l' : PlaneField}
    (h : IsRealLift J l) (h' : IsRealLift K l') : ∃ k : ℤ, l' = mvP z a k l := by
  obtain ⟨i, hi⟩ := P205.lift_eq h
  obtain ⟨i', hi'⟩ := P205.lift_eq h'
  have h1 : IsRealLift (P1915.pull z a J) (MoT.S03F1.comp ⊤ (af z a) J.rep) := by
    have h2 := P348.pull_red (W := ⊤) (U := ⊤) ⟨0, trivial⟩ (af_conf z ha) J.rep
    have h3 : (localField ⊤ J : LocalAuxiliaryField ⊤) = reduceField commonPeriod J.rep := by
      show reduceField _ (restrictField ⊤ J.rep) = _
      rw [P701.restrict_top]
    show reduceField commonPeriod _ = scalarPullback ⊤ ⊤ (af z a) (localField ⊤ J)
    rw [h3]; exact h2.symm
  obtain ⟨i₂, h2⟩ := P205.lift_eq h1
  refine ⟨j + 4 * i' - 4 * i₂ - 4 * i, ?_⟩
  unfold mvP
  rw [hi', hj, hi, P53.comp_shift (af_conf z ha), h2, P205.shift_shift, P205.shift_shift, P205.shift_shift]
  congr 1
  unfold commonPeriod
  push_cast; ring

theorem baseMean_eq (W : S10.Wall) (s : Side) : baseMean W s = W.level + s.sign := by
  have hg := P202.heightGap_pos'.ne'
  unfold baseMean Wall.datum sideHeight integerHeight
  field_simp

end CriticalFK.P1897
#print axioms CriticalFK.P1897.exists_can
#print axioms CriticalFK.P1897.back
#print axioms CriticalFK.P1897.mate_window
#print axioms CriticalFK.P1897.can_mate
#print axioms CriticalFK.P1897.lift_mate
