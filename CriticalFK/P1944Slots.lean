import CriticalFK.P1944Read
import CriticalFK.P231CallersOf

/-! P1944: numbers of callers and nodes of the walls (`canon_of_met`, `met_of_canon`), and a disk which reads the domain of a caller is a cell of it. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1944
open P1854
open S10 (heightGap HalfNode AuxiliaryField)
open S11 (QuantumChart comparisonWalls callerFrom callerIndex)
open P231 (swp)
open P214 (Live)
open K13 (depth)

variable {S : Scene} {τ : Tapes} {A : Adr} {n w r : ℕ} {s : Side} {a : List ℕ} {W : S10.Wall} {J : AuxiliaryField}

/-! ### Numbers and nodes -/

theorem kind_ne (d : S11.DepthReader) (h : (callerFrom d J r w s a).kind ≠ 1) : Even a.length := by
  by_contra he
  refine h ?_
  rw [P231.caller_kind, ite_eq_right (fun e => he (by rw [e]; exact ⟨0, rfl⟩)), ite_eq_right he]

/-- **The node of a number.** -/
theorem canon_of_met (h : K13.Met S.bare n) : ∃ w s a W, Canon S.field S.wall w s a W ∧
    K13.caller S.bare n = callerFrom depth S.field S.wall w s a := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨w, s, a, W, hC, e⟩ := P231.slot_at h1
  have e' : K13.caller S.bare n = callerFrom depth S.field S.wall w s a := e
  have hp := hC.present
  rw [P231.caller_node hC.wall] at hp
  exact ⟨w, s, a, W, ⟨hC.wall, hC.parity, hC.root, hp, kind_ne depth (e' ▸ h2)⟩, e'⟩

/-- **A number of a node.** -/
theorem met_of_canon (h : Canon S.field S.wall w s a W) : ∃ n, K13.Met S.bare n ∧
    S11.SameCaller (callerFrom depth S.field S.wall w s a) (K13.caller S.bare n) := by
  have hC : P223.CallerAt depth ((K13.alone S.bare).1.scalar 0) ((K13.alone S.bare).1.roots 0) w s a W :=
    ⟨h.wall, h.parity, h.away, (congrArg HalfNode.present (P231.caller_node (d := depth) (r := S.wall) h.wall)).trans h.present⟩
  obtain ⟨n, h1, h2⟩ := P231.exists_slot hC
  refine ⟨n, ⟨h1, ?_⟩, h2⟩
  have h3 : (callerFrom depth S.field S.wall w s a).kind = (K13.caller S.bare n).kind := h2.2.2.1
  rw [← h3, P231.caller_kind]
  split_ifs with h4 h5
  · decide
  · decide
  · exact absurd h.even h5

theorem canon_node (h : Canon S.field S.wall w s a W) (e : K13.caller S.bare n = callerFrom depth S.field S.wall w s a) :
    (K13.caller S.bare n).node = swp S.field W s a := by rw [e, P231.caller_node h.wall]

theorem kind_zero_iff (d : S11.DepthReader) : (callerFrom d J r w s a).kind = 0 ↔ a = [] := by
  rw [P231.caller_kind]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩

theorem canon_kind (e : K13.caller S.bare n = callerFrom depth S.field S.wall w s a) : (K13.caller S.bare n).kind = 0 ↔ a = [] := by
  rw [e, kind_zero_iff]

theorem canon_side (e : K13.caller S.bare n = callerFrom depth S.field S.wall w s a) : (K13.caller S.bare n).interiorSide = decide (s = .left) := by
  rw [e]; rfl

/-- **The index of a caller which is the side of a wall is no junk**: it is the number of a wall of J' with the odd parity. The default wall has the level 0, and
the mean of a side tells the parity. -/
theorem index_wall (h : comparisonWalls S.field w = some W) (hp : S10.WallParity false W)
    (e : K13.caller S.bare n = callerFrom depth S.field S.wall w s []) : ∃ V t, comparisonWalls S.field (callerIndex n).1 = some V ∧
      S10.WallParity false V ∧ S10.sideWindow V t = S10.sideWindow W s := by
  have h0 := S10.heightGap_pos
  set t : Side := if (callerIndex n).2.1 then Side.left else Side.right
  have hw : S10.selectedWall (comparisonWalls S.field) w = W := by unfold S10.selectedWall; rw [h]; rfl
  have e1 : (S10.selectedWall (comparisonWalls S.field) (callerIndex n).1).datum t / heightGap = W.datum s / heightGap := by
    have := congrArg (fun C : S11.UnroutedCaller => C.root.mean) e
    change _ = (S10.selectedWall (comparisonWalls S.field) w).datum s / heightGap at this
    rw [hw] at this
    exact this
  have e2 : S10.sideWindow (S10.selectedWall (comparisonWalls S.field) (callerIndex n).1) t = S10.sideWindow W s := by
    have := congrArg (fun C : S11.UnroutedCaller => C.root.domain) e
    change _ = S10.sideWindow (S10.selectedWall (comparisonWalls S.field) w) s at this
    rw [hw] at this
    exact this
  set V := S10.selectedWall (comparisonWalls S.field) (callerIndex n).1
  have hl : V.level % 2 = 1 := by
    have e3 := (div_left_inj' h0.ne').1 e1
    have hp : W.level % 2 = 1 := hp
    unfold S10.Wall.datum S10.sideHeight S10.integerHeight at e3
    have e4 : (V.level : ℝ) - W.level = 0 ∨ (V.level : ℝ) - W.level = 2 ∨ (V.level : ℝ) - W.level = -2 := by
      have key : ((V.level : ℝ) - W.level) * heightGap = (t.sign - s.sign) * heightGap ∨ ((V.level : ℝ) - W.level) * heightGap = (s.sign - t.sign) * heightGap := by
        first
          | (left; linarith)
          | (right; linarith)
      rcases key with key | key
      all_goals
        have key := mul_right_cancel₀ h0.ne' key
        rw [key]
        cases t <;> cases s <;> norm_num [Side.sign]
    rcases e4 with h | h | h
    · have : V.level - W.level = 0 := by exact_mod_cast h
      omega
    · have : V.level - W.level = 2 := by exact_mod_cast h
      omega
    · have : V.level - W.level = -2 := by exact_mod_cast h
      omega
  cases hV : comparisonWalls S.field (callerIndex n).1 with
  | none =>
    have : V = S10.defaultWall := by show S10.selectedWall _ _ = _; unfold S10.selectedWall; rw [hV]; rfl
    rw [this] at hl
    exact absurd hl (by decide)
  | some V' =>
    have : V = V' := by show S10.selectedWall _ _ = _; unfold S10.selectedWall; rw [hV]; rfl
    rw [this] at hl e2
    exact ⟨V', t, rfl, hl, e2⟩

/-! ### Reading and cell -/

/-- There is only one reading. -/
theorem pulls_unique {q : QuantumChart} {D : Window} (h : P223.Fits q D) {g : Fld D} {k k' : Fld dWin} (p : q.Pulls 0 g k) (p' : q.Pulls 0 g k') : k = k' := by
  refine P231.ext_offPole h.2 ?_ p.2 p'.2
  rw [P231.pulls_off h 0 le_rfl (by rw [P231.Q_nil]; exact p), P231.pulls_off h 0 le_rfl (by rw [P231.Q_nil]; exact p')]

/-- The disk at A reads the node N. -/
def ReadN (S : Scene) (τ : Tapes) (A : Adr) (N : HalfNode) : Prop := Read S τ A N.domain N.mean N.field

theorem ReadN.same {N N' : HalfNode} (h : ReadN S τ A N) (e : SameNode N N') : ReadN S τ A N' := by
  obtain ⟨D, m, T, p, v⟩ := N
  obtain ⟨D', m', T', p', v'⟩ := N'
  obtain ⟨h1, κ, h2, h3⟩ := e
  simp only at h1 h2 h3
  subst h1
  simp only at h2
  subst h2
  exact Read.shift h h3

theorem ReadN.region {N : HalfNode} (h : ReadN S τ A N) : points N.domain = region S τ A := Read.dom h

/-- **A disk which reads the domain of a caller is a cell.** -/
theorem cell_of_read (hm : K13.Met S.bare n) (h : ReadN S τ A (K13.caller S.bare n).node) : Cell S τ A n := by
  have hv : S11.ValidQuantumChart depth (oneBase S (chartAt S τ A)) 0 n := ⟨h.fits.1, h.fits.2, h.liou⟩
  refine ⟨hm, hv, ?_⟩
  have h1 := h.scalar
  exact pulls_unique h.fits (Classical.epsilon_spec (p := (chartAt S τ A).Pulls 0 (K13.caller S.bare n).node.field) ⟨_, h1⟩) h1

/-- The region of a cell. -/
theorem cell_region (h : Cell S τ A n) : points (K13.caller S.bare n).node.domain = region S τ A := by
  have f : P223.Fits (chartAt S τ A) (K13.caller S.bare n).node.domain := P231.fits_slot (cell_valid h)
  ext x
  rw [← f.mem_iff]
  change pt x ∈ (chartAt S τ A).embed '' Metric.ball 0 1 ↔ _
  rw [image_congr fun x hx => cell_embed h (Metric.ball_subset_closedBall hx)]
  rfl

/-- A disk which reads a node is a cell of every caller with this region. -/
theorem cell_of_same (hT : WallTree S.field S.wall) (h : Canon S.field S.wall w s a W) (hR : ReadN S τ A (swp S.field W s a))
    (hn : K13.Met S.bare n) (e : points (K13.caller S.bare n).node.domain = region S τ A) : Cell S τ A n := by
  obtain ⟨w', s', a', W', hC, e'⟩ := canon_of_met hn
  refine cell_of_read hn ?_
  rw [canon_node hC e'] at e ⊢
  exact hR.same (hT.same w s a W w' s' a' W' h hC (win_ext (hR.region.trans e.symm)))

/-- **One region, one name.** The least number with the domain and the kind of a node. -/
theorem named_of (hT : WallTree S.field S.wall) (h : Canon S.field S.wall w s a W) (hR : ReadN S τ A (swp S.field W s a))
    (hp : (giftAt S τ A).plus = true ↔ a = []) : ∃ n, Named S τ A n := by
  have h0 : ∃ n, K13.Met S.bare n ∧ ((K13.caller S.bare n).kind = 0 ↔ (giftAt S τ A).plus = true) ∧
      points (K13.caller S.bare n).node.domain = region S τ A := by
    obtain ⟨n, h1, h2⟩ := met_of_canon h
    refine ⟨n, h1, ?_, ?_⟩
    · rw [← h2.2.2.1, kind_zero_iff, hp]
    · rw [← h2.1, P231.caller_node h.wall]; exact hR.region
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec h0
  refine ⟨Nat.find h0, ?_, h2, fun m hm g1 g2 g3 => Nat.find_min h0 hm ⟨g1, g2, g3.trans h3⟩⟩
  exact cell_of_same hT h hR h1 h3

end CriticalFK.P1944
