import CriticalFK.P211Near
import CriticalFK.P211Fixed
import CriticalFK.P200Field

/-! P211: which cells of the sweep are inner sides of walls of the other parity. The property passes from a node
to its children by the shift of the lift, and from a child to the returns by the composition identities. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall

open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

/-- What is read from one auxiliary field. -/
structure Ctx (J : AuxiliaryField) : Prop where
  val : ∀ p, ValidSystem p (walls p J)
  nc : ∀ V W, Occurs (walls true J) V → Occurs (walls false J) W → NoCrossing V W
  lift : ∀ p W, Occurs (walls p J) W → IsRealLift J (liftAtWall J W)
  car : ∀ p W, Occurs (walls p J) W → ∀ s,
    pt '' (FF (sideNode J W s)).trace = sideCarpet (walls p J) W s \ {pole}
  nice : ∀ p W, Occurs (walls p J) W → ∀ s, IsJordanWindow (sideWindow W s) → ∀ a : List ℕ,
    (P212.run (baseMean W s) (sideNode J W s) a).present = true →
      (P212.run (baseMean W s) (sideNode J W s) a).active = true → Nice (P212.run (baseMean W s) (sideNode J W s) a)

/-- All cells of the full layer of the node are inner sides of walls. -/
def KE (S : WallSystem) (H : HalfNode) : Prop := ∀ n, CellIndex H.domain (FF H) n → EW S (cell H.domain (FF H) n)

/-- The cells of one sign are walls, the cells of the other sign are filled with walls. -/
def KV (S : WallSystem) (N : HalfNode) (τ : ℝ) : Prop := ∀ i, CellIndex N.domain (HL N) i →
  ((ch N i).mean = N.mean - τ → EW S (ch N i).domain) ∧ ((ch N i).mean = N.mean + τ → KE S (ch N i))

theorem index_congr {U : Window} {A B : Layer} (h : A.trace = B.trace) (n : ℕ) :
    CellIndex U A n ↔ CellIndex U B n := by unfold CellIndex rawCell; rw [h]

theorem cell_congr {U : Window} {A B : Layer} (h : A.trace = B.trace) (n : ℕ) :
    cell U A n = cell U B n := by unfold cell CellIndex rawCell; rw [h]

theorem ch_mean {N : HalfNode} (h : Two N) {i : ℕ} (hi : CellIndex N.domain (HL N) i) :
    (ch N i).mean = N.mean - 1 ∨ (ch N i).mean = N.mean + 1 := by
  have h0 := P202.heightGap_pos'
  have e : (ch N i).mean = (HL N).label i / heightGap := rfl
  rw [e]
  rcases h.A.lab i hi with h | h <;> rw [h]
  · left; field_simp
  · right; field_simp

/-- Two lifts of one field give the same full layer. -/
theorem same_layer {H H' : HalfNode} (hH : Nice H) (hH' : Nice H') (hd : H'.domain = H.domain)
    (hb : Bornology.IsBounded (points H.domain)) (hn : (points H.domain).Nonempty)
    (hc : IsPreconnected (points H.domain)) (hD : LQGMetric.ZBAdmissible H.domain) {T : PlaneField} {z : ℤ}
    (h1 : H.field = restrictField H.domain T)
    (h2 : H'.field = restrictField H'.domain (IGBlueprint.shift T ((z : ℝ) * commonPeriod))) :
    (FF H').trace = (FF H).trace := by
  have h0 := P202.heightGap_pos'
  have r1 := hH.read
  have r2 := hH'.read
  have i1 := hH.inv z
  obtain ⟨D, m, k, a, b⟩ := H
  obtain ⟨D', m', k', a', b'⟩ := H'
  dsimp only at hd h1 h2 hb hn hc hD r1 r2 i1
  subst hd
  have e : (z : ℝ) * commonPeriod = 4 * z * heightGap := by unfold commonPeriod; ring
  rw [Lib.N21_2.restrict_shift le_top, ← h1, e] at h2
  subst h2
  have h3 := reads_unique hb hn hc hD r1 r2
  have h4 : m' = m + 4 * z := by
    have : (m' - (m + 4 * z)) * heightGap = 0 := by rw [sub_mul, h3]; ring
    linarith [(mul_eq_zero.1 this).resolve_right h0.ne']
  subst h4
  exact Subset.antisymm (sub_of_hit fun n => (i1 n).1) (sub_of_hit fun n => (i1 n).2)

section
variable {J : AuxiliaryField} (C : Ctx J)
include C

/-- **A node which is the inner side of a wall is filled with walls.** -/
theorem island {p : Bool} {W : Wall} (hW : Occurs (walls p J) W) {H : HalfNode} (hH : Nice H)
    (hf : H.field = restrictField H.domain (liftAtWall J W)) (hb : Bornology.IsBounded (points H.domain))
    (hE : EW (walls true J) H.domain) : KE (walls true J) H := by
  obtain ⟨V, hV, q, he⟩ := hE
  have hS := C.val true
  have hVv := P202.valid_of hS hV
  have hd : sideWindow V q = H.domain := by
    apply TopologicalSpace.Opens.ext
    show points (sideWindow V q) = points H.domain
    rw [P209.points_sideWindow hVv, he]
    ext z; exact pt_mem
  have hbV : Bornology.IsBounded (points (sideWindow V q)) := by rw [hd]; exact hb
  have hJ := jordan_side hVv hbV
  have hN : Nice (sideNode J V q) := C.nice true V hV q hJ [] rfl rfl
  obtain ⟨z, hz⟩ := (P200.D6_1a_of.2.2.2.2.1 ⊤ (liftAtWall J W) (liftAtWall J V)).1
    ((C.lift p W hW).trans (C.lift true V hV).symm)
  have hpV := bounded_no_pole hVv hbV
  obtain ⟨hne, hcn⟩ := side_window_conn hVv hpV (t := q) Subset.rfl
  have hD := P202.admissible_of_dirichlet (P212.isDirichlet_of_jordan hJ)
  rw [hd] at hne hcn hD
  have ht := same_layer hH hN hd hb hne hcn hD (T := liftAtWall J W) (z := z) hf (by
    show restrictField _ (liftAtWall J V) = _
    rw [hz]; rfl)
  intro n hn
  have hA := C.car true V hV q
  have hA' : pt '' (FF H).trace = sideCarpet (walls true J) V q \ {pole} := by rw [← ht]; exact hA
  rw [← hd] at hn ⊢
  exact cell_ew hS hVv hbV hA' hn

omit C in
/-- From a node to its returns. -/
theorem to_return {S : WallSystem} {H : HalfNode} (hH : Nice H) (hK : KE S H) {i : ℕ}
    (hi : CellIndex H.domain (HL H) i) {c : ℝ} (hc : (ch H i).mean = c) (hne : H.mean ≠ c) :
    KV S (ch H i) (H.mean - c) := by
  intro l hl
  constructor
  · intro hm
    have hne' : (ch (ch H i) l).mean ≠ H.mean := fun h => hne (by rw [hc] at hm; linarith)
    obtain ⟨n, hn, e⟩ := term_cell hH.comp hH.kids hi hl hne'
    rw [e]; exact hK n hn
  · intro hm n hn
    have hm' : (ch (ch H i) l).mean = H.mean := by rw [hc] at hm; linarith
    obtain ⟨m, hm1, e⟩ := ret_cell hH.comp hH.kids hi hl hm' hn
    rw [e]; exact hK m hm1

/-- All children are filled with walls. -/
theorem kids_ke {p : Bool} {W : Wall} (hW : Occurs (walls p J) W) {N : HalfNode} (hN : Two N)
    (hf : N.field = restrictField N.domain (liftAtWall J W)) (hb : Bornology.IsBounded (points N.domain))
    {τ : ℝ} (hτ : τ = -1 ∨ τ = 1) (hK : KV (walls true J) N τ) {i : ℕ} (hi : CellIndex N.domain (HL N) i)
    (hn : Nice (ch N i)) : KE (walls true J) (ch N i) := by
  have hle : (ch N i).domain ≤ N.domain := P202.cell_le' _ _ _
  have hf' : (ch N i).field = restrictField (ch N i).domain (liftAtWall J W) := by
    show restrictField _ N.field = _
    rw [hf]
    exact Lib.N21_2.restrictField_trans hle le_top _
  have h1 := hK i hi
  have hm := ch_mean hN hi
  have : (ch N i).mean = N.mean - τ ∨ (ch N i).mean = N.mean + τ := by
    rcases hτ with rfl | rfl <;> rcases hm with h | h
    · right; rw [h]; ring
    · left; rw [h]; ring
    · left; exact h
    · right; exact h
  rcases this with h | h
  · exact island C hW hn hf' (hb.subset hle) (h1.1 h)
  · exact h1.2 h

/-- **The root.** -/
theorem root_kv {W : Wall} (hW : Occurs (walls false J) W) {s : Side} (hJ : IsJordanWindow (sideWindow W s))
    {P : Wall} {r : Side} (hP : EnclosingParent (walls true J) (W.side s) P r) {b : Bool}
    (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
      pt '' (asymmetricLayer (sideWindow W s) (baseMean W s) (sg b) (baseField J W s)).trace) :
    KV (walls true J) (sideNode J W s) (sg b) := by
  have hN : Nice (sideNode J W s) := C.nice false W hW s hJ [] rfl rfl
  have hWv := P202.valid_of (C.val false) hW
  have hcell : ∀ n, CellIndex (sideWindow W s) (AL (sideNode J W s) (sg b)) n →
      EW (walls true J) (cell (sideWindow W s) (AL (sideNode J W s) (sg b)) n) := fun n hn =>
    parent_cell (C.val false) (C.val true) hWv hJ.2 hP (fun V hV => C.nc V W hV hW) hA hn
  have hk : ∀ j, CellIndex (sideNode J W s).domain (HL (sideNode J W s)) j → Two (ch (sideNode J W s) j) :=
    fun j hj => (hN.kids j hj).1
  have hsg : sg b ≠ 0 := by cases b <;> norm_num [sg]
  intro i hi
  constructor
  · intro hm
    obtain ⟨n, hn, e⟩ := sel_low hN.sel hk hN.two hi (b := b) fun h => hsg (by linarith)
    rw [e]; exact hcell n hn
  · intro hm n hn
    obtain ⟨m, hm1, e⟩ := sel_high hN.sel hk hi hm hn
    rw [e]; exact hcell m hm1
end

/-- The full layer of the node is a part of the full layer of the root. -/
structure Under (R N : HalfNode) : Prop where
  sub : (FF N).trace ⊆ (FF R).trace
  up : ∀ n, CellIndex N.domain (FF N) n → ∃ m, CellIndex R.domain (FF R) m ∧
    cell N.domain (FF N) n = cell R.domain (FF R) m
  down : ∀ m, CellIndex R.domain (FF R) m → points (cell R.domain (FF R) m) ⊆ points N.domain →
    ∃ n, CellIndex N.domain (FF N) n ∧ cell R.domain (FF R) m = cell N.domain (FF N) n

theorem under_refl (R : HalfNode) : Under R R :=
  ⟨Subset.rfl, fun n h => ⟨n, h, rfl⟩, fun n h _ => ⟨n, h, rfl⟩⟩

theorem under_step {R N : HalfNode} (h : Under R N) (hN : Nice N) {j i : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hi : CellIndex (ch N j).domain (HL (ch N j)) i) (hm : (ch (ch N j) i).mean = N.mean) :
    Under R (ch (ch N j) i) where
  sub := (ret_sub_full hN.comp hj hi hm).trans h.sub
  up n hn := by
    obtain ⟨m, hm1, e⟩ := ret_cell hN.comp hN.kids hj hi hm hn
    obtain ⟨l, hl, e'⟩ := h.up m hm1
    exact ⟨l, hl, e.trans e'⟩
  down m hm1 hs := by
    have hK : points (ch (ch N j) i).domain ⊆ points N.domain :=
      Subset.trans (P202.cell_le' _ _ _) (P202.cell_le' _ _ _)
    obtain ⟨n, hn, e⟩ := h.down m hm1 (hs.trans hK)
    rw [e] at hs
    obtain ⟨l, hl, e'⟩ := in_ret hN.comp hN.kids hj hi hm hn hs
    exact ⟨l, hl, e.trans e'⟩

end CriticalFK.P211
