import CriticalFK.P1963Draw
import CriticalFK.P1963Push

/-! P1963, part 12 (no measures): **from the reader to `P1942.ReadsAt`** (`reads_of`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S08 S10 S11 P223 P1942 P705
open ST3 (Loop)

/-- k is the field T, seen in the chart e. -/
def Shows (e : SphereClosureMap) {D : Window} (T : Fld D) (k : Fld dWin) : Prop :=
  restrictField (offPole (qOf e)) k = chg 0 (offPole (qOf e)) (qOf e).coord T

theorem node_of {J : AuxiliaryField} {n : ℕ} {W : S10.Wall} (hW : comparisonWalls J n = some W) (e : SphereClosureMap) {k : ℕ} {t : Side}
    (hk : callerIndex k = (n,decide (t = .left),[])) :
    (K13.caller (K13.withBase (J,0,n,fun _ => ⟨(0,0,0),e⟩)) k).node =
      rootNode (sideWindow W t) (W.datum t / heightGap) (restrictField (sideWindow W t) (liftAtWall J W)) := by
  change (callerFrom K13.depth J n (callerIndex k).1 (if (callerIndex k).2.1 then Side.left else Side.right) (callerIndex k).2.2).node = _
  rw [hk]
  have b1 : (callerFrom K13.depth J n n (if decide (t = .left) then Side.left else Side.right) []).node =
      rootNode (sideWindow (selectedWall (comparisonWalls J) n) (if decide (t = .left) then Side.left else Side.right))
        ((selectedWall (comparisonWalls J) n).datum (if decide (t = .left) then Side.left else Side.right) / heightGap)
        (restrictField _ (liftAtWall J (selectedWall (comparisonWalls J) n))) := rfl
  refine b1.trans ?_
  rw [show selectedWall (comparisonWalls J) n = W by simp [selectedWall, hW], show (if decide (t = .left) then Side.left else Side.right) = t by cases t <;> rfl]

variable {Lf : LiftFamily} {L : Loop} {c : Bool} {J : AuxiliaryField} {e : Bool → SphereClosureMap} {v : Bool × (Bool → Fld dWin)}

theorem reads_of (h : Seen Lf (L,c) J) (hs : L.IsSimple) (hp : pole ∉ L.trace) (he : SideCharts L c e) (hc : v.1 = (rdr Lf (L,c) J).1)
    (hv : ∀ b, (∀ z, NoPointPart (v.2 b) z) ∧ ∃ T : Fld (sideWin L (xor c b)), Shows (e b) T (v.2 b) ∧
      ∀ F, (L,xor c b) ∈ Adm F → restrictField (P202.fb F) T = (rdr Lf (L,c) J).2 b F) : ReadsAt J L e v := by
  obtain ⟨hg, hL, W, hW, rfl, hb⟩ := h
  have hcw := central_of hg hW
  have vW := ((hg.valid false).1 W hW).1
  rw [rdr_eq hg hL hW c] at hc hv
  have R := fun b => roots_of hg hL hW hb (e b) b
  have N := fun b => node_of hcw (e b) (R b).2
  have wd : ∀ b, sideWindow W (sideOf W (xor c b)) = sideWin W.loop (xor c b) := fun b => window_sideOf vW hp _
  refine ⟨⟨W, hcw, ((hg.valid false).1 W hW).2.1, rfl⟩, fun b => (R b).1, fun b => ?_, ?_, fun b => ?_⟩
  · change points (K13.caller (K13.withBase (J,0,central J W.loop,fun _ => ⟨(0,0,0),e b⟩)) (rootAt J W.loop (e b) b)).node.domain = _
    rw [N b]
    change points (sideWindow W (sideOf W (xor c b))) = _
    rw [P209.points_sideWindow vW, side_sideOf vW hp]
    obtain ⟨-, M, φ, -, -, -, h1, h2⟩ := he b
    rw [← h1]
    congr 1
    exact image_congr fun z hz => (h2 z hz).symm
  · rw [hc, K13.side_eq, (R false).2]
    show coinOf W c = decide (sideOf W (xor c false) = .left)
    rw [Bool.xor_false]; rfl
  · obtain ⟨hn, T, hT, hF⟩ := hv b
    have tm := side_tame he hs hp b
    set d := W.datum (sideOf W (xor c b))
    have eT : T = restrictField (sideWin W.loop (xor c b)) (shift (liftAtWall J W) (-d)) := by
      refine ext_fb fun F hFD => ?_
      have ha : (W.loop,xor c b) ∈ Adm F := (adm_iff hs hp _).2 hFD
      rw [hF F ha, P02.restrictField_restrict (adm_le hs hp ha) le_top, P54.restrict_shift le_top]
      show (if _ then _ else _) = _
      exact ite_eq_left ha
    have p1 : (qOf (e b)).Pulls 0 T (v.2 b) := pulls_of tm.fits hT hn
    rw [eT] at p1
    have p2 := P1945.pulls_shift (c := d) (g' := liftAtWall J W) tm.fits p1 (by
      rw [P54.restrict_shift le_top]
      refine DFunLike.ext _ _ fun φ => ?_
      rw [P02.shift_apply, P02.shift_apply]; ring)
    have m1 : (K13.caller (sliceOf J W.loop (e b)) (rootAt J W.loop (e b) b)).node.mean * heightGap = d := by
      change (K13.caller (K13.withBase (J,0,central J W.loop,fun _ => ⟨(0,0,0),e b⟩)) (rootAt J W.loop (e b) b)).node.mean * _ = _
      rw [N b]
      exact div_mul_cancel₀ _ S10.heightGap_pos.ne'
    rw [m1]
    change (qOf (e b)).pull 0 (K13.caller (K13.withBase (J,0,central J W.loop,fun _ => ⟨(0,0,0),e b⟩)) (rootAt J W.loop (e b) b)).node.field = _
    rw [N b]
    change (qOf (e b)).pull 0 (restrictField (sideWindow W (sideOf W (xor c b))) (liftAtWall J W)) = _
    rw [wd b]
    exact P1945.pull_eq tm.fits p2

end CriticalFK.P1963
