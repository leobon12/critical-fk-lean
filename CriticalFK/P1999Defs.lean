import CriticalFK.P1948Defs
import CriticalFK.P1589Tree
import CriticalFK.P526Root
import CriticalFK.P911Cap

/-! P1999: definitions for `P1948.Gap1`. A relabelling of the darts carries one flag sphere to another (`home`). Two callers are the SAME (`Same`)
if the relabelling carries flags, pieces and members of the one to those of the other; then all answers agree. `capView` is `P1768.diskView` of
`P1948.Psi`, read in any cap of the disk. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1999
open ST1 S03 I01 P1948 P526

section Home
variable {n : ℕ+} {p : Equiv.Perm (Dart n)} {M N : Decorated n}

theorem glue_move (h : Carries p M N) {a b : Flag n × Triangle} (hab : Relation.EqvGen (FlagGluing M.1.val) a b) :
    Relation.EqvGen (FlagGluing N.1.val) (moveFlag p a.1,a.2) (moveFlag p b.1,b.2) := by
  induction hab with
  | rel a b h1 =>
    obtain ⟨i, hi, rfl⟩ := h1
    exact .rel _ _ ⟨i, hi, by simp only [h.across]⟩
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The map of flag spheres. -/
def homeFun (h : Carries p M N) : FlagSphere M.1.val → FlagSphere N.1.val :=
  Quotient.map (fun a => (moveFlag p a.1,a.2)) (fun _ _ hab => glue_move h hab)

theorem homeFun_apply (h : Carries p M N) (t : Flag n) (q : Triangle) :
    homeFun h (flagInclusion M.1.val t q) = flagInclusion N.1.val (moveFlag p t) q := rfl

theorem homeFun_continuous (h : Carries p M N) : Continuous (homeFun h) := by
  have : Continuous fun a : Flag n × Triangle => (moveFlag p a.1,a.2) :=
    ((continuous_of_discreteTopology (f := moveFlag p)).comp continuous_fst).prodMk continuous_snd
  exact this.quotient_map' _

theorem move_back (t : Flag n) : moveFlag p.symm (moveFlag p t) = t := Prod.ext (p.symm_apply_apply t.1) rfl
theorem move_forth (t : Flag n) : moveFlag p (moveFlag p.symm t) = t := Prod.ext (p.apply_symm_apply t.1) rfl

/-- **A relabelling carries the sphere of flags.** -/
def home (h : Carries p M N) : FlagSphere M.1.val ≃ₜ FlagSphere N.1.val where
  toFun := homeFun h
  invFun := homeFun h.symm
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h a => exact congrArg (Quotient.mk _) (Prod.ext (move_back a.1) rfl)
  right_inv a := by
    induction a using Quotient.inductionOn with
    | h a => exact congrArg (Quotient.mk _) (Prod.ext (move_forth a.1) rfl)
  continuous_toFun := homeFun_continuous h
  continuous_invFun := homeFun_continuous h.symm

theorem home_apply (h : Carries p M N) (t : Flag n) (q : Triangle) :
    home h (flagInclusion M.1.val t q) = flagInclusion N.1.val (moveFlag p t) q := rfl

theorem carries_one (M : Decorated n) : Carries 1 M M := ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩

theorem home_one (M : Decorated n) (a : FlagSphere M.1.val) : home (carries_one M) a = a := by
  induction a using Quotient.inductionOn with
  | h a => rfl

/-- What a relabelling does to the sides of the triangles. -/
def sideOf (p : Equiv.Perm (Dart n)) (M N : Decorated n) : TutteSide M → TutteSide N
  | .inl t => .inl (moveFlag p t)
  | .inr q => .inr (triangleOf N (moveFlag p (triangleFlag M q)))
end Home

section Callers
variable {k : ℕ}

/-- **The same caller.** The relabelling p carries the flags of the disk, the pieces below it and the members of the pieces. -/
structure Same (x y : FiniteSample k) {p : Equiv.Perm (Dart (ST4.size k))} (h : Carries p (representative x.1.1) (representative y.1.1))
    (c : FanCaller (representative x.1.1)) (d : FanCaller (representative y.1.1)) : Prop where
  flags : ∀ t, moveFlag p t ∈ d.disk.flags ↔ t ∈ c.disk.flags
  blue : d.disk.blue = c.disk.blue
  cells : ∀ w, pieceCell y d w = home h '' pieceCell x c w
  members : ∀ w n, Member y d w n ↔ Member x c w n

/-- The children before they are put in order. -/
def rawChildren (x : FiniteSample k) (c : FanCaller (representative x.1.1)) : List (FanCaller (representative x.1.1)) :=
  (callerTrace x c).map (detachedCaller x c) ++ (terminalCaller x c).toList

/-- Below c, no caller has two equal children. So `P1948.Out` names one step. -/
def Once (x : FiniteSample k) (c : FanCaller (representative x.1.1)) : Prop :=
  ∀ a e, descendCaller x c a = some e → (rawChildren x e).Nodup
end Callers

section Cap
variable {p : ℕ} {D : Disk p}

/-- The fresh caller of a cap. -/
def capCaller (J : JoinedDisk p D) (s : Seeds) : FanCaller (representative J.sample.1) := freshCaller (J.sample,s) J.interior true

/-- The slot of its source. -/
def capSlot (J : JoinedDisk p D) (s : Seeds) : ℕ := ((cyclicSlot p (sourceSeed s J.interior.key)).map Fin.val).getD 0

/-- `I01.diskFreshTree`, read in the cap J. -/
def capTree (J : JoinedDisk p D) (s : Seeds) (P unit : ℝ) : S12.PrimaryInput := fun a =>
  match descendCaller (J.sample,s) (capCaller J s) a with
  | none => .inl ()
  | some c => .inr (callerNode (J.sample,s) c (Encodable.encode a) P unit)

/-- The tree with the labels of the first node counted from the source. -/
def capTurned (J : JoinedDisk p D) (s : Seeds) (P unit : ℝ) : S12.PrimaryInput :=
  Function.update (capTree J s P unit) [] ((capTree J s P unit []).map id (P1768.turnFrom (capSlot J s / p)))

theorem view_cap {J : JoinedDisk p D} (hJ : joinedDisk D = some J) (u : (ℕ → ℝ) × (ℕ → ℝ)) (P unit : ℝ) (s : Seeds) :
    P1768.diskView Psi u P unit D s = (capTurned J s P unit,reading (J.sample,s) (capCaller J s) u) := by
  have h1 : P1768.sourceSlot D s = capSlot J s := by unfold P1768.sourceSlot; rw [hJ]; rfl
  have h2 : diskFreshTree D s P unit = capTree J s P unit := by
    funext a
    unfold diskFreshTree capTree capCaller
    rw [hJ]
    dsimp only
    cases descendCaller (J.sample,s) (freshCaller (J.sample,s) J.interior true) a <;> rfl
  have h3 : Psi u (⟨p,D⟩,s) = reading (J.sample,s) (capCaller J s) u := by
    funext n
    unfold Psi
    dsimp only
    rw [hJ]; rfl
  unfold P1768.diskView
  dsimp only
  rw [h1, h2, h3]; rfl
end Cap
end CriticalFK.P1999
