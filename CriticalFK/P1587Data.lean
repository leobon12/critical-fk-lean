import CriticalFK.P1587Local
import CriticalFK.P1432Disk
import CriticalFK.P591Reading

/-! P1587: what the signature of a chart shows whose block is the disk of the caller a. It is a function of the
embedded input, and equal for callers with the same embedded trees. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1587
open I01

/-- Perimeter of the caller a. -/
def perimAt (v : SurfaceInput) (a : S12.Address) : ℝ := ((P598.nodeAt v a).map P598.perimOf).getD 0

/-- Entry mode of the caller a. -/
def modeAt (v : SurfaceInput) (a : S12.Address) : EntryMode := ((P598.nodeAt v a).map P598.modeOf).getD freshMode

/-- (S_b,I_b,G_b) of a block which is the disk of the caller a. -/
def diskEntry (v : SurfaceInput) (a : S12.Address) : EntryData :=
  ((fun i => if i = 0 then perimAt v a else 0,fun _ => stepWordPath 0 []),
    (fun i => if i = 0 then modeAt v a else freshMode),
    fun i => if i = 0 then P598.treeBelow a v.1 else S12.emptyPrimary)

/-- Limit of the refined piece r of such a block. -/
def diskPart (v : SurfaceInput) (a : S12.Address) (r : ℕ) : Set ST1.Sphere :=
  match refineCode r with
  | .inl (i,e) => if i = 0 then P598.core .marks v (P598.below' a e) else ∅
  | .inr (k,_,_) => if k = 0 then P598.core .marks v a else ∅

def diskPlaces (v : SurfaceInput) (a : S12.Address) : ℕ → ℕ → Bool := fun r => P591.placesOf (diskPart v a r)

/-- The signature of the disk of the caller a: the number is that of the colour of the disk. -/
def diskSignature (v : SurfaceInput) (a : S12.Address) : LocalSignature :=
  (diskNumber (P598.blueAt v a),diskEntry v a,diskPlaces v a)

theorem below_nil (a : S12.Address) : P598.below' a [] = a := by
  unfold P598.below'
  split_ifs with h
  · exact h.symm
  · exact List.append_nil a

theorem tree_nil {v : SurfaceInput} {a : S12.Address} {p : S12.PrimaryNode} (h : P598.nodeAt v a = some p) :
    P598.treeBelow a v.1 [] = .inr (Encodable.encode ([] : S12.Address),p.2) := by
  unfold P598.treeBelow
  rw [below_nil]
  unfold P598.nodeAt at h
  cases hv : v.1 a with
  | inl u => simp [hv] at h
  | inr q => simp only [hv, Option.some.injEq] at h; subst h; rfl

theorem fresh_mode {p : S12.PrimaryNode} (h : P598.sourceOf p ≠ 0) :
    P598.modeOf p = (true,P598.signOf p,freshMode.2.2) := by simp [P598.modeOf, h]

/-- Shared children have the same signature. -/
theorem signature_shared {K : Set ℂ} {U : Window} {v w : SurfaceInput} {a b : S12.Address}
    (hv : P1432.DiskAround K U v a) (hw : P1432.DiskAround K U w b) (h : P598.SameChild .marks v a w b)
    (hcol : P598.blueAt v a = P598.blueAt w b) : diskSignature v a = diskSignature w b := by
  obtain ⟨p,p',hp,hp',h1,h2,h3⟩ := h
  obtain ⟨-,-,q,hq,-,-,hs,-⟩ := hv
  obtain ⟨-,-,q',hq',-,-,hs',-⟩ := hw
  obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
  obtain rfl : p' = q' := Option.some.inj (hp'.symm.trans hq')
  have e1 : (P598.modeOf p).1 = true := by rw [fresh_mode hs]
  have e2 : (P598.modeOf p').1 = true := by rw [fresh_mode hs']
  rw [normalMode_fresh _ e1, normalMode_fresh _ e2] at h1
  rw [normalTree_fresh _ e1, normalTree_fresh _ e2] at h2
  have h4 := congrFun h2 []
  rw [tree_nil hp, tree_nil hp'] at h4
  have h5 : p.2 = p'.2 := by
    injection h4 with h4
    exact (Prod.mk.inj h4).2
  have h6 : P598.perimOf p = P598.perimOf p' := by simp only [P598.perimOf, P598.sideOf, h5]
  have h7 : P598.core .marks v a = P598.core .marks w b := by
    have := h3 []; rwa [below_nil, below_nil] at this
  refine Prod.ext (congrArg diskNumber hcol) (Prod.ext ?_ ?_)
  · simp only [diskSignature, diskEntry, perimAt, modeAt, hp, hp', Option.map_some, Option.getD_some, h1, h2, h6]
  · funext r
    change P591.placesOf _ = P591.placesOf _
    congr 1
    unfold diskPart
    cases refineCode r with
    | inl z => simp only [h3]
    | inr z => simp only [h7]

end CriticalFK.P1587
#print axioms CriticalFK.P1587.signature_shared
