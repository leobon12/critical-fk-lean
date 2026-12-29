import CriticalFK.P659Descend
import CriticalFK.P659KeySpace

/-! P659: one capped side with its transported independent coordinates. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P656

structure SideData {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) where
  cap : JoinedDisk D.filling.1 D.filling.2
  exact : cap.Exact
  located : Located D
  injective : Function.Injective D.dart
  names : Equiv.Perm ℕ
  number : ∀ a, names (sideNumber (cap.interior.dart a))=sideNumber (D.dart a)
  loops : LoopMatch cap.interior D rfl

namespace SideData
variable {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (A : SideData D)

def inside : Set ℕ := Set.range fun a => sideNumber (A.cap.interior.dart a)
def births : List ℕ → Option (List ℕ) := birthMap A.names D.blue A.inside
def loopsMap : ℕ → Option ℕ := translatedLoop D A.cap
def relation (s : TutteSide M) (t : TutteSide (ST1.representative A.cap.sample.1)) : Prop :=
  ∃ a, D.dart a=s ∧ A.cap.interior.dart a=t

theorem births_injective {a b v} (ha : A.births a=some v) (hb : A.births b=some v) : a=b :=
  birthMap_injective A.names.injective _ _ ha hb

theorem loops_injective {i j v} (hi : A.loopsMap i=some v) (hj : A.loopsMap j=some v) : i=j :=
  translatedLoop_injective D A.cap A.loops hi hj

theorem relation_number {s t} (h : A.relation s t) : sideNumber t=A.names.symm (sideNumber s) := by
  obtain ⟨a,rfl,rfl⟩ := h
  simpa only [Equiv.symm_apply_apply] using congrArg A.names.symm (A.number a)

theorem relation_cross {s t} (h : A.relation s t) :
    (∃ u, s=.inl u) ↔ (∃ v, t=.inl v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact (A.located.cross a).symm.trans ((cap_located A.exact).cross a)

end SideData

namespace SideData
variable {k : ℕ} {x : FiniteSample k} {D : EmbeddedDisk (ST1.representative x.1.1)}
  (A : SideData D) (u : Seeds)
  (hu : ∀ q v, localKeys A.loopsMap A.births q=some v → u q=x.2 v)

def across (hu : ∀ q v, localKeys A.loopsMap A.births q=some v → u q=x.2 v) :
    Across x (seeded A.cap u) where
  rel := A.relation
  names := A.names.symm
  number := fun _ _ => A.relation_number
  coin := by
    rintro s t ⟨a,rfl,rfl⟩
    cases hs : D.dart a with
    | inl v =>
      obtain ⟨w,hw⟩ := (A.relation_cross ⟨a,rfl,rfl⟩).mp ⟨v,hs⟩
      have hl := translatedLoop_eq D A.cap A.loops hw hs
      have hkey : localKeys A.loopsMap A.births
          (0,[],physicalLoopKey (ST1.representative A.cap.sample.1) w)=
            some (0,[],physicalLoopKey (ST1.representative x.1.1) v) := by
        simp [localKeys,SideData.loopsMap,hl]
      simp only [hs,hw,sideCoin,physicalDirection,loopSign,seeded]
      simp only [hu _ _ hkey]
      rfl
    | inr q =>
      cases ht : A.cap.interior.dart a with
      | inl v =>
        obtain ⟨w,hw⟩ := (A.relation_cross ⟨a,rfl,rfl⟩).mpr ⟨v,ht⟩
        rw [hs] at hw
        cases hw
      | inr r => rfl

theorem marked : Marked (A.across u hu) (!D.blue) := by
  constructor
  intro E F h hblue hp
  have hper := congrArg Sigma.fst h.choose
  have hbound : E.boundary=F.boundary.map A.names := by
    have he := h.boundary (A.across u hu).number
    change F.boundary=E.boundary.map A.names.symm at he
    rw [he,List.map_map]
    simp
  have hins : ∀ i∈F.boundary, i∈A.inside := by
    intro i hi
    obtain ⟨j,hj,a,ha,rfl⟩ := (boundary_mem F).mp hi
    obtain ⟨hfill,hrel⟩ := h
    rcases E with ⟨EF,ed,et,eb⟩
    rcases F with ⟨FF,fd,ft,fb⟩
    dsimp only at hfill hrel a ⊢
    subst FF
    obtain ⟨b,hb,hb'⟩ := hrel a
    exact ⟨b,congrArg sideNumber hb'⟩
  have hcol : (if E.blue then 1 else 0)=turnColor D.blue (if F.blue then 1 else 0) := by
    cases hd : D.blue <;> cases he : E.blue <;> simp_all [turnColor]
  have hb : A.births F.key=some E.key :=
    birthMap_key F E A.names D.blue A.inside (by omega) hp hbound hcol hins
  constructor
  · symm
    apply hu
    simp [localKeys,hb]
  · intro j
    symm
    apply hu
    simp [localKeys,hb]

end SideData
#print axioms SideData.marked
end CriticalFK.P659
