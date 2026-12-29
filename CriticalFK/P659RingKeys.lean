import CriticalFK.P659Chosen

/-! P659: disjoint seed coordinates for both fillings and the surrounding ring. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S48

namespace RingSides
variable {n : ℕ+} {M : ST1.Decorated n} {c : P191.CutCode}
  {e : TutteSide M ≃ RingDart c.2.2.1 c.2.2.2} {t : ST1.Flag n} (H : RingSides e t)

def data (s : Bool) (hp : 0<(codeDisk c s).1) : SideData (ringDisk e t s) :=
  (H.caps s hp).choose

theorem data_cap (s : Bool) (hp : 0<(codeDisk c s).1) :
    joinedDisk (codeDisk c s).2=some (H.data s hp).cap := (H.caps s hp).choose_spec

def loopMap (s : Bool) : ℕ → Option ℕ :=
  if hp : 0<(codeDisk c s).1 then (H.data s hp).loopsMap else fun _ => none
def birthMap (s : Bool) : List ℕ → Option (List ℕ) :=
  if hp : 0<(codeDisk c s).1 then (H.data s hp).births else fun _ => none

theorem loop_injective (s : Bool) (i j v : ℕ)
    (hi : H.loopMap s i=some v) (hj : H.loopMap s j=some v) : i=j := by
  have hp : 0<(codeDisk c s).1 := by by_contra hp; simp [loopMap,hp] at hi
  simp only [loopMap,dif_pos hp] at hi hj
  exact SideData.loops_injective _ hi hj

theorem birth_injective (s : Bool) (a b v : List ℕ)
    (ha : H.birthMap s a=some v) (hb : H.birthMap s b=some v) : a=b := by
  have hp : 0<(codeDisk c s).1 := by by_contra hp; simp [birthMap,hp] at ha
  simp only [birthMap,dif_pos hp] at ha hb
  exact SideData.births_injective _ ha hb

theorem disjoint_darts (a : DiskDart (codeDisk c false).2)
    (b : DiskDart (codeDisk c true).2) :
    (ringDisk e t false).dart a≠(ringDisk e t true).dart b := by
  intro he
  have hh := congrArg e he
  simp [ringDisk,sideDart] at hh

theorem loop_separate (i j v : ℕ)
    (hi : H.loopMap false i=some v) (hj : H.loopMap true j=some v) : False := by
  have hp : 0<(codeDisk c false).1 := by by_contra hp; simp [loopMap,hp] at hi
  have hq : 0<(codeDisk c true).1 := by by_contra hq; simp [loopMap,hq] at hj
  simp only [loopMap,dif_pos hp] at hi
  simp only [loopMap,dif_pos hq] at hj
  obtain ⟨a,w,u,hw,hi,hu,he⟩ := translatedLoop_some hi
  obtain ⟨b,w',u',hw',hj,hu',he'⟩ := translatedLoop_some hj
  obtain ⟨a',ha'⟩ := H.inside false a u u' hu (he.trans he'.symm)
  exact disjoint_darts a' b (ha'.trans hu'.symm)

theorem birth_separate (a b v : List ℕ)
    (ha : H.birthMap false a=some v) (hb : H.birthMap true b=some v) : False := by
  have hp : 0<(codeDisk c false).1 := by by_contra hp; simp [birthMap,hp] at ha
  have hq : 0<(codeDisk c true).1 := by by_contra hq; simp [birthMap,hq] at hb
  simp only [birthMap,dif_pos hp] at ha
  simp only [birthMap,dif_pos hq] at hb
  apply birthMap_separate (φ:=(H.data false hp).names) (ψ:=(H.data true hq).names) ?_ ha hb
  rintro i ⟨d,rfl⟩ j ⟨d',rfl⟩ he
  rw [(H.data false hp).number,(H.data true hq).number] at he
  exact disjoint_darts d d' (P656.sideNumber_injective he)

theorem loop_central (s : Bool) (i : ℕ) : H.loopMap s i≠some (physicalLoopKey M t) := by
  intro hi
  have hp : 0<(codeDisk c s).1 := by by_contra hp; simp [loopMap,hp] at hi
  simp only [loopMap,dif_pos hp] at hi
  obtain ⟨a,w,u,hw,hi,hu,he⟩ := translatedLoop_some hi
  exact H.central s a u hu he

def keys : ThreeKeys → SeedKey :=
  completeKeys (partialKeys (physicalLoopKey M t) H.loopMap H.birthMap)

theorem keys_injective : Function.Injective H.keys :=
  completeKeys_injective
    (partialKeys_injective _ _ _ H.loop_injective H.birth_injective H.loop_separate H.birth_separate H.loop_central)
    (fun _ _ => partialKeys_channel _ _ _)

theorem keys_central : H.keys (none,(0,[],0))=(0,[],physicalLoopKey M t) := by
  apply completeKeys_some
  simp [partialKeys]

theorem keys_side (s : Bool) (hp : 0<(codeDisk c s).1) {q v : SeedKey}
    (h : localKeys (H.data s hp).loopsMap (H.data s hp).births q=some v) :
    H.keys (some s,q)=v := by
  apply completeKeys_some
  simpa only [partialKeys,loopMap,birthMap,dif_pos hp] using h

end RingSides

#print axioms RingSides.keys_injective
end CriticalFK.P659
