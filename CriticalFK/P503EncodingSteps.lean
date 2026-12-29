import CriticalFK.P503Represents

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open S03 I01 F14

def TapeMatches (coins : ℕ → Bool) (s : List Side) : Prop :=
  ∀ i : Fin s.length, s[i] = if coins i then .right else .left

theorem tape_append (coins : ℕ → Bool) (s t : List Side)
    (hs : TapeMatches coins s) (ht : TapeMatches (fun n => coins (n+s.length)) t) :
    TapeMatches coins (s++t) := by
  intro i
  change (s++t)[i.val] = if coins i.val then .right else .left
  have hi := i.isLt
  simp only [List.length_append] at hi
  simp only [List.getElem_append]
  by_cases h : i.val < s.length
  · simp only [h,↓reduceDIte]
    exact hs ⟨i.val,h⟩
  · simp only [h,↓reduceDIte]
    have hh := ht ⟨i.val-s.length,by omega⟩
    change t[i.val-s.length] = if coins (i.val-s.length+s.length) then .right else .left at hh
    simpa only [show i.val-s.length+s.length = i.val by omega] using hh

theorem tape_cons (coins : ℕ → Bool) (s : Side) (t : List Side)
    (hs : s = if coins 0 then .right else .left)
    (ht : TapeMatches (fun n => coins (n+1)) t) : TapeMatches coins (s::t) := by
  rintro ⟨n,hn⟩
  change (s::t)[n] = if coins n then .right else .left
  cases n with
  | zero => exact hs
  | succ n =>
    exact ht ⟨n,by simp only [List.length_cons] at hn; omega⟩

theorem represents_bridge {p q : ℕ} {D D' : Disk p} {E : Disk q}
    {T : Disk (p+q+2)} {a b : DiskCode}
    (ha : Represents a ⟨p,D'⟩) (hb : Represents b ⟨q,E⟩)
    (hr : IsReroot D D' (if p ≤ q then 0 else p-1)) (hT : BridgeAssembly D E T) :
    Represents (.bridge a b) ⟨p+q+2,T⟩ := by
  have hp : a.perimeter = p := represents_perimeter ha
  have hq : b.perimeter = q := represents_perimeter hb
  subst p; subst q
  exact ⟨D,D',E,hr,ha,hb,rfl,hT⟩

theorem represents_ring {l q p : ℕ} {D : Disk l} {E E' : Disk q}
    {T : Disk p} {a b : DiskCode} {side : Side} {runs : List ℕ}
    (ha : Represents a ⟨l,D⟩) (hb : Represents b ⟨q,E'⟩)
    (hr : IsReroot E E' (ringRoot side runs.length q))
    (hT : FaceAssembly side runs D E T) : Represents (.ring p side runs a b) ⟨p,T⟩ := by
  have hl : a.perimeter = l := represents_perimeter ha
  have hq : b.perimeter = q := represents_perimeter hb
  subst l; subst q
  exact ⟨D,E,E',hr,ha,hb,rfl,hT⟩

theorem encodes_bridge {p q : ℕ} {D D' : Disk p} {E : Disk q}
    {T : Disk (p+q+2)} {a b : DiskCode} {coins : ℕ → Bool}
    (ha : Encodes D' coins a)
    (hb : Encodes E (fun n => coins (n+(S19.ringSides a).length)) b)
    (hr : IsReroot D D' (if p ≤ q then 0 else p-1)) (hT : BridgeAssembly D E T) :
    Encodes T coins (.bridge a b) :=
  ⟨⟨ha.1,hb.1⟩,represents_bridge ha.2.1 hb.2.1 hr hT,
    tape_append coins _ _ ha.2.2 hb.2.2⟩

theorem encodes_ring {l q p : ℕ} {D : Disk l} {E E' : Disk q}
    {T : Disk p} {a b : DiskCode} {side : Side} {runs : List ℕ} {coins : ℕ → Bool}
    (hp : 0 < p) (hs : side = if coins 0 then .right else .left)
    (ha : Encodes D (fun n => coins (n+1)) a)
    (hb : Encodes E' (fun n => coins (n+(S19.ringSides a).length+1)) b)
    (hr : IsReroot E E' (ringRoot side runs.length q))
    (hT : FaceAssembly side runs D E T) : Encodes T coins (.ring p side runs a b) := by
  have hl : a.perimeter = l := represents_perimeter ha.2.1
  have hq : b.perimeter = q := represents_perimeter hb.2.1
  refine ⟨⟨hp,hT.1,hl.trans hT.2.1.symm,?_,ha.1,hb.1⟩,
    represents_ring ha.2.1 hb.2.1 hr hT,?_⟩
  · rw [hq]; exact hT.2.2.1
  · exact tape_cons coins _ _ hs (tape_append (fun n => coins (n+1)) _ _ ha.2.2 hb.2.2)

end CriticalFK.P503
