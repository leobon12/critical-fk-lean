import CriticalFK.P659RingKeys

/-! P659: a total choice of coordinate transport over the countable finite-map data. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S48 ST1

def FanMatch (x : PalmSample) (c : P191.CutCode) (U : Bool → Seeds) : Prop :=
  ∃ (b : Bool) (m : S09.SourceLoop ⟨ST4.size x.1,x.2.1.1⟩)
    (e : TutteSide (representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2),
    CutDarts ⟨⟨ST4.size x.1,x.2.1.1⟩,m,b⟩ x.2.2 c e ∧
    ∀ side : Bool, 0<(codeDisk c side).1 → ∃ J, joinedDisk (codeDisk c side).2=some J ∧
      ∀ a c', capFan J (U side) a=some c' → 0<c'.disk.filling.1 →
        ∃ c₀, finiteCaller x (sideAddress side a)=some c₀ ∧
          (a≠[] → callerDirection x.2.1 c₀=callerDirection (seeded J (U side)) c') ∧
          SameCaller x.2.1 (seeded J (U side)) c₀ c' fun s s' =>
            ∃ d, e s=sideDart c side d ∧ J.darts s'=.inl (.inl d)

def GoodKeys (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k))
    (f : ThreeKeys → SeedKey) : Prop :=
  Function.Injective f ∧ f (none,(0,[],0))=(0,[],physicalLoopKey (representative M) t) ∧
  (t.2=false → ∀ (y : Sample (ST4.size k)), y.1=M → ∀ u : Seeds,
    FanMatch ⟨k,(y,u),t⟩ (readCode ⟨k,(y,u),t⟩) (fun s => groupSeeds f u (some s)))

theorem goodKeys_exists (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k))
    (t : Flag (ST4.size k)) : ∃ f, GoodKeys k M t f := by
  by_cases ht : t.2=false
  · let x : PalmSample := ⟨k,(⟨M,ST1.cornerMarks _⟩,fun _ => 0),t⟩
    obtain ⟨e,hcut,he⟩ := chosen_cut hr x ht
    obtain ⟨i,hi,h0⟩ := hcut.2.2.2.2.2.2.2
    have H := ringSides_of_cut e hcut.2.1 hcut.1 hcut.2.2.2.2.1
      hcut.2.2.2.2.2.1 hcut.2.2.2.2.2.2.1 h0
    refine ⟨H.keys,H.keys_injective,H.keys_central,?_⟩
    intro _ y hy u
    rcases y with ⟨N,marks⟩
    dsimp only at hy
    subst N
    refine ⟨false,(markedLoop x).loop,e,hcut,?_⟩
    intro s hp
    refine ⟨(H.data s hp).cap,H.data_cap s hp,?_⟩
    intro a c' hc' hpos
    apply side_fans (x:=⟨k,(⟨M,marks⟩,u),t⟩) he s (H.data s hp)
      (fun q => groupSeeds H.keys u (some s) q) ?_ a c' hc' hpos
    intro q v hv
    change u (H.keys (some s,q))=u v
    rw [H.keys_side s hp hv]
  · let L : Bool → ℕ → Option ℕ := fun _ _ => none
    let B : Bool → List ℕ → Option (List ℕ) := fun _ _ => none
    let g := partialKeys (physicalLoopKey (representative M) t) L B
    refine ⟨completeKeys g,?_,?_,fun h => (ht h).elim⟩
    · apply completeKeys_injective
      · apply partialKeys_injective <;> simp [L,B]
      · exact fun _ _ => partialKeys_channel _ _ _
    · apply completeKeys_some
      simp [g,partialKeys]

def keys (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k))
    (t : Flag (ST4.size k)) : ThreeKeys → SeedKey := (goodKeys_exists hr k M t).choose

theorem keys_good (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k))
    (t : Flag (ST4.size k)) : GoodKeys k M t (keys hr k M t) :=
  (goodKeys_exists hr k M t).choose_spec

def readTapes (hr : U3_ring) (x : PalmSample) : Bool → Seeds :=
  fun s => groupSeeds (keys hr x.1 x.2.1.1.1 x.2.2) x.2.1.2 (some s)

theorem readTapes_match (hr : U3_ring) (x : PalmSample) (ht : x.2.2.2=false) :
    FanMatch x (readCode x) (readTapes hr x) :=
  (keys_good hr x.1 x.2.1.1.1 x.2.2).2.2 ht x.2.1.1 rfl x.2.1.2

#print axioms readTapes_match
end CriticalFK.P659
