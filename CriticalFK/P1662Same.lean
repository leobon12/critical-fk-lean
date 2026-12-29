import CriticalFK.P1662Hit

/-! P1662: a hit does not read the source number of the root. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1662
open I01 S03 S08 S48 P656 P657 P659 F14

variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {K : List ℕ} {v v' : Seeds}

/-- Two tapes on one map with the same loop coins. -/
def sameScene (h : ∀ i, v (0,[],i) = v' (0,[],i)) : Across (k := k) (l := k) (y,v) (y,v') where
  rel := Eq
  names := Equiv.refl ℕ
  number := fun _ _ h => by rw [h]; rfl
  coin := by
    rintro s _ rfl
    cases s with
    | inl t =>
      simp only [sideCoin,physicalDirection,loopSign,h]
      rfl
    | inr t => rfl

theorem same_key {h : ∀ i, v (0,[],i) = v' (0,[],i)} {E F : EmbeddedDisk (ST1.representative y.1)}
    (hEF : DiskRel (sameScene (y := y) h).rel E F) (hb : F.blue = (false ^^ E.blue)) (hE : 0 < E.filling.1) : F.key = E.key := by
  have h1 : F.boundary = E.boundary := by
    have := hEF.boundary (φ := id) (fun a b h => by rw [show a = b from h]; rfl)
    simpa using this
  have h2 : F.filling.1 = E.filling.1 := (congrArg Sigma.fst hEF.choose).symm
  have h3 : F.blue = E.blue := by simpa using hb
  simp only [EmbeddedDisk.key,h1,h3,h2,hE.ne',ite_false]

theorem hit_agree (hK : K ≠ []) (hd : DenseSeeds v) (hd' : DenseSeeds v') (h : ∀ q : SeedKey, q.2.1 ≠ K → v q = v' q)
    (ht : ∀ j, targetSeed v K j = targetSeed v' K j) {c : FanCaller (ST1.representative y.1)}
    (hv : CallerValid (k := k) (x := (y,v)) c) (hv' : CallerValid (k := k) (x := (y,v')) c) (hl : Located c.disk)
    (hc : c.disk.key = K) (hp : c.poolKey = K) (hf : c.fresh = false) (hne : c.eligible ≠ [])
    (hs : ∀ t ∈ c.eligible, t ∈ c.originalRim) {M A} {a : List ℕ} (hh : Hit (k := k) M A (y,v) c a) : Hit (k := k) M A (y,v') c a := by
  have hat (j : ℕ) : c.targetAt (k := k) (y,v) j = c.targetAt (k := k) (y,v') j := by
    unfold FanCaller.targetAt
    simp only [hp,ht]
  have hent (m : ℕ) : entry (k := k) (y,v) c m = (entry (k := k) (y,v') c m).map id := by
    unfold entry
    simp only [hat,Option.map_id,id]
  have h0 (i : ℕ) : v (0,[],i) = v' (0,[],i) := h _ (Ne.symm hK)
  refine hit_transfer (φ := id) ⟨hd,hd',hv,hv',hl,hl,hne,hne,hs,hs,sameScene h0,false,fun _ => rfl,⟨rfl,fun _ => rfl⟩,
    by simp,rfl,rfl,by simp,hent,fun h1 => absurd h1 (by simp [hf]),fun E F hEF hb hE hk => ?_⟩ hh
  rw [same_key hEF hb hE]
  rw [hc] at hk
  exact ⟨h _ hk,fun j => h _ hk⟩

end CriticalFK.P1662
