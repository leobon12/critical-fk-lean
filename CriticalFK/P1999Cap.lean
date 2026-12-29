import CriticalFK.P1999Outline
import CriticalFK.P1999Carry
import CriticalFK.P1999Twin
import CriticalFK.P1589Entry
import CriticalFK.P1340Root

/-! P1999: two caps of one disk. The seeds of the one are those of the other under an injective change of the keys, and the fresh
callers of the caps are the same. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open ST1 S03 S08 S48 I01 P526 P656 P659 P1948 P1589 P490 P955 P1193

section Loop
variable {n : ℕ} {D : Disk n} {J : JoinedDisk n D}

theorem cap_apart (hJ : J.Exact) {a : DiskDart D} {t} (ha : J.interior.dart a = .inl t) :
    physicalLoopKey (representative J.sample.1) t ≠ physicalLoopKey (representative J.sample.1) J.anchor := by
  intro he
  obtain ⟨b, hb⟩ := P1118.exact_whole (P1118.located_exact (cap_located (D := ⟨n, D⟩) hJ)) ha he
  obtain ⟨-, -, -, -, i, -, hi⟩ := hJ
  have : J.darts (J.interior.dart b) = .inl (.inl b) := J.darts.apply_symm_apply _
  rw [hb, hi] at this
  cases this

/-- A triangle flag behind a slot of the rim lies on the loop of the anchor (after `P1589.cap_outer`). -/
theorem slot_around (h : J.Exact) {a : DiskDart D} (hs : P490.Slot D a) :
    ∃ q, J.interior.dart a = .inr q ∧ physicalLoopKey (representative J.sample.1) (triangleFlag _ q) =
      physicalLoopKey (representative J.sample.1) J.anchor := by
  let J' : JoinedDisk (⟨n, D⟩ : S08.Filling).1 (⟨n, D⟩ : S08.Filling).2 := J
  have hl := cap_located (D := ⟨n, D⟩) (J := J') h
  have htri : ∃ q, J.interior.dart a = .inr q := by
    cases hd : J.interior.dart a with
    | inl t => exact (hs.uncrossed ((hl.cross a).2 ⟨t, hd⟩)).elim
    | inr q => exact ⟨q, rfl⟩
  obtain ⟨q, hq⟩ := htri
  have hr : Ring J' (triangleFlag _ q) := by
    have hx : J.darts (J.interior.dart a) = .inl (.inl a) := J.darts.apply_symm_apply _
    rcases darts_next (J := J') h hx with ⟨i, -, h2⟩ | ⟨h1, -⟩
    · refine ⟨(i, true), ?_⟩
      rw [← h2, hq]
      rfl
    · exact (h1 hs).elim
  exact ⟨q, hq, ring_ind (J := J') h (Q := fun t => physicalLoopKey (representative J.sample.1) t =
      physicalLoopKey (representative J.sample.1) J.anchor) rfl
    (fun t _ ht => (physicalLoopKey_eq _ _ _ (P70.link_component _ t)).trans ht)
    (fun t _ ht => (physicalLoopKey_eq _ _ _ (P70.seam_component _ t)).trans ht) hr⟩

/-- The loop around the interior is the loop of the anchor. -/
theorem cap_around (h : J.Exact) (hn : 0 < n) :
    physicalLoopKey (representative J.sample.1) J.interior.outerFlag = physicalLoopKey (representative J.sample.1) J.anchor := by
  obtain ⟨a, ha⟩ := P490.bd_exists D hn 0
  obtain ⟨q, hq, h1⟩ := slot_around h ⟨0, ha⟩
  rw [← h1]
  unfold EmbeddedDisk.outerFlag
  have : boundaryDart J.interior.filling.2 0 = some a := ha
  rw [this]
  dsimp only
  rw [hq]
end Loop

section Keys
/-- An injective change of keys: the given partial one, the loop of the cap, and unused keys for the rest. -/
def keyMap (L : ℕ → Option ℕ) (B : List ℕ → Option (List ℕ)) (κ κ' : ℕ) (q : SeedKey) : SeedKey :=
  match localKeys L B q with
  | some v => v
  | none => if q = (0,[],κ) then (0,[],κ') else (3,[Encodable.encode q],0)

variable {L : ℕ → Option ℕ} {B : List ℕ → Option (List ℕ)} {κ κ' : ℕ}

theorem keyMap_some {q v} (h : localKeys L B q = some v) : keyMap L B κ κ' q = v := by simp [keyMap, h]

theorem keyMap_cap (h : L κ = none) : keyMap L B κ κ' (0,[],κ) = (0,[],κ') := by simp [keyMap, localKeys, h]

theorem keyMap_injective (hL : ∀ i j v, L i = some v → L j = some v → i = j) (hB : ∀ a b v, B a = some v → B b = some v → a = b)
    (hκ : ∀ i, L i ≠ some κ') : Function.Injective (keyMap L B κ κ') := by
  have tag : ∀ {q v}, localKeys L B q = some v → v ≠ (0,[],κ') ∧ v.1 ≠ 3 := by
    intro q v h
    rcases localKeys_cases h with ⟨i, j, -, rfl, hl⟩ | ⟨c, a, b, j, hc, -, rfl, -⟩
    · exact ⟨fun h => hκ i (by rw [hl]; exact congrArg (fun q : SeedKey => some q.2.2) h), fun h => absurd (show (0 : Fin 6) = 3 from h) (by decide)⟩
    · rcases hc with rfl | rfl
      · exact ⟨fun h => absurd (congrArg Prod.fst h) (by norm_num), by norm_num⟩
      · exact ⟨fun h => absurd (congrArg Prod.fst h) (by norm_num), by norm_num⟩
  intro a b hab
  unfold keyMap at hab
  cases ha : localKeys L B a with
  | some v =>
    cases hb : localKeys L B b with
    | some w =>
      rw [ha, hb] at hab
      dsimp only at hab
      exact localKeys_injective hL hB ha (hab ▸ hb)
    | none =>
      rw [ha, hb] at hab
      dsimp only at hab
      split_ifs at hab
      · exact absurd hab (tag ha).1
      · exact absurd (congrArg Prod.fst hab) (tag ha).2
  | none =>
    cases hb : localKeys L B b with
    | some w =>
      rw [ha, hb] at hab
      dsimp only at hab
      split_ifs at hab
      · exact absurd hab.symm (tag hb).1
      · exact absurd (congrArg Prod.fst hab.symm) (tag hb).2
    | none =>
      rw [ha, hb] at hab
      dsimp only at hab
      split_ifs at hab with h1 h2 h2
      · rw [h1, h2]
      · exact absurd (congrArg Prod.fst hab) (by change ¬ (0 : Fin 6) = 3; decide)
      · exact absurd (congrArg Prod.fst hab) (by change ¬ (3 : Fin 6) = 0; decide)
      · have := congrArg (fun q : SeedKey => q.2.1) hab
        simpa using this
end Keys

/-- Equal trees, with the first node read from the source. -/
theorem turned_eq {p : ℕ} {D E : Disk p} {J : JoinedDisk p D} {K : JoinedDisk p E} {s s' : Seeds} {P unit : ℝ}
    (h0 : capSlot J s = capSlot K s') (h : ∀ a b, (descendCaller (J.sample,s) (capCaller J s) a).map (fun e => callerNode (J.sample,s) e b P unit) =
      (descendCaller (K.sample,s') (capCaller K s') a).map (fun e => callerNode (K.sample,s') e b P unit)) :
    capTurned J s P unit = capTurned K s' P unit := by
  have h1 : capTree J s P unit = capTree K s' P unit := by
    funext a
    have := h a (Encodable.encode a)
    unfold capTree
    cases h2 : descendCaller (J.sample,s) (capCaller J s) a <;> cases h3 : descendCaller (K.sample,s') (capCaller K s') a <;>
      rw [h2, h3] at this
    · cases this
    · cases this
    · exact congrArg Sum.inr (Option.some.inj this)
  unfold capTurned
  rw [h1, h0]

theorem capStep_of : CapStep := by
  intro p hp E n x y a b e e'
  dsimp only
  intro hJ hK
  set J : JoinedDisk p E := ⟨n,x,a,e⟩ with eJ
  set K : JoinedDisk p E := ⟨n,y,b,e'⟩ with eK
  -- the relabelling
  obtain ⟨π, hC, hπ⟩ : ∃ π, Carries π (representative x.1) (representative y.1) ∧ ∀ z, sideOf π _ _ z = e'.symm (e z) := by
    obtain ⟨a0, a1, a2, a3, i, hi, a4⟩ := hJ
    obtain ⟨b0, b1, b2, b3, i', hi', b4⟩ := hK
    have g : P84.Iso _ _ (P84.linkSide (representative x.1)) (ringFlip E pointDisk) (ringNext (capWord p) E pointDisk)
      (ringCrossed E pointDisk) e := ⟨a1, a2, a3⟩
    have g' : P84.Iso _ _ (P84.linkSide (representative y.1)) (ringFlip E pointDisk) (ringNext (capWord p) E pointDisk)
      (ringCrossed E pointDisk) e' := ⟨b1, b2, b3⟩
    have hT : P1613.TIso (representative x.1) (representative y.1) (e.trans e'.symm) := g.trans g'.symm
    have hii : i = i' := Fin.ext (hi.trans hi'.symm)
    have h0 : (e.trans e'.symm) (.inl a) = .inl b := by
      change e'.symm (e (.inl a)) = _
      have a4 : e (.inl a) = _ := a4
      have b4 : e' (.inl b) = _ := b4
      rw [a4, hii, ← b4, Equiv.symm_apply_apply]
    exact carry_of hT (P1613.iso_color (P84.side_facts P70.U3_tutte_of x.1).conn hT (a := .inl a) (by
      rw [h0]
      change (!b.2) = !a.2
      have a0 : a.2 = false := a0
      have b0 : b.2 = false := b0
      rw [a0, b0]))
  have lJ : Located J.interior := cap_located (D := ⟨p,E⟩) hJ
  have lK : Located K.interior := cap_located (D := ⟨p,E⟩) hK
  have hfit : P1118.Fit J.interior := ⟨P1118.located_exact lJ, P1118.joined_injective J⟩
  obtain ⟨φ, hφ⟩ := hfit.names (J := K)
  let A : SideData J.interior := ⟨K, hK, lJ, P1118.joined_injective J, φ, hφ,
    P1118.exact_loopMatch (D := K.interior) (E := J.interior) rfl (P1118.located_exact lK) hfit.exact (P1118.joined_injective K)
      (P1118.joined_injective J)⟩
  let κ := physicalLoopKey (representative y.1) b
  let κ' := physicalLoopKey (representative x.1) a
  let f := keyMap A.loopsMap A.births κ κ'
  have fi : Function.Injective f := keyMap_injective (fun _ _ _ => A.loops_injective) (fun _ _ _ => A.births_injective) (fun i hi => by
    obtain ⟨d, t, u, -, -, hu, hv⟩ := translatedLoop_some hi
    exact cap_apart hJ hu hv)
  have hcap : f (0,[],κ) = (0,[],κ') := keyMap_cap (by
    cases h : A.loopsMap κ with
    | none => rfl
    | some v =>
      obtain ⟨d, t, u, hd, ht, -, -⟩ := translatedLoop_some h
      exact absurd ht (cap_apart hK hd))
  have hu : ∀ (s : Seeds) q v, localKeys A.loopsMap A.births q = some v → (s ∘ f) q = s v := fun s q v h =>
    congrArg s (keyMap_some h)
  let S : ∀ s : Seeds, Across (k := n) (l := n) (x,s) (y,s ∘ f) := fun s => A.across (x := (x,s)) (s ∘ f) (hu s)
  have hM : ∀ s, Marked (S s) false := fun s => A.marked (x := (x,s)) (s ∘ f) (hu s)
  have hS : ∀ s c d, (S s).rel c d → d = sideOf π (representative x.1) (representative y.1) c := by
    rintro s _ _ ⟨a, rfl, rfl⟩
    rw [hπ]
    change e'.symm _ = e'.symm (e (e.symm _))
    rw [e.apply_symm_apply]; rfl
  have hD : ∀ s, DiskRel (S s).rel J.interior K.interior := fun s => ⟨rfl, fun a => ⟨a, rfl, rfl⟩⟩
  refine ⟨π, hC, f, fi, ?_, fun s => ?_⟩
  · -- the key of the source, tested with different seeds
    let s : Seeds := fun q => (Encodable.encode q : ℝ)
    have h1 := ((hM s).seeds _ _ (hD s) rfl hp).1
    have h2 : (Encodable.encode ((1,J.interior.key,0) : SeedKey) : ℝ) = Encodable.encode (f (1,K.interior.key,0)) := h1
    exact (Encodable.encode_injective (Nat.cast_injective h2)).symm
  · have hdir : callerDirection (x,s) (capCaller J s) = callerDirection (y,s ∘ f) (capCaller K (s ∘ f)) := by
      change (true && decide (s (0,[],physicalLoopKey (representative x.1) J.interior.outerFlag) < 1/2)) =
        (true && decide ((s ∘ f) (0,[],physicalLoopKey (representative y.1) K.interior.outerFlag) < 1/2))
      have h1 : physicalLoopKey (representative x.1) J.interior.outerFlag = κ' := cap_around hJ hp
      have h2 : physicalLoopKey (representative y.1) K.interior.outerFlag = κ := cap_around hK hp
      rw [h1, h2, Function.comp_apply, hcap]
    have hr : Rel (S s) false (capCaller J s) (capCaller K (s ∘ f)) := fresh_rel (hM s) (hD s) rfl true hdir
    have g1 : Good (x,s) (capCaller J s) := ⟨fresh_valid _ (P1118.joined_injective J) _, lJ⟩
    have g2 : Good (y,s ∘ f) (capCaller K (s ∘ f)) := ⟨fresh_valid _ (P1118.joined_injective K) _, lK⟩
    have T : Twin (S s) hC (capCaller J s) (capCaller K (s ∘ f)) := ⟨hr, g1, g2, faith_cap hJ, faith_cap hK, fun h0 => absurd h0 hp.ne'⟩
    refine ⟨T.same (hM s) (hS s), fun P unit => turned_eq hr.source.symm fun a b => tree_eq (hM s) hr g1 g2 a b P unit⟩
end CriticalFK.P1999
