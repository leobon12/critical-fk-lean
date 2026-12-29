import CriticalFK.P1984Kin

/-! P1984: the callers of two maps with the same chart data correspond: rims, eligible slots, births, targets and all frames. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865
open P1302 (callers childStep readsTarget entered)
open P1980 (mapF)

variable {c : FiniteChartCode} {x y : PalmSample} {a a' b : S12.Address} {N L : S12.Address → ℕ}

/-- The chart uses the list of the caller. -/
def Uses (c : FiniteChartCode) (x : PalmSample) (a : S12.Address) : Prop := readsTarget c a ∨ poolBirth x a ≠ a

/-- The caller d' of y is the image of the caller d of x. -/
structure Img (c : FiniteChartCode) (x y : PalmSample) (L : S12.Address → ℕ) (φ : Equiv.Perm ℕ) (a : S12.Address)
    (d : FanCaller (ST1.representative x.2.1.1.1)) (d' : FanCaller (ST1.representative y.2.1.1.1)) : Prop where
  rim : d'.disk.boundary = d.disk.boundary.map φ
  fresh : d'.fresh = d.fresh
  elig : d'.eligible = d.eligible.map φ
  birth : poolBirth y a = poolBirth x a
  src : Uses c x a → d'.sourceIndex = d.sourceIndex
  org : Uses c x a → d'.originalRim = d.originalRim.map φ
  idx : Uses c x a → ∀ j < L (poolBirth x a), slotNo y d' j = slotNo x d j

namespace Img
variable {φ : Equiv.Perm ℕ} {d : FanCaller (ST1.representative x.2.1.1.1)} {d' : FanCaller (ST1.representative y.2.1.1.1)}

theorem target_at (I : Img c x y L φ a d d') (hu : Uses c x a) {j : ℕ} (hj : j < L (poolBirth x a)) :
    d'.targetAt y.2.1 j = (d.targetAt x.2.1 j).map φ := by
  have h := I.idx hu j hj
  unfold slotNo at h
  unfold FanCaller.targetAt
  cases h1 : cyclicSlot d.originalRim.length (targetSeed x.2.1.2 d.poolKey j) with
  | none =>
    rw [h1] at h
    cases h2 : cyclicSlot d'.originalRim.length (targetSeed y.2.1.2 d'.poolKey j) with
    | none => rfl
    | some i => rw [h2] at h; cases h
  | some i =>
    rw [h1] at h
    cases h2 : cyclicSlot d'.originalRim.length (targetSeed y.2.1.2 d'.poolKey j) with
    | none => rw [h2] at h; cases h
    | some i' =>
      rw [h2] at h
      have h : i'.val = i.val := Option.some.inj h
      change d'.originalRim[i'.val]? = (d.originalRim[i.val]?).map φ
      rw [h, I.org hu, List.getElem?_map]

theorem active (I : Img c x y L φ a d d') (hu : Uses c x a) (hd : mosaicCaller x a = some d) (h0 : 0 < d.disk.boundary.length) : d'.active = φ d.active := by
  have hv := (P1647.mosaic_valid hd).2.2
  rw [P656.boundary_length] at h0
  have h1 : d.sourceIndex < d.disk.boundary.length := by rw [P656.boundary_length]; omega
  unfold FanCaller.active
  rw [I.src hu, I.rim, List.getElem?_map, List.getElem?_eq_getElem h1]; rfl

/-- The first allowed entry is the same. -/
theorem target (I : Img c x y L φ a d d') (hu : Uses c x a) (hd : mosaicCaller x a = some d) (hd' : mosaicCaller y a = some d')
    (h0 : 0 < d.disk.boundary.length) (hfew : ∀ j, targetPoolIndex x a = some j → j < L (poolBirth x a))
    (haim : (∃ t ∈ d.eligible, t ≠ d.active) → (targetPoolIndex x a).isSome) :
    targetPoolIndex y a = targetPoolIndex x a ∧ d'.target y.2.1 = (d.target x.2.1).map φ := by
  have hact := I.active hu hd h0
  have ok : ∀ {j}, j < L (poolBirth x a) → ((∃ t, d'.targetAt y.2.1 j = some t ∧ t ∈ d'.eligible ∧ t ≠ d'.active) ↔
      ∃ t, d.targetAt x.2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active) := by
    intro j hj
    rw [I.target_at hu hj, I.elig, hact]
    constructor
    · rintro ⟨t, h1, h2, h3⟩
      obtain ⟨u, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
      exact ⟨u, h4, (List.mem_map_of_injective φ.injective).1 h2, fun h => h3 (congrArg φ h)⟩
    · rintro ⟨t, h1, h2, h3⟩
      exact ⟨φ t, by rw [h1]; rfl, List.mem_map_of_mem h2, fun h => h3 (φ.injective h)⟩
  unfold targetPoolIndex at hfew haim ⊢
  rw [hd] at hfew haim ⊢
  rw [hd']
  dsimp only at hfew haim ⊢
  unfold FanCaller.target
  by_cases h : ∃ j, ∃ t, d.targetAt x.2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active
  · rw [dite_eq_left h] at hfew ⊢
    have hj := hfew _ rfl
    have h' : ∃ j, ∃ t, d'.targetAt y.2.1 j = some t ∧ t ∈ d'.eligible ∧ t ≠ d'.active := ⟨_, (ok hj).2 (Nat.find_spec h)⟩
    have he : Nat.find h' = Nat.find h := by
      refine (Nat.find_eq_iff h').2 ⟨(ok hj).2 (Nat.find_spec h), fun n hn hn' => ?_⟩
      exact Nat.find_min h hn ((ok (by omega)).1 hn')
    rw [dite_eq_left h', dite_eq_left h', dite_eq_left h, he, I.target_at hu hj]
    exact ⟨rfl, rfl⟩
  · have h1 : ¬ ∃ t ∈ d.eligible, t ≠ d.active := fun hh => by
      have := haim hh
      rw [dite_eq_right h] at this; cases this
    have h' : ¬ ∃ j, ∃ t, d'.targetAt y.2.1 j = some t ∧ t ∈ d'.eligible ∧ t ≠ d'.active := by
      rintro ⟨j, t, -, h2, h3⟩
      rw [I.elig] at h2
      obtain ⟨u, hu', rfl⟩ := List.mem_map.1 h2
      exact h1 ⟨u, hu', fun h => h3 (by rw [h, hact])⟩
    rw [dite_eq_right h, dite_eq_right h', dite_eq_right h, dite_eq_right h']
    exact ⟨rfl, rfl⟩

end Img

theorem idxOf_map (φ : Equiv.Perm ℕ) (l : List ℕ) (v : ℕ) : (l.map φ).idxOf (φ v) = l.idxOf v := P659.idxOf_map_perm φ l v

namespace Kin
variable {φ : Equiv.Perm ℕ}

theorem sizes (K : Kin c x y N L) {p p'} (hp : embeddedCut (markedLoop x) = some p) (hp' : embeddedCut (markedLoop y) = some p') :
    p'.1.boundary.length = p.1.boundary.length ∧ p'.2.boundary.length = p.2.boundary.length := by
  obtain ⟨-, h1, h2, -⟩ := P874.central_split x hp
  obtain ⟨-, h1', h2', -⟩ := P874.central_split y hp'
  simp only [P656.boundary_length]
  exact ⟨by rw [h1, h1', K.blue], by rw [h2, h2', K.red]⟩

/-- A fresh caller of x and y with corresponding rims. -/
theorem fresh_img (K : Kin c x y N L) {D : EmbeddedDisk (ST1.representative x.2.1.1.1)}
    {D' : EmbeddedDisk (ST1.representative y.2.1.1.1)} {p p' : Bool} (hd : mosaicCaller x a = some (freshCaller x.2.1 D p))
    (hd' : mosaicCaller y a = some (freshCaller y.2.1 D' p')) (h : D'.boundary = D.boundary.map φ) :
    Img c x y L φ a (freshCaller x.2.1 D p) (freshCaller y.2.1 D' p') := by
  have hb : poolBirth x a = a := (fresh_birth K.bx hd).1 rfl
  have hr : Uses c x a → readsTarget c a := fun h => h.resolve_right fun h => h hb
  have hsrc : Uses c x a → (freshCaller y.2.1 D' p').sourceIndex = (freshCaller x.2.1 D p).sourceIndex := fun h => K.src a (hr h) _ _ hd hd' rfl rfl
  have horg : Uses c x a → (freshCaller y.2.1 D' p').originalRim = (freshCaller x.2.1 D p).originalRim.map φ := fun hu => by
    change D'.boundary.rotate (freshCaller y.2.1 D' p').sourceIndex = (D.boundary.rotate (freshCaller x.2.1 D p).sourceIndex).map φ
    rw [hsrc hu, h, List.map_rotate]
  exact ⟨h, rfl, h, ((fresh_birth (K.blue ▸ K.bx) hd').1 rfl).trans hb.symm, hsrc, horg, fun hu => by
    rw [hb]; exact K.idx a (hr hu) _ _ hd hd' rfl rfl (by rw [horg hu, List.length_map])⟩

/-- **The frames of a caller correspond** as soon as the callers do. -/
theorem frames_of (K : Kin c x y N L) (hφ : Carries c x y φ) (ha : a ∈ callers c) (hu : Uses c x a) {d d'} (hd : mosaicCaller x a = some d)
    (hd' : mosaicCaller y a = some d') (I : Img c x y L φ a d d') :
    ∀ t ≤ N a, ∃ z z', mosaicState x a t = some z ∧ mosaicState y a t = some z' ∧ z'.frame = mapF φ z.frame := by
  have h0 := K.full a ha d hd
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨_, _, P874.requestState_zero hd, P874.requestState_zero hd', ?_⟩
    obtain ⟨-, h1⟩ := I.target hu hd hd' h0 (K.few a ha hu) (K.aim a ha d hd)
    have h2 : (d'.target y.2.1).getD d'.active = φ ((d.target x.2.1).getD d.active) := by
      rw [h1, I.active hu hd h0]
      cases d.target x.2.1 <;> rfl
    change frameAt d'.disk.boundary d'.sourceIndex (d'.disk.boundary.idxOf ((d'.target y.2.1).getD d'.active)) =
      mapF φ (frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf ((d.target x.2.1).getD d.active)))
    rw [h2, I.rim, idxOf_map, I.src hu, P1980.frameAt_map φ _ _ _ h0]
  | succ t ih =>
    intro ht
    obtain ⟨z, z', hz, hz', hf⟩ := ih (by omega)
    obtain ⟨e, e', he, he', hs, -⟩ := K.step a ha t (by omega)
    obtain ⟨-, -, -, -, -, h1⟩ := step_data hd he
    obtain ⟨-, -, -, -, -, h1'⟩ := step_data hd' he'
    exact ⟨_, _, h1, h1', (step_rel hφ ha hd hd' hz hz' he he' hs hf).1⟩

/-- **The callers correspond.** -/
theorem caller_rel (K : Kin c x y N L) (hφ : Carries c x y φ) : ∀ (n : ℕ) (a : S12.Address), a.length = n → a ∈ callers c → ∀ d d',
    mosaicCaller x a = some d → mosaicCaller y a = some d' → Img c x y L φ a d d' := by
  have hroot : ∀ a : S12.Address, a = [] ∨ a = [0] → a ∈ callers c → ∀ d d', mosaicCaller x a = some d → mosaicCaller y a = some d' → Img c x y L φ a d d' := by
    intro a hr ha d d' hd hd'
    obtain ⟨p, hp, h1, h2⟩ := root_callers hd
    obtain ⟨p', hp', h1', h2'⟩ := root_callers hd'
    obtain ⟨s1, s2⟩ := K.sizes hp hp'
    have key : ∀ (D : EmbeddedDisk (ST1.representative x.2.1.1.1)) (D' : EmbeddedDisk (ST1.representative y.2.1.1.1)), mosaicCaller x a = some (freshCaller x.2.1 D true) →
        mosaicCaller y a = some (freshCaller y.2.1 D' true) → D'.boundary.length = D.boundary.length → Img c x y L φ a d d' := by
      intro D D' g g' hl
      obtain rfl := Option.some.inj (hd.symm.trans g)
      obtain rfl := Option.some.inj (hd'.symm.trans g')
      refine K.fresh_img hd hd' (map_eq hl fun i _ v v' k k' => ?_)
      exact hφ (a, none, true, i) ⟨ha, fun _ => hr⟩ v v' ⟨rfl, _, hd, k⟩ ⟨rfl, _, hd', k'⟩
    rcases hr with rfl | rfl
    · exact key _ _ h1 h1' s1
    · exact key _ _ h2 h2' s2
  intro n
  induction n with
  | zero =>
    intro a hn ha
    exact hroot a (.inl (List.eq_nil_of_length_eq_zero hn)) ha
  | succ n ih =>
    intro a hn ha d d' hd hd'
    by_cases h0 : a = [0]
    · exact hroot a (.inr h0) ha d d' hd hd'
    have h1 : a ≠ [] := by rintro rfl; simp at hn
    have hp := K.left.up a ha h1 h0
    obtain ⟨k, hk⟩ := K.left.caller _ hp
    obtain ⟨k', hk'⟩ := K.right.caller _ hp
    have hread := K.par a ha h1 h0
    have I := ih _ (by rw [List.length_dropLast]; omega) hp k k' hk hk'
    obtain ⟨l, hl⟩ := K.left.kid a ha h1 h0
    have hl' : childStep y a = some l := (K.born a ha h1 h0).trans hl
    have hlt := K.low a ha h1 h0 l hl
    obtain ⟨e, e', he, he', hs, hc⟩ := K.step _ hp l hlt
    have hent : l ∈ entered c x a.dropLast := P1596.mem_entered.2 ⟨a, ha, ⟨h1, h0, rfl⟩, hl⟩
    obtain ⟨z, z', hz, hz', hf⟩ := K.frames_of hφ hp (.inl hread) hk hk' I l hlt.le
    have hrim := (step_rel hφ hp hk hk' hz hz' he he' hs hf).2.1 (hc hent)
    obtain ⟨s, hsa⟩ := P1596.child_of h1 h0
    have hd1 := caller_next (s := s) hk (by rw [← hsa]; exact hl) he
    have hd1' := caller_next (s := s) hk' (by rw [← hsa]; exact hl') he'
    rw [← hsa] at hd1 hd1'
    obtain rfl := Option.some.inj (hd.symm.trans hd1)
    obtain rfl := Option.some.inj (hd'.symm.trans hd1')
    have hby : 0 < palmBlue y := K.blue ▸ K.bx
    cases h2 : e.step with
    | face σ r =>
      rw [h2] at hs
      obtain ⟨r', h3, -⟩ := hs.child_face
      have g : detachedCaller x.2.1 k e = freshCaller x.2.1 e.child true := by unfold detachedCaller; rw [h2]
      have g' : detachedCaller y.2.1 k' e' = freshCaller y.2.1 e'.child true := by unfold detachedCaller; rw [h3]
      rw [g] at hd ⊢
      rw [g'] at hd' ⊢
      exact K.fresh_img hd hd' hrim
    | bridge σ j =>
      rw [h2] at hs
      have h3 := hs.child_bridge
      have hel : k'.eligible.filter (· ∈ e'.child.boundary) = (k.eligible.filter (· ∈ e.child.boundary)).map φ := by
        rw [I.elig, hrim, List.filter_map]
        congr 1
        refine List.filter_congr fun t _ => ?_
        simp only [Function.comp_apply, List.mem_map_of_injective φ.injective]
      by_cases h4 : k.eligible.filter (· ∈ e.child.boundary) = []
      · have g : detachedCaller x.2.1 k e = freshCaller x.2.1 e.child false := by unfold detachedCaller; rw [h2]; exact ite_eq_left h4
        have g' : detachedCaller y.2.1 k' e' = freshCaller y.2.1 e'.child false := by
          unfold detachedCaller; rw [h3]; exact ite_eq_left (by rw [hel, h4]; rfl)
        rw [g] at hd ⊢
        rw [g'] at hd' ⊢
        exact K.fresh_img hd hd' hrim
      · have g : detachedCaller x.2.1 k e = ⟨e.child, k.poolKey, k.originalRim, k.eligible.filter (· ∈ e.child.boundary), 0, false, false⟩ := by
          unfold detachedCaller; rw [h2]; exact ite_eq_right h4
        have g' : detachedCaller y.2.1 k' e' = ⟨e'.child, k'.poolKey, k'.originalRim, k'.eligible.filter (· ∈ e'.child.boundary), 0, false, false⟩ := by
          unfold detachedCaller; rw [h3]; exact ite_eq_right (by rw [hel]; simpa using h4)
        rw [g] at hd ⊢
        rw [g'] at hd' ⊢
        obtain ⟨-, -, b1⟩ := (born_of K.bx hd).old rfl
        obtain ⟨-, -, b2⟩ := (born_of hby hd').old rfl
        refine ⟨hrim, rfl, hel, by rw [b1, b2, I.birth], fun _ => rfl, fun _ => I.org (.inl hread), fun _ j hj => ?_⟩
        rw [b1] at hj
        exact I.idx (.inl hread) j hj

theorem perm (K : Kin c x y N L) : ∃ φ : Equiv.Perm ℕ, Carries c x y φ := names_perm K.left K.right

theorem img (K : Kin c x y N L) (hφ : Carries c x y φ) (ha : a ∈ callers c) {d d'} (hd : mosaicCaller x a = some d) (hd' : mosaicCaller y a = some d') :
    Img c x y L φ a d d' := K.caller_rel hφ _ a rfl ha d d' hd hd'

theorem frames (K : Kin c x y N L) (hφ : Carries c x y φ) (ha : a ∈ callers c) (hu : Uses c x a) {t : ℕ} (ht : t ≤ N a) :
    ∃ z z', mosaicState x a t = some z ∧ mosaicState y a t = some z' ∧ z'.frame = mapF φ z.frame := by
  obtain ⟨d, hd⟩ := K.left.caller a ha
  obtain ⟨d', hd'⟩ := K.right.caller a ha
  exact K.frames_of hφ ha hu hd hd' (K.img hφ ha hd hd') t ht

theorem birth (K : Kin c x y N L) (ha : a ∈ callers c) : poolBirth y a = poolBirth x a := by
  obtain ⟨φ, hφ⟩ := K.perm
  obtain ⟨d, hd⟩ := K.left.caller a ha
  obtain ⟨d', hd'⟩ := K.right.caller a ha
  exact (K.img hφ ha hd hd').birth

theorem index (K : Kin c x y N L) (ha : a ∈ callers c) (hu : Uses c x a) : targetPoolIndex y a = targetPoolIndex x a := by
  obtain ⟨φ, hφ⟩ := K.perm
  obtain ⟨d, hd⟩ := K.left.caller a ha
  obtain ⟨d', hd'⟩ := K.right.caller a ha
  exact ((K.img hφ ha hd hd').target hu hd hd' (K.full a ha d hd) (K.few a ha hu) (K.aim a ha d hd)).1

end Kin
end CriticalFK.P1984
