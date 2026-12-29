import CriticalFK.P659Loops

/-! P659: an injective transport of the two full seed tapes and the central coin. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01

def localKeys (L : ℕ → Option ℕ) (B : List ℕ → Option (List ℕ)) (q : SeedKey) : Option SeedKey :=
  if q.1=0 ∧ q.2.1=[] then (L q.2.2).map (fun i => (0,[],i))
  else if q.1=1 ∨ q.1=2 then (B q.2.1).map (fun b => (q.1,b,q.2.2)) else none

theorem localKeys_cases {L : ℕ → Option ℕ} {B : List ℕ → Option (List ℕ)}
    {q v : SeedKey} (h : localKeys L B q=some v) :
    (∃ i j, q=(0,[],i) ∧ v=(0,[],j) ∧ L i=some j) ∨
    (∃ c a b j, (c=1 ∨ c=2) ∧ q=(c,a,j) ∧ v=(c,b,j) ∧ B a=some b) := by
  unfold localKeys at h
  split_ifs at h with h0 h12
  · obtain ⟨j,hj,hv⟩ := Option.map_eq_some_iff.mp h
    exact .inl ⟨q.2.2,j,by rcases q with ⟨c,a,i⟩; simp_all, hv.symm,hj⟩
  · obtain ⟨b,hb,hv⟩ := Option.map_eq_some_iff.mp h
    exact .inr ⟨q.1,q.2.1,b,q.2.2,h12,rfl,hv.symm,hb⟩

theorem localKeys_injective {L : ℕ → Option ℕ} {B : List ℕ → Option (List ℕ)}
    (hL : ∀ i j v, L i=some v → L j=some v → i=j)
    (hB : ∀ a b v, B a=some v → B b=some v → a=b)
    {a b v : SeedKey} (ha : localKeys L B a=some v) (hb : localKeys L B b=some v) : a=b := by
  rcases localKeys_cases ha with ⟨i,j,rfl,rfl,hi⟩ | ⟨c,a,w,j,hc,rfl,rfl,hBa⟩
  · rcases localKeys_cases hb with ⟨i',j',rfl,hv,hi'⟩ | ⟨c,a,w,j',hc,rfl,hv,ha⟩
    · cases hv; rw [hL _ _ _ hi hi']
    · have he := congrArg Prod.fst hv
      rcases hc with rfl | rfl <;> norm_num at he
  · rcases localKeys_cases hb with ⟨i',j',rfl,hv,hi'⟩ | ⟨c',a',w',j',hc',rfl,hv,hBa'⟩
    · have he := congrArg Prod.fst hv
      rcases hc with rfl | rfl <;> norm_num at he
    · have hw := congrArg (fun q : SeedKey => q.2.1) hv
      change w=w' at hw
      rw [← hw] at hBa'
      have hcj : c=c' := congrArg Prod.fst hv
      have hjj : j=j' := congrArg (fun q : SeedKey => q.2.2) hv
      exact Prod.ext hcj (Prod.ext (hB _ _ _ hBa hBa') hjj)

theorem localKeys_separate {L L' : ℕ → Option ℕ} {B B' : List ℕ → Option (List ℕ)}
    (hL : ∀ i j v, L i=some v → L' j=some v → False)
    (hB : ∀ a b v, B a=some v → B' b=some v → False)
    {a b v : SeedKey} (ha : localKeys L B a=some v) (hb : localKeys L' B' b=some v) : False := by
  rcases localKeys_cases ha with ⟨i,j,rfl,rfl,hi⟩ | ⟨c,a,w,j,hc,rfl,rfl,hBa⟩
  · rcases localKeys_cases hb with ⟨i',j',rfl,hv,hi'⟩ | ⟨c,a,w,j',hc,rfl,hv,ha⟩
    · cases hv; exact hL _ _ _ hi hi'
    · have he := congrArg Prod.fst hv
      rcases hc with rfl | rfl <;> norm_num at he
  · rcases localKeys_cases hb with ⟨i',j',rfl,hv,hi'⟩ | ⟨c',a',w',j',hc',rfl,hv,hBa'⟩
    · have he := congrArg Prod.fst hv
      rcases hc with rfl | rfl <;> norm_num at he
    · have hw := congrArg (fun q : SeedKey => q.2.1) hv
      change w=w' at hw
      rw [← hw] at hBa'
      exact hB _ _ _ hBa hBa'

def partialKeys (central : ℕ) (L : Bool → ℕ → Option ℕ)
    (B : Bool → List ℕ → Option (List ℕ)) : ThreeKeys → Option SeedKey
  | (none,q) => if q=(0,[],0) then some (0,[],central) else none
  | (some s,q) => localKeys (L s) (B s) q

theorem partialKeys_injective (central : ℕ) (L : Bool → ℕ → Option ℕ)
    (B : Bool → List ℕ → Option (List ℕ))
    (hL : ∀ s i j v, L s i=some v → L s j=some v → i=j)
    (hB : ∀ s a b v, B s a=some v → B s b=some v → a=b)
    (hLs : ∀ i j v, L false i=some v → L true j=some v → False)
    (hBs : ∀ a b v, B false a=some v → B true b=some v → False)
    (hC : ∀ s i, L s i≠some central) :
    ∀ a b v, partialKeys central L B a=some v → partialKeys central L B b=some v → a=b := by
  have hn : ∀ s q, localKeys (L s) (B s) q≠some (0,[],central) := by
    intro s q h
    rcases localKeys_cases h with ⟨i,j,rfl,hv,hi⟩ | ⟨c,a,b,j,hc,rfl,hv,hb⟩
    · cases hv; exact hC s i hi
    · have he := congrArg Prod.fst hv
      rcases hc with rfl | rfl <;> norm_num at he
  rintro ⟨s,a⟩ ⟨t,b⟩ v ha hb
  cases s with
  | none =>
    simp only [partialKeys] at ha
    split_ifs at ha with ha'
    cases ha
    cases t with
    | none =>
      simp only [partialKeys] at hb
      split_ifs at hb with hb'
      rw [ha',hb']
    | some t => exact (hn t b hb).elim
  | some s =>
    cases t with
    | none =>
      simp only [partialKeys] at hb
      split_ifs at hb with hb'
      cases hb
      exact (hn s a ha).elim
    | some t =>
      by_cases hst : s=t
      · subst t
        rw [localKeys_injective (hL s) (hB s) ha hb]
      · cases s <;> cases t <;> try contradiction
        · exact (localKeys_separate hLs hBs ha hb).elim
        · exact (localKeys_separate hLs hBs hb ha).elim

theorem partialKeys_channel (central : ℕ) (L : Bool → ℕ → Option ℕ)
    (B : Bool → List ℕ → Option (List ℕ)) {a : ThreeKeys} {v : SeedKey}
    (h : partialKeys central L B a=some v) : v.1≠5 := by
  rcases a with ⟨s,q⟩
  cases s with
  | none =>
    simp only [partialKeys] at h
    split_ifs at h
    cases h
    change (0 : Fin 6)≠5
    decide
  | some s =>
    rcases localKeys_cases h with ⟨i,j,_,rfl,_⟩ | ⟨c,a,b,j,hc,_,rfl,_⟩
    · change (0 : Fin 6)≠5; decide
    · rcases hc with rfl | rfl
      · change (1 : Fin 6)≠5; decide
      · change (2 : Fin 6)≠5; decide

#print axioms partialKeys_injective
end CriticalFK.P659
