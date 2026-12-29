import CriticalFK.P2110Cutoff
import CriticalFK.P2110Order
import CriticalFK.P2067Plan
import CriticalFK.P2068Plan

/-! P2110, part 7: what is used of a pair of samples with an exact cut (`Env`), and the partners of callers and of designated jumps. A caller of y at an address of the exact list has a name in the tree; its cell is the cell of the partner of
the caller of x, and different callers have different cells. The same for the disks behind the jumps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open I01 P701 P1621 P1622 P1998 P1995 P598 P2067
open P2036 (nd)
open P1374 (At)

/-- `P2067.Gap2` at one sample. -/
structure Seen {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  caller : ∀ A b, TreeName (surfaceInput x ω) A b → callerAt x ω A = rest .marks (surfaceInput x ω) b 0
  piece : ∀ (h : ℕ) (u : MosaicMarks) (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → ∀ b, TreeName (surfaceInput x ω) r.address b →
    (P1823.isRing r = false → ∀ ρ S, Shape (surfaceInput x ω) ρ (mosaicRequests h) u i b S r → pieceAt x h (ω,u) i = S) ∧
    ∀ n k τ, JumpIs (surfaceInput x ω) (mosaicRequests h) u i r.address b n k τ → jumpAt x h (ω,u) i = rest .marks (surfaceInput x ω) (kid b n) 0

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

structure Env (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (z a : ℂ) (h : ℕ) (ω : Ω) (u : MosaicMarks) (ω' : Ω') (h' : ℕ) (l' : List ℕ) (w₀ : Seeds) (m : ℕ)
    (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) : Prop where
  ha : a ≠ 0
  inj : Function.Injective (surfaceInput x ω).2.1.1.1.2
  fit : P1860.Fit x ω
  fit' : P1860.Fit y ω'
  fine : TreeFine (surfaceInput x ω)
  fine' : TreeFine (surfaceInput y ω')
  partners : Partners m (reframe z a (surfaceInput x ω)) (surfaceInput y ω') φ θ
  below : Below m (surfaceInput x ω) (mosaicRequests h) u
  form : SameForm (mosaicRequests h) (mosaicRequests h')
  shape : marksHaveShape (mosaicRequests h) u
  shape' : marksHaveShape (mosaicRequests h') (w₀,l')
  bands' : ∀ r ∈ mosaicRequests h', ∀ t ∈ r.times, t.Interior (w₀,l')
  pieces : ∀ i, pieceAt y h' (ω',(w₀,l')) i = affineSphere z a ⁻¹' pieceAt x h (ω,u) i
  jumps : ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → r.isJump = true → jumpAt y h' (ω',(w₀,l')) i = affineSphere z a ⁻¹' jumpAt x h (ω,u) i
  callers : ∀ (i : ℕ) (r r' : MosaicRequest), (mosaicRequests h)[i]? = some r → (mosaicRequests h')[i]? = some r' → ∀ n ≤ r.address.length,
    callerAt y ω' (r'.address.take n) = affineSphere z a ⁻¹' callerAt x ω (r.address.take n)
  seen : Seen x ω
  seen' : Seen y ω'
  cuts : ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → ∀ b, TreeName (surfaceInput x ω) r.address b → ∀ ρ, ∃ S, Shape (surfaceInput x ω) ρ (mosaicRequests h) u i b S r
  unique' : P1996.Unique (surfaceInput y ω')
  limits' : Limits y ω'
  busy' : ∀ b, Busy (P1160.val (y.primary.limit ω') b)
  clock' : P2068.ClockRead y ω'
  /-- different marks of the chart have different places -/
  apart : ∀ k k' lo hi lo' hi', Band (mosaicRequests h) k lo hi → Band (mosaicRequests h) k' lo' hi' → mosaicTime u (.mark lo hi k) = mosaicTime u (.mark lo' hi' k') → k = k'

variable {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {h : ℕ} {ω : Ω} {u : MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ : Seeds} {m : ℕ} {φ : S12.Address → S12.Address}
  {θ : S12.Address → ℝ≥0 ≃o ℝ≥0}

theorem born_kid (S : P1860.Fit x ω) (d : S12.Address) : ∃ n l τ, BornAt (surfaceInput x ω) d n l τ := by
  have F := P2066.facts_of S
  obtain ⟨τ,h1,h2⟩ := F.tree.kid d 0
  obtain ⟨l,h3⟩ := F.born_of h1 h2
  exact ⟨0,l,τ,h3⟩

theorem rest_nonempty (S : P1860.Fit x ω) (d : S12.Address) : (rest .marks (surfaceInput x ω) d 0).Nonempty := by
  obtain ⟨n,l,τ,hb⟩ := born_kid S d
  obtain ⟨y,hy⟩ := core_nonempty S (kid d n)
  obtain ⟨p,c,-,-,-,h2,-,-⟩ := id hb
  exact ⟨y,subset_closure (mem_iUnion₂.2 ⟨n,⟨l,τ,hb,h2⟩,hy⟩)⟩

theorem rest_zero (S : P1860.Fit x ω) (hU : P1996.Unique (surfaceInput x ω)) (F : TreeFine (surfaceInput x ω)) {b b' : S12.Address} (h : rest .marks (surfaceInput x ω) b 0 = rest .marks (surfaceInput x ω) b' 0) : b = b' := by
  obtain ⟨p,h1,h2,-⟩ := F.live b
  obtain ⟨p',h3,h4,-⟩ := F.live b'
  exact (hU.rest (b,0,0) (b',0,0) ⟨p,h1,by exact_mod_cast h2⟩ ⟨p',h3,by exact_mod_cast h4⟩ h).1

/-- A limit of sets which are empty from some size on is empty. -/
theorem often_nonempty {A : ℕ → Set ST1.Sphere} (h : (spatialUpperLimit A).Nonempty) : ∃ᶠ j in atTop, (A j).Nonempty := by
  by_contra hn
  have hn' : ∀ᶠ j in atTop, A j = ∅ := (not_frequently.1 hn).mono fun j h => not_nonempty_iff_eq_empty.1 h
  rw [P1587.upper_congr (B := fun _ => ∅) hn', P1587.upper_empty] at h
  exact h.ne_empty rfl

theorem caller_often {ω : Ω} {A : S12.Address} (h : (callerAt x ω A).Nonempty) : ∃ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) A = some c :=
  (often_nonempty h).mono fun j hj => by
    cases hc : mosaicCaller (x.primary.finite j ω) A with
    | none => rw [hc] at hj; simp at hj
    | some c => exact ⟨c,rfl⟩

theorem jump_some {ω : Ω} {h i : ℕ} {p : MosaicMarks} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) {f : Bool} {ε : ℚ} (hj : jumpOf r = some (f,ε)) (hn : (jumpAt x h (ω,p) i).Nonempty) :
    ∃ᶠ j in atTop, (mosaicJump (x.primary.finite j ω) r.address (x.primary.scale j) ε f (p.2[i]?.getD 0)).isSome = true :=
  (often_nonempty hn).mono fun j hj' => by
    let T : P2069.Stage := ⟨x.primary.finite j ω,x.primary.scale j,h,p⟩
    change (gaugePlacement .marks x ω j '' (((T.piece i).bind (·.events.head?)).map (·.child.cell)).getD ∅).Nonempty at hj'
    by_contra hc
    rw [jump_none (S := T) hr hj (Option.not_isSome_iff_eq_none.1 hc)] at hj'
    simp at hj'

namespace Env
variable (E : Env x y z a h ω u ω' h' l' w₀ m φ θ)
include E

/-- What is left at time 0 of partners. -/
theorem left0 {b : S12.Address} (hb : Encodable.encode b < m) : rest .marks (surfaceInput y ω') (φ b) 0 = affineSphere z a ⁻¹' rest .marks (surfaceInput x ω) b 0 := by
  obtain ⟨p,p1,p2,-⟩ := E.fine.live b
  have := rest_same (E.partners.route b hb) (s := 0) ⟨p,p1,by exact_mod_cast p2⟩
  rw [show θ b 0 = 0 from map_bot (θ b), P1991.rest_reframe E.ha E.inj] at this
  exact this

theorem partner {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) : ∃ r', (mosaicRequests h')[i]? = some r' :=
  ⟨_,List.getElem?_eq_getElem (by rw [E.form.length]; exact (List.getElem?_eq_some_iff.1 hr).1)⟩

/-- **Partners of callers.** -/
theorem caller {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') {n : ℕ} (hn : n ≤ r.address.length) :
    ∃ b, Encodable.encode b < m ∧ TreeName (surfaceInput x ω) (r.address.take n) b ∧ P873.Follows x.primary ω (r.address.take n) b ∧
      TreeName (surfaceInput y ω') (r'.address.take n) (φ b) ∧ P873.Follows y.primary ω' (r'.address.take n) (φ b) := by
  obtain ⟨b,h1,h2⟩ := (E.below i r hr).1 n hn
  have e1 := E.seen.caller _ b h1
  obtain ⟨b₁,h3,h4⟩ := names_often E.fit _ (caller_often (by rw [e1]; exact rest_nonempty E.fit b))
  obtain rfl := name_unique E.fine _ h1 h4
  have e2 := E.callers i r r' hr hr' n hn
  rw [e1, ← E.left0 h2] at e2
  obtain ⟨b',h5,h6⟩ := names_often E.fit' _ (caller_often (by rw [e2]; exact rest_nonempty E.fit' _))
  obtain rfl : φ b = b' := rest_zero E.fit' E.unique' E.fine' (e2.symm.trans (E.seen'.caller _ b' h6))
  exact ⟨b,h2,h1,h3,h6,h5⟩

/-- The whole address. -/
theorem owner {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') :
    ∃ b, Encodable.encode b < m ∧ TreeName (surfaceInput x ω) r.address b ∧ P873.Follows x.primary ω r.address b ∧
      TreeName (surfaceInput y ω') r'.address (φ b) ∧ P873.Follows y.primary ω' r'.address (φ b) := by
  have := E.caller hr hr' le_rfl
  rwa [List.take_length, ← (E.form.form i r r' hr hr').2.2, List.take_length] at this

omit E in
theorem jumpOf_same {r r' : MosaicRequest} (hs : SameRequest r r') {f ε} (hj : jumpOf r = some (f,ε)) : ∃ ε', jumpOf r' = some (f,ε') := by
  cases r <;> cases r' <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj <;>
    first | exact hs.elim | exact ⟨_,rfl⟩

omit E in
theorem isJump_of {r : MosaicRequest} (hj : r.isJump = true) : ∃ f ε, jumpOf r = some (f,ε) := by
  cases r <;> first | exact ⟨_,_,rfl⟩ | cases hj

/-- The jump number i of x and y: steps, times and children. -/
structure Jumps (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (h : ℕ) (ω : Ω) (u : MosaicMarks) (ω' : Ω') (h' : ℕ) (l' : List ℕ) (m : ℕ) (φ : S12.Address → S12.Address)
    (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (i : ℕ) (r r' : MosaicRequest) (b : S12.Address) (n n' : ℕ) (l : Fin 2) (τ : ℝ≥0) (I I' : ℕ → ℕ) : Prop where
  born : BornAt (surfaceInput x ω) b n l τ
  born' : BornAt (surfaceInput y ω') (φ b) n' l (θ b τ)
  low : Encodable.encode (kid b n) < m
  kid_ : φ (kid b n) = kid (φ b) n'
  at_ : At x.primary ω b (nd (surfaceInput x ω) b) I τ
  at' : At y.primary ω' (φ b) (nd (surfaceInput y ω') (φ b)) I' (θ b τ)
  step : ∀ f ε, jumpOf r = some (f,ε) → ∀ᶠ j in atTop, ∃ e, mosaicJump (x.primary.finite j ω) r.address (x.primary.scale j) ε f (u.2[i]?.getD 0) = some (I j,e)
  step' : ∀ f ε, jumpOf r' = some (f,ε) → ∀ᶠ j in atTop, ∃ e, mosaicJump (y.primary.finite j ω') r'.address (y.primary.scale j) ε f (l'[i]?.getD 0) = some (I' j,e)
  is' : ∀ w, JumpIs (surfaceInput y ω') (mosaicRequests h') (w,l') i r'.address (φ b) n' l (θ b τ)

/-- **Partners of designated jumps.** -/
theorem jump {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h')[i]? = some r') {b : S12.Address} (hb : TreeName (surfaceInput x ω) r.address b) {n l τ}
    (hJ : JumpIs (surfaceInput x ω) (mosaicRequests h) u i r.address b n l τ) : ∃ n' I I', Jumps x y h ω u ω' h' l' m φ θ i r r' b n n' l τ I I' := by
  obtain ⟨b₁,h1,h2,h3,h4,h5⟩ := E.owner hr hr'
  obtain rfl := name_unique E.fine _ hb h2
  obtain ⟨r₀,f,ε,q1,-,q3,q4,q5,q6⟩ := id hJ
  cases hr.symm.trans q1
  have hε : (0:ℝ) < ε := by exact_mod_cast q4
  have hlow : Encodable.encode (kid b n) < m := by
    obtain ⟨b₂,n₂,a1,a2,a3⟩ := (E.below i r hr).2 f ε q3
    obtain rfl := name_unique E.fine _ hb a1
    obtain rfl := picks_unique E.fine hε q5 a2
    exact a3
  have e1 := (E.seen.piece h u i r hr b hb).2 n l τ hJ
  obtain ⟨I,τ₁,n₁,L,s1,p1⟩ := jump_often E.fit h3 q4 (jump_some hr q3 (by rw [e1]; exact rest_nonempty E.fit _))
  obtain rfl := picks_unique E.fine hε q5 p1
  obtain ⟨l₁,hl₁⟩ := L.born
  obtain rfl := E.fine.once _ _ _ _ _ _ q6 hl₁
  have hisj : r.isJump = true := by cases r <;> first | rfl | cases q3
  have e2 := E.jumps i r hr hisj
  rw [e1, ← E.left0 hlow] at e2
  obtain ⟨ε',q3'⟩ := jumpOf_same (E.form.form i r r' hr hr').1 q3
  have q4' : 0 < ε' := cutoff_pos E.fit' E.limits' E.unique' (E.busy' (φ b)) h5 hr' rfl q3' e2
  obtain ⟨I',τ',n',L',s1',p1'⟩ := jump_often E.fit' h5 q4' (jump_some hr' q3' (by rw [e2]; exact rest_nonempty E.fit' _))
  obtain ⟨l₂,hl₂⟩ := L'.born
  have hJ' : ∀ w, JumpIs (surfaceInput y ω') (mosaicRequests h') (w,l') i r'.address (φ b) n' l₂ τ' := fun w => ⟨r',f,ε',hr',rfl,q3',q4',p1',hl₂⟩
  have e3 := (E.seen'.piece h' (w₀,l') i r' hr' (φ b) h4).2 n' l₂ τ' (hJ' w₀)
  have e4 : φ (kid b n) = kid (φ b) n' := rest_zero E.fit' E.unique' E.fine' (e2.symm.trans e3)
  obtain ⟨i',e5,hborn⟩ := E.partners.kids b n h1 hlow
  have hb1 := hborn l τ ((P1991.born_reframe z a (surfaceInput x ω) b n l τ).2 q6)
  obtain rfl : i' = n' := kid_inj (e5.symm.trans e4)
  obtain rfl := E.fine'.once _ _ _ _ _ _ hb1 hl₂
  refine ⟨i',I,I',⟨q6,hb1,hlow,e4,L.at_,L'.at_,fun f₁ ε₁ h => ?_,fun f₁ ε₁ h => ?_,fun w => ⟨r',f,ε',hr',rfl,q3',q4',p1',hb1⟩⟩⟩
  · cases q3.symm.trans h; exact s1
  · cases q3'.symm.trans h; exact s1'
end Env
end
end CriticalFK.P2110
