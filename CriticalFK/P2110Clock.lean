import CriticalFK.P2110Births
import CriticalFK.P2110Rings

/-! P2110, part 14: **the cuts of all clocks and rings and the births of the named callers have one order near the exact cut** (`Env.clock`), at one pair of samples. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open I01 P701 P1621 P1622 P1998 P1995 P598 P2067 P2069
open P2036 (nd)
open P1374 (At)

/-- Finitely many requests. -/
theorem req_ev {w₀ : Seeds} {h : ℕ} {P : Seeds → ℕ → ℕ → MosaicRequest → Prop} (H : ∀ i r, (mosaicRequests h)[i]? = some r → ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, P w j i r) :
    ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, ∀ i r, (mosaicRequests h)[i]? = some r → P w j i r := by
  have h1 : ∀ i ∈ Finset.range (mosaicRequests h).length, ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, ∀ r, (mosaicRequests h)[i]? = some r → P w j i r := fun i hi => by
    have hr := List.getElem?_eq_getElem (Finset.mem_range.1 hi)
    filter_upwards [H i _ hr] with w hw
    filter_upwards [hw] with j hj r hr'
    cases hr.symm.trans hr'; exact hj
  filter_upwards [(Filter.eventually_all_finset _).2 h1] with w hw
  filter_upwards [(Filter.eventually_all_finset _).2 hw] with j hj i r hr
  exact hj i (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1) r hr

theorem nat_ev {w₀ : Seeds} {N : ℕ} {P : Seeds → ℕ → ℕ → Prop} (H : ∀ n < N, ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, P w j n) : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, ∀ n < N, P w j n := by
  filter_upwards [(Filter.eventually_all_finset (Finset.range N)).2 fun n hn => H n (Finset.mem_range.1 hn)] with w hw
  filter_upwards [(Filter.eventually_all_finset _).2 hw] with j hj n hn
  exact hj n (Finset.mem_range.2 hn)

theorem both {w₀ : Seeds} {P Q : Seeds → ℕ → Prop} (h1 : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, P w j) (h2 : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, Q w j) : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, P w j ∧ Q w j :=
  (h1.and h2).mono fun _ h => h.1.and h.2

theorem addr_eq {S : Stage} {i : ℕ} {r : MosaicRequest} (hr : S.req i = some r) (n : ℕ) : S.addr i n = r.address.take n := by
  unfold Stage.addr; rw [hr]; rfl

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {h : ℕ} {ω : Ω} {u : MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ : Seeds} {m : ℕ} {φ : S12.Address → S12.Address}
  {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} {ρ ρ' : S12.Address → ℝ → ST1.Sphere} {H : S12.Address → ℝ → ℝ}

namespace Env
variable (E : Env x y z a h ω u ω' h' l' w₀ m φ θ)
include E

theorem tied_order {K : Set ℕ} {b f g f₂ g₂} (h₁ : Tied x y h ω u ω' h' l' w₀ φ θ K b f g) (h₂ : Tied x y h ω u ω' h' l' w₀ φ θ K b f₂ g₂) : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, (f j ≤ f₂ j ↔ g w j ≤ g₂ w j) := by
  obtain ⟨s,κ,T⟩ := h₁
  obtain ⟨s',κ',T'⟩ := h₂
  exact Twin.order (E.pair b) T T'

omit E in
theorem tied_zero (K : Set ℕ) (b : S12.Address) : Tied x y h ω u ω' h' l' w₀ φ θ K b (fun _ => 0) (fun _ _ => 0) := ⟨0,.start,rfl,.of_forall fun _ => rfl,fun _ => .of_forall fun _ => rfl⟩

variable (R : Rims x y z a h ω u ω' m φ ρ ρ' H)
include R

/-- **Ends of slices of one ring.** -/
theorem slices (K : Set ℕ) {i i₂ : ℕ} {r r₂ : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr₂ : (mosaicRequests h)[i₂]? = some r₂) (hc : r.isChunk = true) (hc₂ : r₂.isChunk = true)
    (hm : P866.moves r = P866.moves r₂) (ha : r.address = r₂.address) : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, (stages x h (ω,u) j).first i = (stages x h (ω,u) j).first i₂ →
      ∀ b b', ((stages x h (ω,u) j).slice i b ≤ (stages x h (ω,u) j).slice i₂ b' ↔ (late y h' ω' l' w₀ K w j).slice i b ≤ (late y h' ω' l' w₀ K w j).slice i₂ b') := by
  obtain ⟨r',hr'⟩ := E.partner hr
  obtain ⟨r₂',hr₂'⟩ := E.partner hr₂
  obtain ⟨d,c,Q⟩ := E.ring R K hr hr' hc
  obtain ⟨d₂,c₂,Q₂⟩ := E.ring R K hr₂ hr₂' hc₂
  -- one ring
  have one : d = d₂ → (∀ᶠ j in atTop, (stages x h (ω,u) j).ring i₂ = (stages x h (ω,u) j).ring i) → (∀ w, ∀ᶠ j in atTop, (late y h' ω' l' w₀ K w j).ring i₂ = (late y h' ω' l' w₀ K w j).ring i) →
      ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, ∀ b b', ((stages x h (ω,u) j).slice i b ≤ (stages x h (ω,u) j).slice i₂ b' ↔ (late y h' ω' l' w₀ K w j).slice i b ≤ (late y h' ω' l' w₀ K w j).slice i₂ b') := by
    rintro rfl e e'
    have key : ∀ b b', _ := fun b b' => Slot.order (K := K) E.shape E.shape' E.apart Q.change (Q.slot b) (Q₂.slot b') Q.large Q.large'
    filter_upwards [key false false,key false true,key true false,key true true] with w k1 k2 k3 k4
    filter_upwards [k1,k2,k3,k4,e,e' w,Q.slice,Q₂.slice,Q.slice' w,Q₂.slice' w] with j k1 k2 k3 k4 e e' s1 s2 s3 s4 b b'
    rw [s1 b,s2 b',s3 b,s4 b',e,e']
    cases b <;> cases b' <;> assumption
  rcases Q.kind with ⟨m1,rfl⟩ | ⟨m1,b,n,n',l,τ,I,I',rfl,hb,J⟩ <;> rcases Q₂.kind with ⟨m2,rfl⟩ | ⟨m2,b₂,n₂,n₂',l₂,τ₂,I₂,I₂',rfl,hb₂,J₂⟩
  · have cen : ∀ {r : MosaicRequest}, r.isChunk = true → P866.moves r = false → ∃ t t', r = .central t t' := fun {r} h1 h2 => by
      cases r <;> first | exact ⟨_,_,rfl⟩ | (cases h1; done) | cases h2
    obtain ⟨t,t',rfl⟩ := cen hc m1
    obtain ⟨t₂,t₂',rfl⟩ := cen hc₂ m2
    have cen' : ∀ {t t' : MosaicTime} {r' : MosaicRequest}, SameRequest (.central t t') r' → ∃ t t', r' = .central t t' := fun {t t' r'} hs => by
      cases r' <;> first | exact ⟨_,_,rfl⟩ | exact hs.elim
    obtain ⟨s,s',rfl⟩ := cen' (E.form.form i _ _ hr hr').1
    obtain ⟨s₂,s₂',rfl⟩ := cen' (E.form.form i₂ _ _ hr₂ hr₂').1
    refine (one rfl (.of_forall fun j => ?_) fun w => .of_forall fun j => ?_).mono fun w h => h.mono fun j h _ => h
    · exact (central_ends (S := stages x h (ω,u) j) hr₂).2.1.trans (central_ends (S := stages x h (ω,u) j) hr).2.1.symm
    · exact (central_ends (S := late y h' ω' l' w₀ K w j) hr₂').2.1.trans (central_ends (S := late y h' ω' l' w₀ K w j) hr').2.1.symm
  · rw [m1,m2] at hm; cases hm
  · rw [m1,m2] at hm; cases hm
  · have hb₂' : TreeName (surfaceInput x ω) r.address b₂ := by rw [ha]; exact hb₂
    obtain rfl := name_unique E.fine _ hb hb₂'
    have ha' : r₂'.address = r'.address := E.address_same hr hr' hr₂ hr₂' ha.symm
    have chunkJump : ∀ {r : MosaicRequest}, r.isChunk = true → P866.moves r = true → ∃ ε, jumpOf r = some (true,ε) := fun {r} h1 h2 => by
      cases r <;> first | exact ⟨_,rfl⟩ | (cases h1; done) | cases h2
    obtain ⟨ε,q⟩ := chunkJump hc m1
    obtain ⟨ε₂,q₂⟩ := chunkJump hc₂ m2
    obtain ⟨ε',q'⟩ := jumpOf_same (E.form.form i _ _ hr hr').1 q
    obtain ⟨ε₂',q₂'⟩ := jumpOf_same (E.form.form i₂ _ _ hr₂ hr₂').1 q₂
    have sameChunk : ∀ {r r' : MosaicRequest}, SameRequest r r' → r.isChunk = true → r'.isChunk = true := fun {r r'} hs h1 => by
      cases r <;> cases r' <;> first | rfl | exact hs.elim | cases h1
    have hc' := sameChunk (E.form.form i _ _ hr hr').1 hc
    have hc₂' := sameChunk (E.form.form i₂ _ _ hr₂ hr₂').1 hc₂
    by_cases hτ : τ = τ₂
    · subst hτ
      obtain rfl := E.fine.apart _ _ _ _ _ _ J.born J₂.born
      obtain rfl := kid_inj (J.kid_.symm.trans J₂.kid_)
      have e1 := J.at_.same E.fit.sam.fine.base (node_eq E.fit b) J₂.at_
      have e2 := J.at'.same E.fit'.sam.fine.base (node_eq E.fit' _) J₂.at'
      refine (one rfl ?_ fun w => ?_).mono fun w h => h.mono fun j h _ => h
      · filter_upwards [e1,J.step _ _ q,J₂.step _ _ q₂] with j e1 ⟨e,h1⟩ ⟨e₂,h2⟩
        rw [ring_eq (S := stages x h (ω,u) j) hr hc q h1,ring_eq (S := stages x h (ω,u) j) hr₂ hc₂ q₂ h2]
        have k1 := (face_step h1).1
        have k2 := (face_step h2).1
        rw [← ha, ← e1, k1] at k2
        cases k2; rfl
      · filter_upwards [e2,J.step' _ _ q',J₂.step' _ _ q₂'] with j e1 ⟨e,h1⟩ ⟨e₂,h2⟩
        rw [ring_eq (S := late y h' ω' l' w₀ K w j) hr' hc' q' h1,ring_eq (S := late y h' ω' l' w₀ K w j) hr₂' hc₂' q₂' h2]
        have k1 := (face_step h1).1
        have k2 := (face_step h2).1
        rw [ha', ← e1, k1] at k2
        cases k2; rfl
    · refine .of_forall fun w => ?_
      have hbase := E.fit.sam.fine.base
      have l1 := P1374.at_tendsto hbase (node_eq E.fit b) J.at_
      have l2 := P1374.at_tendsto hbase (node_eq E.fit b) J₂.at_
      have ne : ∀ᶠ j in atTop, I j ≠ I₂ j := by
        rcases lt_or_gt_of_ne hτ with h | h
        · exact (P1374.lt_ev hbase tendsto_id l1 l2 (by exact_mod_cast h)).mono fun j h => ne_of_lt h
        · exact (P1374.lt_ev hbase tendsto_id l2 l1 (by exact_mod_cast h)).mono fun j h => ne_of_gt h
      filter_upwards [ne,J.step _ _ q,J₂.step _ _ q₂] with j e1 ⟨e,h1⟩ ⟨e₂,h2⟩ h3
      rw [(jump_steps (S := stages x h (ω,u) j) hr q h1).1,(jump_steps (S := stages x h (ω,u) j) hr₂ q₂ h2).1] at h3
      exact absurd h3 e1

/-- **Begin and end of a ring.** -/
theorem ends (K : Set ℕ) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hc : r.isChunk = true) (b : Bool) : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop,
      ((stages x h (ω,u) j).slice i b = 0 ↔ (late y h' ω' l' w₀ K w j).slice i b = 0) ∧ ((stages x h (ω,u) j).slice i b = (stages x h (ω,u) j).ring i ↔ (late y h' ω' l' w₀ K w j).slice i b = (late y h' ω' l' w₀ K w j).ring i) := by
  obtain ⟨r',hr'⟩ := E.partner hr
  obtain ⟨d,c,Q⟩ := E.ring R K hr hr' hc
  have s0 : Slot (mosaicRequests h) u (mosaicRequests h') (w₀,l') (H d) 0 .start .start := .inl ⟨rfl,rfl,rfl⟩
  have s1 : Slot (mosaicRequests h) u (mosaicRequests h') (w₀,l') (H d) 1 .stop .stop := .inr (.inl ⟨rfl,rfl,rfl⟩)
  filter_upwards [Slot.order (K := K) E.shape E.shape' E.apart Q.change (Q.slot b) s0 Q.large Q.large',Slot.order (K := K) E.shape E.shape' E.apart Q.change (Q.slot b) s1 Q.large Q.large',
    Slot.order (K := K) E.shape E.shape' E.apart Q.change s1 (Q.slot b) Q.large Q.large'] with w k1 k2 k3
  filter_upwards [k1,k2,k3,Q.slice,Q.slice' w] with j k1 k2 k3 e e'
  have t0 : ∀ (N : ℕ) (v : MosaicMarks), ⌊(N : ℝ) * mosaicTime v .start⌋₊ = 0 := fun N v => by show ⌊(N : ℝ) * 0⌋₊ = 0; simp
  have t1 : ∀ (N : ℕ) (v : MosaicMarks), ⌊(N : ℝ) * mosaicTime v .stop⌋₊ = N := fun N v => by show ⌊(N : ℝ) * 1⌋₊ = N; simp
  rw [← e, t0, ← e', t0, Nat.le_zero, Nat.le_zero] at k1
  rw [← e, t1, ← e', t1] at k2 k3
  exact ⟨k1,by rw [le_antisymm_iff, le_antisymm_iff, k2, k3]⟩

/-- **One pair of samples.** -/
theorem clock (K : Set ℕ) : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, SameClock (stages x h (ω,u) j) (late y h' ω' l' w₀ K w j) := by
  have c1 : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, ∀ i r, (mosaicRequests h)[i]? = some r → ∀ n < r.address.length + 1,
      (mosaicCaller (stages x h (ω,u) j).x ((stages x h (ω,u) j).addr i n)).isSome = true ∧ (mosaicCaller (late y h' ω' l' w₀ K w j).x ((late y h' ω' l' w₀ K w j).addr i n)).isSome = true :=
    req_ev fun i r hr => nat_ev fun n hn => .of_forall fun w => by
      obtain ⟨r',hr'⟩ := E.partner hr
      obtain ⟨b,-,-,h1,-,h2⟩ := E.caller hr hr' (Nat.lt_succ_iff.1 hn)
      filter_upwards [follows_some E.fit h1,follows_some E.fit' h2] with j g1 g2
      rw [addr_eq (S := stages x h (ω,u) j) hr,addr_eq (S := late y h' ω' l' w₀ K w j) hr']
      exact ⟨g1,g2⟩
  have c2 : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, ∀ i r, (mosaicRequests h)[i]? = some r → r.isJump = true →
      (((stages x h (ω,u) j).piece i).bind (·.events.head?)).isSome = true ∧ (((late y h' ω' l' w₀ K w j).piece i).bind (·.events.head?)).isSome = true :=
    req_ev fun i r hr => .of_forall fun w => by
      by_cases hj : r.isJump = true
      swap
      · exact .of_forall fun j h => absurd h hj
      obtain ⟨r',hr'⟩ := E.partner hr
      obtain ⟨b,-,hb,-⟩ := E.owner hr hr'
      obtain ⟨S,hS⟩ := E.cuts i r hr b hb ρ
      obtain ⟨n,l,τ,hJ⟩ := shape_jump hS hj
      obtain ⟨n',I,I',J⟩ := E.jump hr hr' hb hJ
      obtain ⟨f,ε,q⟩ := isJump_of hj
      obtain ⟨ε',q'⟩ := jumpOf_same (E.form.form i r r' hr hr').1 q
      filter_upwards [J.step f ε q,J.step' f ε' q'] with j ⟨e,g1⟩ ⟨e',g2⟩ _
      rw [(jump_steps (S := stages x h (ω,u) j) hr q g1).2.2,(jump_steps (S := late y h' ω' l' w₀ K w j) hr' q' g2).2.2]
      exact ⟨rfl,rfl⟩
  have name : ∀ {i : ℕ} {r : MosaicRequest}, (mosaicRequests h)[i]? = some r → ∃ b, TreeName (surfaceInput x ω) r.address b := fun {i r} hr => by
    obtain ⟨r',hr'⟩ := E.partner hr
    obtain ⟨b,-,hb,-⟩ := E.owner hr hr'
    exact ⟨b,hb⟩
  have skip : ∀ {A : Prop} {P : Seeds → ℕ → Prop}, (A → ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, P w j) → ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, A → P w j := fun {A P} h => by
    by_cases hA : A
    · exact (h hA).mono fun w h => h.mono fun j h _ => h
    · exact .of_forall fun w => .of_forall fun j h => absurd h hA
  have c3 : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, ∀ i r, (mosaicRequests h)[i]? = some r → P866.moves r = true →
      ((stages x h (ω,u) j).first i ≤ 0 ↔ (late y h' ω' l' w₀ K w j).first i ≤ 0) ∧ ((stages x h (ω,u) j).last i ≤ 0 ↔ (late y h' ω' l' w₀ K w j).last i ≤ 0) :=
    req_ev fun i r hr => skip fun hv => by
      obtain ⟨b,hb⟩ := name hr
      obtain ⟨t1,t2⟩ := E.tick K hr hv hb
      exact both (E.tied_order t1 (tied_zero K b)) (E.tied_order t2 (tied_zero K b))
  have c4 : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, ∀ i r, (mosaicRequests h)[i]? = some r → ∀ i' r', (mosaicRequests h)[i']? = some r' → (P866.moves r = true ∧ P866.moves r' = true ∧ r.address = r'.address) →
      ((stages x h (ω,u) j).first i ≤ (stages x h (ω,u) j).first i' ↔ (late y h' ω' l' w₀ K w j).first i ≤ (late y h' ω' l' w₀ K w j).first i') ∧
      ((stages x h (ω,u) j).first i ≤ (stages x h (ω,u) j).last i' ↔ (late y h' ω' l' w₀ K w j).first i ≤ (late y h' ω' l' w₀ K w j).last i') ∧
      ((stages x h (ω,u) j).last i ≤ (stages x h (ω,u) j).first i' ↔ (late y h' ω' l' w₀ K w j).last i ≤ (late y h' ω' l' w₀ K w j).first i') ∧
      ((stages x h (ω,u) j).last i ≤ (stages x h (ω,u) j).last i' ↔ (late y h' ω' l' w₀ K w j).last i ≤ (late y h' ω' l' w₀ K w j).last i') :=
    req_ev fun i r hr => req_ev fun i' r' hr' => skip fun ⟨hv,hv',ha⟩ => by
      obtain ⟨b,hb⟩ := name hr
      obtain ⟨t1,t2⟩ := E.tick K hr hv hb
      obtain ⟨t3,t4⟩ := E.tick K hr' hv' (by rw [← ha]; exact hb)
      exact both (E.tied_order t1 t3) (both (E.tied_order t1 t4) (both (E.tied_order t2 t3) (E.tied_order t2 t4)))
  have c5 := req_ev (w₀ := w₀) (h := h) fun i r hr => skip (A := r.isChunk = true) fun hc => both (E.ends R K hr hc false) (E.ends R K hr hc true)
  have c6 := req_ev (w₀ := w₀) (h := h) fun i r hr => req_ev (w₀ := w₀) (h := h) fun i₂ r₂ hr₂ => skip (A := r.isChunk = true ∧ r₂.isChunk = true ∧ P866.moves r = P866.moves r₂ ∧ r.address = r₂.address) fun hc =>
    E.slices R K hr hr₂ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have c7 : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → ∀ n < r.address.length, r.address.take (n+1) ≠ [0] →
      ∃ s s', P1302.childStep (stages x h (ω,u) j).x ((stages x h (ω,u) j).addr i (n+1)) = some s ∧ P1302.childStep (late y h' ω' l' w₀ K w j).x ((late y h' ω' l' w₀ K w j).addr i (n+1)) = some s' ∧
      ∀ (i' : ℕ) (r' : MosaicRequest), (mosaicRequests h)[i']? = some r' → (P866.moves r' = true ∧ r'.address = r.address.take n) →
        (s ≤ (stages x h (ω,u) j).first i' ↔ s' ≤ (late y h' ω' l' w₀ K w j).first i') ∧ ((stages x h (ω,u) j).first i' ≤ s ↔ (late y h' ω' l' w₀ K w j).first i' ≤ s') ∧
        ((stages x h (ω,u) j).last i' ≤ s ↔ (late y h' ω' l' w₀ K w j).last i' ≤ s') :=
    req_ev fun i r hr => nat_ev fun n hn => skip fun h0 => by
      obtain ⟨r',hr'⟩ := E.partner hr
      obtain ⟨b,I,I',hb,T,g1,g2⟩ := E.birth K hr hr' hn h0
      have k := req_ev (w₀ := w₀) (h := h) fun i₂ r₂ hr₂ => skip (A := P866.moves r₂ = true ∧ r₂.address = r.address.take n) fun ⟨hv,ha⟩ => by
        obtain ⟨t1,t2⟩ := E.tick K hr₂ hv (by rw [ha]; exact hb)
        exact both (E.tied_order T t1) (both (E.tied_order t1 T) (E.tied_order t2 T))
      filter_upwards [k] with w k
      filter_upwards [k,g1,g2] with j k g1 g2
      refine ⟨I j,I' j,?_,?_,k⟩
      · rw [addr_eq (S := stages x h (ω,u) j) hr]; exact g1
      · rw [addr_eq (S := late y h' ω' l' w₀ K w j) hr']; exact g2
  filter_upwards [c1,c2,c3,c4,c5,c6,c7] with w c1 c2 c3 c4 c5 c6 c7
  filter_upwards [c1,c2,c3,c4,c5,c6,c7] with j c1 c2 c3 c4 c5 c6 c7
  refine ⟨fun i r n hr hn => c1 i r hr n (Nat.lt_succ_of_le hn),c2,fun i r hr hv => ?_,fun i i' r r' hr hr' hv hv' ha => c4 i r hr i' r' hr' ⟨hv,hv',ha⟩,fun i r b hr hc => ?_,
    fun i i' r r' hr hr' hc hc' hm ha => c6 i r hr i' r' hr' ⟨hc,hc',hm,ha⟩,fun i r n hr hn h0 => ?_⟩
  · have := c3 i r hr hv
    simpa only [Nat.le_zero] using this
  · cases b
    · exact (c5 i r hr hc).1
    · exact (c5 i r hr hc).2
  · rw [addr_eq (S := stages x h (ω,u) j) hr] at h0
    obtain ⟨s,s',g1,g2,g3⟩ := c7 i r hr n hn h0
    refine ⟨s,s',g1,g2,fun i' r' hr' hv ha => g3 i' r' hr' ⟨hv,?_⟩⟩
    rw [ha, addr_eq (S := stages x h (ω,u) j) hr]
end Env
end
end CriticalFK.P2110
