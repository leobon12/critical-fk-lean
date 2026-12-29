import CriticalFK.P2067Transfer
import CriticalFK.P2031First

/-! P2284, part 1 (deterministic). Two trees v, v' whose first m addresses show the same nodes in units with the ratio t (`P2031.FirstAt`) and whose rings run alike (`Tie`). The list q is kept, only the bands of the clocks
are replaced by the band (0,N) (`listTo`). If the marks u' of v' stand at the times of the marks u of v, divided by t, then every request cuts out the same set in v' as in v (`shape_to`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2284
open I01 P701 P598 P1995 P1996 P2067
open P2031 (FirstAt born_first span_first rim_perim)

/-! ### The new list -/

/-- A mark on a clock gets the band (0,N). -/
def timeTo (N : ℕ) : MosaicTime → MosaicTime
  | .mark _ _ k => .mark 0 N k
  | t => t

def requestTo (N : ℕ) : MosaicRequest → MosaicRequest
  | .sweep A t s => .sweep A (timeTo N t) (timeTo N s)
  | .terminal A t => .terminal A (timeTo N t)
  | r => r

/-- The request cuts a clock. -/
def onClock : MosaicRequest → Bool
  | .sweep _ _ _ | .terminal _ _ => true
  | _ => false

def listTo (N : ℕ) (q : MosaicRequests) : MosaicRequests := q.map (requestTo N)

variable {N : ℕ} {q : MosaicRequests}

theorem to_address (r : MosaicRequest) : (requestTo N r).address = r.address := by cases r <;> rfl
theorem to_jump (r : MosaicRequest) : jumpOf (requestTo N r) = jumpOf r := by cases r <;> rfl
theorem to_isJump (r : MosaicRequest) : (requestTo N r).isJump = r.isJump := by cases r <;> rfl
theorem to_axis (k : ℕ) (r : MosaicRequest) : (markAxis k (requestTo N r)) = markAxis k r := by cases r <;> rfl
theorem to_ring (r : MosaicRequest) : P1823.isRing (requestTo N r) = P1823.isRing r := by cases r <;> rfl
theorem to_cut (r : MosaicRequest) : P1752.isCut (requestTo N r) = P1752.isCut r := by cases r <;> rfl
theorem to_clock (r : MosaicRequest) : onClock (requestTo N r) = onClock r := by cases r <;> rfl
theorem to_central (r : MosaicRequest) : P873.IsCentral (requestTo N r) ↔ P873.IsCentral r := by cases r <;> simp [P873.IsCentral, requestTo]
theorem to_times (r : MosaicRequest) : (requestTo N r).times = if onClock r = true then r.times.map (timeTo N) else r.times := by cases r <;> rfl

theorem sameTime_refl (t : MosaicTime) : SameTime t t := by cases t <;> simp [SameTime]
theorem sameTime_to (t : MosaicTime) : SameTime t (timeTo N t) := by cases t <;> simp [SameTime, timeTo]
theorem same_to (r : MosaicRequest) : SameRequest r (requestTo N r) := by
  cases r <;> simp [SameRequest, requestTo, sameTime_to, sameTime_refl]

theorem list_get (i : ℕ) : (listTo N q)[i]? = (q[i]?).map (requestTo N) := List.getElem?_map
theorem list_at {i : ℕ} {r : MosaicRequest} (h : q[i]? = some r) : (listTo N q)[i]? = some (requestTo N r) := by rw [list_get, h]; rfl
theorem list_back {i : ℕ} {r' : MosaicRequest} (h : (listTo N q)[i]? = some r') : ∃ r, q[i]? = some r ∧ r' = requestTo N r := by
  rw [list_get] at h
  obtain ⟨r,h1,h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨r,h1,h2.symm⟩

theorem mark_to {t : MosaicTime} {a b : ℚ} {k : ℕ} (h : timeTo N t = .mark a b k) : a = 0 ∧ b = N ∧ ∃ a' b', t = .mark a' b' k := by
  cases t <;> simp only [timeTo, reduceCtorEq, MosaicTime.mark.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨rfl,rfl,_,_,rfl⟩

theorem form_to : SameForm q (listTo N q) := by
  refine ⟨List.length_map ..,fun i r r' h h' => ?_,fun i j r s r' s' h g h' g' n _ l _ => ?_⟩
  · obtain rfl := Option.some.inj ((list_at h).symm.trans h')
    rw [to_address]; exact ⟨same_to r,rfl,rfl⟩
  · obtain rfl := Option.some.inj ((list_at h).symm.trans h')
    obtain rfl := Option.some.inj ((list_at g).symm.trans g')
    rw [to_address, to_address]

theorem names_to : (listTo N q).map MosaicRequest.address = q.map MosaicRequest.address := by
  unfold listTo; rw [List.map_map]; exact List.map_congr_left fun r _ => to_address r

theorem cut_to (h : CutOnce q) : CutOnce (listTo N q) := by
  obtain ⟨κ,k0,hκ⟩ := h
  refine ⟨κ,k0,fun n s ho => hκ n s ?_⟩
  obtain ⟨r',h1,h2,h3⟩ := ho
  obtain ⟨r,hr,rfl⟩ := List.mem_map.1 h1
  exact ⟨r,hr,fun h => h2 ((to_central r).2 h),by rwa [to_address] at h3⟩

theorem free_to (h : CutFree q) : CutFree (listTo N q) := by
  intro i j a t r' h1 h2 hc hij
  obtain ⟨r₀,g1,e1⟩ := list_back h1
  obtain ⟨r₁,g2,rfl⟩ := list_back h2
  cases r₀ <;> simp only [requestTo, reduceCtorEq, MosaicRequest.terminal.injEq] at e1
  obtain ⟨rfl,-⟩ := e1
  exact h i j _ _ r₁ g1 g2 (by rwa [to_cut] at hc) hij

/-! ### Two trees -/

/-- The first m addresses and their rings are the same, in units with the ratio t. -/
structure Tie (m : ℕ) (t : ℝ) (z a : ℂ) (v v' : SurfaceInput) (ρ ρ' : S12.Address → ℝ → ST1.Sphere) : Prop where
  first : ∀ b, Encodable.encode b < m → FirstAt t z a v v' b
  rings : ∀ d, Encodable.encode d < m → (d = [] ∨ ∃ p, nodeAt v d = some p ∧ p.2.1 = true) → ∀ s ∈ Icc (0 : ℝ) 1, affineSphere z a (ρ' d s) = ρ d s

variable {m : ℕ} {t : ℝ} {z a : ℂ} {v v' : SurfaceInput} {ρ ρ' : S12.Address → ℝ → ST1.Sphere} {b : S12.Address}

/-- The time s of v on the clock of v'. -/
def ahead (t : ℝ) (s : ℝ≥0) : ℝ≥0 := t.toNNReal⁻¹ * s

theorem ahead_back (ht : 0 < t) (s : ℝ≥0) : t.toNNReal * ahead t s = s := time_back ht s
theorem ahead_coe (ht : 0 < t) (s : ℝ≥0) : (ahead t s : ℝ) = t⁻¹ * s := by
  unfold ahead; rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ ht.le]
theorem ahead_lt (ht : 0 < t) {s s' : ℝ≥0} (h : s < s') : ahead t s < ahead t s' := mul_lt_mul_of_pos_left h (inv_pos.2 (Real.toNNReal_pos.2 ht))

theorem born_ahead (ht : 0 < t) (H : FirstAt t z a v v' b) (i : ℕ) (k : Fin 2) (τ : ℝ≥0) : BornAt v' b i k (ahead t τ) ↔ BornAt v b i k τ := by
  rw [born_first ht H, ahead_back ht]

theorem alive_ahead (ht : 0 < t) (H : FirstAt t z a v v' b) {s : ℝ≥0} (h : Alive v b s) : Alive v' b (ahead t s) := by
  obtain ⟨p,p',h1,h2,h3⟩ := H.node
  obtain ⟨q,q1,q2⟩ := h
  cases Option.some.inj (q1.symm.trans h1)
  have e : lifeOf p' = lifeOf (convertNode t p) := show lifeOf (P1899.noArea p') = lifeOf (P1899.noArea (convertNode t p)) by rw [h3]
  exact ⟨p',h2,e ▸ (life_unit ht _ _).2 (by rwa [ahead_back ht])⟩

theorem span_ahead (ht : 0 < t) (ha : a ≠ 0) (H : FirstAt t z a v v' b) (s u : ℝ≥0) : span v' b (ahead t s) (ahead t u) = affineSphere z a ⁻¹' span v b s u := by
  rw [span_first ht ha H, ahead_back ht, ahead_back ht]

theorem rest_ahead (ht : 0 < t) (ha : a ≠ 0) (H : FirstAt t z a v v' b) (s : ℝ≥0) : rest .marks v' b (ahead t s) = affineSphere z a ⁻¹' rest .marks v b s := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have e : {i | ∃ k τ, BornAt v' b i k τ ∧ ahead t s < τ} = {i | ∃ k τ, BornAt v b i k τ ∧ s < τ} := by
    ext i
    constructor
    · rintro ⟨k,τ,h1,h2⟩
      refine ⟨k,_,(born_first ht H _ _ _).1 h1,?_⟩
      have := mul_lt_mul_of_pos_left h2 hT
      rwa [ahead_back ht] at this
    · rintro ⟨k,τ,h1,h2⟩
      exact ⟨k,_,(born_ahead ht H _ _ _).2 h1,ahead_lt ht h2⟩
  unfold rest
  rw [e, ← P1991.move_coe ha, Homeomorph.preimage_closure, preimage_iUnion₂]
  exact congrArg closure (iUnion₂_congr fun i _ => by rw [P1991.move_coe ha]; exact (H.kid i).1)

theorem tip_ahead (ht : 0 < t) (ha : a ≠ 0) (H : FirstAt t z a v v' b) (τ : ℝ≥0) : tip v' b (ahead t τ) = affineSphere z a ⁻¹' tip v b τ := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  unfold tip
  rw [preimage_iInter₂]
  refine Subset.antisymm (subset_iInter₂ fun s hs => ?_) (subset_iInter₂ fun s hs => ?_)
  · rw [← span_ahead ht ha H s τ]
    exact biInter_subset_of_mem (show ahead t s ∈ {s | s < ahead t τ} from ahead_lt ht hs)
  · have h1 := mul_lt_mul_of_pos_left (show s < ahead t τ from hs) hT
    rw [ahead_back ht] at h1
    rw [span_first ht ha H, ahead_back ht]
    exact biInter_subset_of_mem (show t.toNNReal * s ∈ {s | s < τ} from h1)

/-! ### Names -/

theorem picks_ahead (ht : 0 < t) (H : FirstAt t z a v v' b) {face : Bool} {cut : ℝ} {rank n : ℕ} (h : Picks v b face cut rank n) : Picks v' b face (t⁻¹ * cut) rank n := by
  have big : ∀ i τ, (∃ k c, BornAt v' b i k (ahead t τ) ∧ nodeAt v' (kid b i) = some c ∧ c.2.1 = face ∧ t⁻¹ * cut < perimOf c) ↔
      ∃ k c, BornAt v b i k τ ∧ nodeAt v (kid b i) = some c ∧ c.2.1 = face ∧ cut < perimOf c := by
    intro i τ
    obtain ⟨-,c,c',h1,h2,h3⟩ := H.kid i
    have e1 : c'.2.1 = c.2.1 := show (signOf c').1 = (signOf c).1 by rw [h3.2.1]
    have e2 := rim_perim h3
    have e3 : t⁻¹ * cut < perimOf c' ↔ cut < perimOf c := by rw [e2]; exact mul_lt_mul_iff_right₀ (inv_pos.2 ht)
    constructor
    · rintro ⟨k,d,g1,g2,g3,g4⟩
      cases Option.some.inj (h2.symm.trans g2)
      exact ⟨k,c,(born_ahead ht H _ _ _).1 g1,h1,e1.symm.trans g3,e3.1 g4⟩
    · rintro ⟨k,d,g1,g2,g3,g4⟩
      cases Option.some.inj (h1.symm.trans g2)
      exact ⟨k,c',(born_ahead ht H _ _ _).2 g1,h2,e1.trans g3,e3.2 g4⟩
  obtain ⟨τ,h1,h2⟩ := h
  refine ⟨ahead t τ,(big n τ).2 h1,?_⟩
  rw [← h2]
  congr 1
  ext i
  constructor
  · rintro ⟨σ,s1,s2⟩
    have e : σ = ahead t (t.toNNReal * σ) := (inv_mul_cancel_left₀ (Real.toNNReal_pos.2 ht).ne' σ).symm
    have s3 := mul_lt_mul_of_pos_left s1 (Real.toNNReal_pos.2 ht)
    rw [ahead_back ht] at s3
    exact ⟨_,s3,(big i _).1 (e ▸ s2)⟩
  · rintro ⟨σ,s1,s2⟩
    exact ⟨_,ahead_lt ht s1,(big i σ).2 s2⟩

theorem unit_ahead (ht : 0 < t) (H : FirstAt t z a v v' []) : unitOf v' = t⁻¹ * unitOf v := by
  obtain ⟨p,p',h1,h2,h3⟩ := H.node
  have e : perimOf p' = perimOf (convertNode t p) := show perimOf (P1899.noArea p') = perimOf (P1899.noArea (convertNode t p)) by rw [h3]
  unfold unitOf
  rw [h1, h2]
  exact e.trans (perim_unit ht p)

theorem step_ahead (ht : 0 < t) (H₀ : FirstAt t z a v v' []) (H : FirstAt t z a v v' b) {i : ℕ} {d : S12.Address} (h : Step v b i d) : Step v' b i d := by
  obtain ⟨face,κ,rank,n,h1,h2,h3,h4⟩ := h
  refine ⟨face,κ,rank,n,h1,h2,?_,h4⟩
  have := picks_ahead ht H h3
  rwa [unit_ahead ht H₀, ← mul_assoc, mul_comm (κ : ℝ), mul_assoc]

/-- **The names of callers stay.** -/
theorem name_ahead (ht : 0 < t) (F : TreeFine v) (T : Tie m t z a v v' ρ ρ') (A : S12.Address) : ∀ b, A ∈ Named m v → TreeName v A b → TreeName v' A b := by
  induction A using List.reverseRecOn with
  | nil => exact fun b _ h => h
  | append_singleton A i ih =>
    intro b hA hb
    obtain ⟨c,h1,h2⟩ := name_snoc.1 hb
    have hc := Named.name F (Named.init hA) h1
    refine name_snoc.2 ⟨c,ih c (Named.init hA) h1,?_⟩
    have h0 : Encodable.encode ([] : S12.Address) < m := (Nat.zero_le _).trans_lt hc
    unfold Letter at h2 ⊢
    split_ifs at h2 ⊢ with hn
    · cases i with
      | zero => exact h2
      | succ i => exact step_ahead ht (T.first _ h0) (T.first _ h0) h2
    · exact step_ahead ht (T.first _ h0) (T.first _ hc) h2

/-! ### Shapes -/

/-- The marks u' stand at the times of u on the clocks of v', and at the same places of the rings; the ranks l' select the same children. -/
structure Moved (m : ℕ) (t : ℝ) (v v' : SurfaceInput) (N : ℕ) (q : MosaicRequests) (u u' : MosaicMarks) : Prop where
  clock : ∀ r ∈ q, onClock r = true → ∀ lo hi k, MosaicTime.mark lo hi k ∈ r.times → mosaicTime u' (.mark 0 N k) = t⁻¹ * mosaicTime u (.mark lo hi k)
  ring : ∀ r ∈ q, onClock r = false → ∀ lo hi k, MosaicTime.mark lo hi k ∈ r.times → mosaicTime u' (.mark lo hi k) = mosaicTime u (.mark lo hi k)
  jump : ∀ (i : ℕ) (r : MosaicRequest) (face : Bool) (ε : ℚ), q[i]? = some r → jumpOf r = some (face,ε) → 0 < ε → ∀ b n, TreeName v r.address b → Encodable.encode b < m → Picks v b face ε (u.2[i]?.getD 0) n → Picks v' b face ε (u'.2[i]?.getD 0) n

variable {u u' : MosaicMarks}

theorem jump_to (ht : 0 < t) (T : Tie m t z a v v' ρ ρ') (M : Moved m t v v' N q u u') (hb : Encodable.encode b < m) {i : ℕ} {A : S12.Address} {n k τ} (hA : TreeName v A b)
    (h : JumpIs v q u i A b n k τ) : JumpIs v' (listTo N q) u' i A b n k (ahead t τ) := by
  obtain ⟨r,face,ε,h1,rfl,h3,h4,h5,h6⟩ := h
  exact ⟨_,face,ε,list_at h1,to_address r,by rw [to_jump]; exact h3,h4,M.jump i r face ε h1 h3 h4 b n hA hb h5,(born_ahead ht (T.first b hb) _ _ _).2 h6⟩

theorem clock_to (ht : 0 < t) (T : Tie m t z a v v' ρ ρ') (M : Moved m t v v' N q u u') (hb : Encodable.encode b < m) {r : MosaicRequest} (hr : r ∈ q) (hc : onClock r = true) {A : S12.Address}
    (hA : TreeName v A b) {late : Bool} {c : MosaicTime} (hm : c ∈ r.times) {s : ℝ≥0} (h : CutAt v q u A b late c s) : CutAt v' (listTo N q) u' A b late (timeTo N c) (ahead t s) := by
  have hT : (0 : ℝ≥0) < t.toNNReal⁻¹ := inv_pos.2 (Real.toNNReal_pos.2 ht)
  cases c with
  | start => exact ⟨h.1,by rw [h.2]; exact mul_zero _⟩
  | stop => exact h
  | mark lo hi k =>
    obtain ⟨h1,h2,h3⟩ := h
    exact ⟨by rw [M.clock r hr hc lo hi k hm, ahead_coe ht, h1],mul_pos hT h2,fun n l hb' => h3 n l ((born_ahead ht (T.first b hb) _ _ _).1 hb')⟩
  | beforeJump j => obtain ⟨h1,n,k,h2⟩ := h; exact ⟨h1,n,k,jump_to ht T M hb hA h2⟩
  | afterJump j => obtain ⟨h1,n,k,h2⟩ := h; exact ⟨h1,n,k,jump_to ht T M hb hA h2⟩

theorem ring_to (M : Moved m t v v' N q u u') {r : MosaicRequest} (hr : r ∈ q) (hc : onClock r = false) {c : MosaicTime} (hm : c ∈ r.times) {s : ℝ} (h : RingCut u c s) :
    RingCut u' c s ∧ s ∈ Icc (0 : ℝ) 1 := by
  cases c with
  | start => rw [show s = 0 from h]; exact ⟨rfl,by simp⟩
  | stop => rw [show s = 1 from h]; exact ⟨rfl,by simp⟩
  | mark lo hi k => obtain ⟨h1,h2,h3⟩ := h; exact ⟨⟨by rw [M.ring r hr hc lo hi k hm]; exact h1,h2,h3⟩,h2.le,h3.le⟩
  | beforeJump j => exact h.elim
  | afterJump j => exact h.elim

theorem arc_to (ha : a ≠ 0) {d : S12.Address} (h : ∀ s ∈ Icc (0 : ℝ) 1, affineSphere z a (ρ' d s) = ρ d s) {c c' : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1) :
    affineSphere z a ⁻¹' (ρ d '' Icc c c') = ρ' d '' Icc c c' := by
  have e : ρ d '' Icc c c' = affineSphere z a '' (ρ' d '' Icc c c') := by
    rw [image_image]; exact image_congr fun s hs => (h s ⟨hc.1.trans hs.1,hs.2.trans hc'.2⟩).symm
  rw [e, ← P1991.move_coe ha]
  exact preimage_image_eq _ (P1991.move z a ha).injective

/-- **The same sets are cut out.** -/
theorem shape_to (ht : 0 < t) (ha : a ≠ 0) (F : TreeFine v) (T : Tie m t z a v v' ρ ρ') (M : Moved m t v v' N q u u') (hB : Below m v q u) (hb : Encodable.encode b < m) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r)
    (hA : TreeName v r.address b) {S : Set ST1.Sphere} (h : Shape v ρ q u i b S r) : Shape v' ρ' (listTo N q) u' i b (affineSphere z a ⁻¹' S) (requestTo N r) := by
  have H := T.first b hb
  have hr := List.mem_of_getElem? hi
  have face : ∀ {A n k τ}, A = r.address → (jumpOf r).map Prod.fst = some true → JumpIs v q u i A b n k τ → ∀ s ∈ Icc (0 : ℝ) 1, affineSphere z a (ρ' (kid b n) s) = ρ (kid b n) s := by
    rintro _ n k τ rfl hf hj
    obtain ⟨r₀,f,ε,h1,-,h3,h4,h5,h6⟩ := hj
    cases Option.some.inj (hi.symm.trans h1)
    rw [h3] at hf
    obtain rfl : f = true := Option.some.inj hf
    obtain ⟨b',n',g1,g2,g3⟩ := (hB i r hi).2 _ ε h3
    obtain rfl := name_unique F _ hA g1
    obtain rfl := picks_unique F (by exact_mod_cast h4) h5 g2
    obtain ⟨-,⟨-,c,-,c1,c2,-⟩,-⟩ := h5
    exact T.rings _ g3 (.inr ⟨c,c1,c2⟩)
  cases r with
  | fresh A => rw [show S = ∅ from h]; exact preimage_empty
  | sweep A c c' =>
    obtain ⟨s,s',h1,h2,h3,h4,rfl⟩ := h
    exact ⟨_,_,clock_to ht T M hb hr rfl hA (by simp [MosaicRequest.times]) h1,clock_to ht T M hb hr rfl hA (by simp [MosaicRequest.times]) h2,ahead_lt ht h3,alive_ahead ht H h4,(span_ahead ht ha H s s').symm⟩
  | terminal A c =>
    obtain ⟨s,h1,h2,rfl⟩ := h
    exact ⟨_,clock_to ht T M hb hr rfl hA (by simp [MosaicRequest.times]) h1,alive_ahead ht H h2,(rest_ahead ht ha H s).symm⟩
  | bridge A ε =>
    obtain ⟨n,k,τ,h1,rfl⟩ := h
    exact ⟨n,k,_,jump_to ht T M hb hA h1,(tip_ahead ht ha H τ).symm⟩
  | face A ε =>
    obtain ⟨n,k,τ,h1,rfl⟩ := h
    exact ⟨n,k,_,jump_to ht T M hb hA h1,arc_to ha (face rfl rfl h1) (by simp) (by simp)⟩
  | chunk A ε c c' =>
    obtain ⟨n,k,τ,s,s',h1,h2,h3,h4,rfl⟩ := h
    obtain ⟨r1,r2⟩ := ring_to M hr rfl (by simp [MosaicRequest.times]) h2
    obtain ⟨r3,r4⟩ := ring_to M hr rfl (by simp [MosaicRequest.times]) h3
    exact ⟨n,k,_,s,s',jump_to ht T M hb hA h1,r1,r3,h4,arc_to ha (face rfl rfl h1) r2 r4⟩
  | central c c' =>
    obtain ⟨s,s',h2,h3,h4,rfl⟩ := h
    obtain rfl : b = [] := hA
    obtain ⟨r1,r2⟩ := ring_to M hr rfl (by simp [MosaicRequest.times]) h2
    obtain ⟨r3,r4⟩ := ring_to M hr rfl (by simp [MosaicRequest.times]) h3
    exact ⟨s,s',r1,r3,h4,arc_to ha (T.rings [] hb (.inl rfl)) r2 r4⟩

end CriticalFK.P2284
#print axioms CriticalFK.P2284.shape_to
