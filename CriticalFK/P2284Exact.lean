import CriticalFK.P2284Marks
import CriticalFK.P2067Final
import CriticalFK.P2031Known
import CriticalFK.P2030Plan

/-! P2284, part 3: **one list cuts both** (`Gap1_of : P2030.Gap1`). `exact_of`: the list with the new bands, with the new marks, cuts y into the pieces of x (`P1995.Exact`), by the one-surface theorems of P2135, P2136, P2137
and `shape_to`. It is used for (x,x) with t = 1 and for (x,y) with t = 2^(-i), with one N. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2284
open I01 P701 P598 P1995 P1996 P2067
open P1899 (ratio size)
open P2031 (FirstAt rim_perim)

/-- All cuts of the requests of a chart lie inside of their bands. -/
theorem interior_of {x : PalmSample} {P : ℝ} {h : ℕ} {u : MosaicMarks} (H : finiteMosaicAdmissible x P h u) : ∀ r ∈ mosaicRequests h, ∀ c ∈ r.times, c.Interior u := by
  intro r hr c hc
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 hr
  have hv := (H.2.1 _ (List.mem_of_getElem? (P1159.piece_at (x := x) (P := P) (m := u) hi))).2.2.2
  cases r <;> simp only [MosaicRequest.times, List.mem_cons, List.not_mem_nil, or_false] at hc
  · obtain ⟨h1,h2,-⟩ := hv
    obtain rfl | rfl := hc
    exacts [h1.1,h2.1]
  · obtain ⟨h1,h2,-⟩ := P2135.chunk_cuts (H.2.1 _ (List.mem_of_getElem? (P1159.piece_at (x := x) (P := P) (m := u) hi)))
    obtain rfl | rfl := hc
    exacts [h1,h2]
  · obtain ⟨h1,h2,-⟩ := hv
    obtain rfl | rfl := hc
    exacts [h1,h2]
  · obtain ⟨h1,-⟩ := hv
    subst hc; exact h1.1

theorem clock_axis (k : ℕ) (r : MosaicRequest) : (markAxis k r).1 = 0 ↔ onClock r = true := by cases r <;> simp [markAxis, onClock]

/-- New ranks on the axes. -/
def axisTo (R : S12.Address → Bool → ℚ → ℕ → ℕ) (ax : ℕ × S12.Address × ℚ × ℕ) : ℕ × S12.Address × ℚ × ℕ :=
  if ax.1 = 1 then (1,ax.2.1,ax.2.2.1,R ax.2.1 true ax.2.2.1 ax.2.2.2) else ax

/-- The ranks l' are the ranks l, changed by R. -/
structure Ranks (q : MosaicRequests) (R : S12.Address → Bool → ℚ → ℕ → ℕ) (l l' : List ℕ) : Prop where
  length : l'.length = q.length
  plain : ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → r.isJump = false → l'[i]? = some 0
  jump : ∀ (i : ℕ) (r : MosaicRequest) (face : Bool) (ε : ℚ), q[i]? = some r → jumpOf r = some (face,ε) → l'[i]?.getD 0 = R r.address face ε (l[i]?.getD 0)

theorem shape_marks {q : MosaicRequests} {N : ℕ} {u : MosaicMarks} {R l'} (hs : marksHaveShape q u) (hR : Ranks q R u.2 l') (w : Seeds) : marksHaveShape (listTo N q) (w,l') := by
  have ax : ∀ {i : ℕ} {r : MosaicRequest}, q[i]? = some r → markAxis (l'[i]?.getD 0) r = axisTo R (markAxis (u.2[i]?.getD 0) r) := fun {i r} h => by
    cases r with
    | chunk A ε c c' =>
      have := hR.jump i _ true ε h rfl
      show (1,A,ε,l'[i]?.getD 0) = (1,A,ε,R A true ε (u.2[i]?.getD 0))
      rw [this]; rfl
    | _ => simp [markAxis, axisTo]
  refine ⟨by rw [listTo, List.length_map]; exact hR.length,fun i r' h' hj => ?_,fun i j r' s' h' g' a b a' b' k h1 h2 => ?_⟩
  · obtain ⟨r,h,rfl⟩ := list_back h'
    exact hR.plain i r h (by rwa [to_isJump] at hj)
  · obtain ⟨r,h,rfl⟩ := list_back h'
    obtain ⟨s,g,rfl⟩ := list_back g'
    rw [to_axis, to_axis, show (w,l').2 = l' from rfl, ax h, ax g]
    rw [to_times] at h1 h2
    split_ifs at h1 h2 with c1 c2 c2
    · obtain ⟨c,m1,e1⟩ := List.mem_map.1 h1
      obtain ⟨c',m2,e2⟩ := List.mem_map.1 h2
      obtain ⟨rfl,rfl,a1,b1,rfl⟩ := mark_to e1
      obtain ⟨rfl,rfl,a2,b2,rfl⟩ := mark_to e2
      exact ⟨rfl,rfl,congrArg _ (hs.2.2 i j r s h g _ _ _ _ k m1 m2).2.2⟩
    · obtain ⟨c,m1,e1⟩ := List.mem_map.1 h1
      obtain ⟨-,-,a1,b1,rfl⟩ := mark_to e1
      have e := (hs.2.2 i j r s h g _ _ _ _ k m1 h2).2.2
      exact absurd ((clock_axis _ s).1 (e ▸ (clock_axis _ r).2 c1)) c2
    · obtain ⟨c,m2,e2⟩ := List.mem_map.1 h2
      obtain ⟨-,-,a2,b2,rfl⟩ := mark_to e2
      have e := (hs.2.2 i j r s h g _ _ _ _ k h1 m2).2.2
      exact absurd ((clock_axis _ r).1 (e.symm ▸ (clock_axis _ s).2 c2)) c1
    · obtain ⟨e1,e2,e3⟩ := hs.2.2 i j r s h g _ _ _ _ k h1 h2
      exact ⟨e1,e2,congrArg _ e3⟩

section Cut
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- What one surface shows at a sample (`P2067.Gap2`, `P2067.Gap3`). -/
structure Shown (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  callers : ∀ A b, TreeName (surfaceInput x ω) A b → callerAt x ω A = rest .marks (surfaceInput x ω) b 0
  pieces : ∀ (h : ℕ) (u : MosaicMarks) (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → ∀ b, TreeName (surfaceInput x ω) r.address b →
    (P1823.isRing r = false → ∀ ρ S, Shape (surfaceInput x ω) ρ (mosaicRequests h) u i b S r → pieceAt x h (ω,u) i = S) ∧
    ∀ n k τ, JumpIs (surfaceInput x ω) (mosaicRequests h) u i r.address b n k τ → jumpAt x h (ω,u) i = rest .marks (surfaceInput x ω) (kid b n) 0
  rings : ∀ D V, Toured (surfaceInput x ω) D V → ∀ (h : ℕ) (u : MosaicMarks) (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r → P1823.isRing r = true →
    ∀ b, TreeName (surfaceInput x ω) r.address b → ∀ S, Shape (surfaceInput x ω) (ringPath (surfaceInput x ω) D V) (mosaicRequests h) u i b S r → pieceAt x h (ω,u) i = S

theorem Shown.piece {x : RawSurfaceData Ω} {ω : Ω} (H : Shown x ω) {D V} (T : Toured (surfaceInput x ω) D V) {h : ℕ} {u : MosaicMarks} {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r)
    {b : S12.Address} (hb : TreeName (surfaceInput x ω) r.address b) {S} (hS : Shape (surfaceInput x ω) (ringPath (surfaceInput x ω) D V) (mosaicRequests h) u i b S r) : pieceAt x h (ω,u) i = S := by
  cases hk : P1823.isRing r with
  | false => exact (H.pieces h u i r hr b hb).1 hk _ S hS
  | true => exact H.rings D V T h u i r hr hk b hb S hS

variable {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {ω : Ω} {ω' : Ω'} {m N : ℕ} {t : ℝ} {z a : ℂ} {e : LocalChartType} {u : MosaicMarks}

/-- **The new list cuts y into the pieces of x.** -/
theorem exact_of (ht : 0 < t) (ha : a ≠ 0) (F : TreeFine (surfaceInput x ω)) (X : Shown x ω) (Y : Shown y ω') {D D' V V'} (TV : Toured (surfaceInput x ω) D V) (TV' : Toured (surfaceInput y ω') D' V')
    (T : Tie m t z a (surfaceInput x ω) (surfaceInput y ω') (ringPath (surfaceInput x ω) D V) (ringPath (surfaceInput y ω') D' V'))
    (hB : P1995.Below m (surfaceInput x ω) (mosaicRequests e.1.key.requests) u) (hs : marksHaveShape (mosaicRequests e.1.key.requests) u)
    (hI : ∀ r ∈ mosaicRequests e.1.key.requests, ∀ c ∈ r.times, c.Interior u) (hcut : CutOnce (mosaicRequests e.1.key.requests)) (hfree : CutFree (mosaicRequests e.1.key.requests))
    (hS : ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests e.1.key.requests)[i]? = some r → ∀ b, TreeName (surfaceInput x ω) r.address b → ∀ ρ, ∃ S, Shape (surfaceInput x ω) ρ (mosaicRequests e.1.key.requests) u i b S r)
    (hu : ∀ key, u.1 key ∈ Ioo (0 : ℝ) 1) (hN : 0 < N)
    (hT : ∀ r ∈ mosaicRequests e.1.key.requests, onClock r = true → ∀ lo hi k, MosaicTime.mark lo hi k ∈ r.times → t⁻¹ * mosaicTime u (.mark lo hi k) < N)
    {R : S12.Address → Bool → ℚ → ℕ → ℕ} {l' : List ℕ} (hR : Ranks (mosaicRequests e.1.key.requests) R u.2 l')
    (hP : ∀ A b face (ε : ℚ) rank n, TreeName (surfaceInput x ω) A b → Encodable.encode b < m → 0 < ε → Picks (surfaceInput x ω) b face ε rank n → Picks (surfaceInput y ω') b face ε (R A face ε rank) n) :
    Exact x y z a e (ω,u) ω' (Encodable.encode (listTo N (mosaicRequests e.1.key.requests))) l' (seedsTo (mosaicRequests e.1.key.requests) N t⁻¹ u.1) := by
  set q := mosaicRequests e.1.key.requests with hq
  set v := surfaceInput x ω with hv
  set v' := surfaceInput y ω' with hv'
  set w := seedsTo q N t⁻¹ u.1 with hw
  have eq' : mosaicRequests (Encodable.encode (listTo N q)) = listTo N q := by simp [mosaicRequests]
  have cube : ∀ key, w key ∈ Ioo (0 : ℝ) 1 := seeds_cube hs hN hu fun r hr hc lo hi k hm => by
    obtain ⟨h1,-,h2,-⟩ := hI r hr _ hm
    exact ⟨mul_pos (inv_pos.2 ht) (h1.trans_lt h2),hT r hr hc lo hi k hm⟩
  have M : Moved m t v v' N q u (w,l') := by
    refine ⟨fun r hr hc lo hi k hm => clock_time hs hN hr hc hm (hI r hr _ hm).2.1 l',fun r hr hc lo hi k hm => ?_,fun i r face ε h h1 h2 b n h3 h4 h5 => ?_⟩
    · simp only [mosaicTime]; rw [hw, ring_seed hs hr hc hm]
    · rw [show (w,l').2 = l' from rfl, hR.jump i r face ε h h1]; exact hP _ b face ε _ n h3 h4 h2 h5
  have named : ∀ {i : ℕ} {r : MosaicRequest}, q[i]? = some r → ∃ b, TreeName v r.address b ∧ Encodable.encode b < m := fun {i r} h => by
    obtain ⟨b,b1,b2⟩ := (hB i r h).1 _ le_rfl
    rw [List.take_length] at b1
    exact ⟨b,b1,b2⟩
  have name' : ∀ {i : ℕ} {r : MosaicRequest} {b}, q[i]? = some r → TreeName v r.address b → TreeName v' (requestTo N r).address b := fun {i r b} h hb => by
    rw [to_address]; exact name_ahead ht F T _ b (hB i r h).1 hb
  have left0 : ∀ b, Encodable.encode b < m → rest .marks v' b 0 = affineSphere z a ⁻¹' rest .marks v b 0 := fun b hb => by
    have := rest_ahead ht ha (T.first b hb) 0
    rwa [show ahead t 0 = 0 from mul_zero _] at this
  refine ⟨by rw [eq']; exact form_to,by rw [eq']; exact shape_marks hs hR w,?_,cube,fun i => ?_,fun i r h hj => ?_,fun i r r' h h' n hn => ?_,by rw [eq']; exact cut_to hcut,by rw [eq']; exact free_to hfree⟩
  · rw [eq']
    intro r' hr' c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hr'
    rw [to_times] at hc
    split_ifs at hc with ho
    · obtain ⟨c,-,rfl⟩ := List.mem_map.1 hc
      cases c with
      | mark lo hi k =>
        have h1 : (0 : ℝ) < N := by exact_mod_cast hN
        obtain ⟨h2,h3⟩ := cube (4,[],k)
        refine ⟨by simp,by exact_mod_cast hN,?_,?_⟩ <;> simp only [mosaicTime] <;> push_cast <;> nlinarith
      | _ => trivial
    · have h1 := hI r hr c hc
      cases c with
      | mark lo hi k =>
        have h2 := ring_seed (N := N) (c := t⁻¹) hs hr (by simpa using ho) hc
        have h3 : mosaicTime (w,l') (.mark lo hi k) = mosaicTime u (.mark lo hi k) := by simp only [mosaicTime]; rw [hw, h2]
        unfold MosaicTime.Interior at h1 ⊢
        dsimp only at h1 ⊢
        rwa [h3]
      | _ => trivial
  · cases h : q[i]? with
    | none =>
      rw [piece_none x _ _ i h, piece_none y _ _ i (by rw [eq', list_get, h]; rfl)]
      exact preimage_empty.symm
    | some r =>
      obtain ⟨b,b1,b2⟩ := named h
      obtain ⟨S,h1⟩ := hS i r h b b1 (ringPath v D V)
      rw [X.piece TV h b1 h1]
      refine Y.piece TV' (by rw [eq']; exact list_at h) (name' h b1) ?_
      rw [eq']
      exact shape_to ht ha F T M hB b2 h b1 h1
  · obtain ⟨b,b1,b2⟩ := named h
    obtain ⟨S,h1⟩ := hS i r h b b1 (ringPath v D V)
    obtain ⟨n,k,τ,hJ⟩ := shape_jump h1 hj
    have hJ' := jump_to ht T M b2 b1 hJ
    have hlt : Encodable.encode (kid b n) < m := by
      obtain ⟨r₀,f,ε,g1,-,g3,g4,g5,-⟩ := hJ
      cases Option.some.inj (h.symm.trans g1)
      obtain ⟨b',n',k1,k2,k3⟩ := (hB i r h).2 _ ε g3
      obtain rfl := name_unique F _ b1 k1
      rwa [picks_unique F (by exact_mod_cast g4) g5 k2]
    rw [(X.pieces _ u i r h b b1).2 n k τ hJ,
      (Y.pieces _ (w,l') i (requestTo N r) (by rw [eq']; exact list_at h) b (name' h b1)).2 n k (ahead t τ) (by rw [eq', to_address]; exact hJ')]
    exact left0 _ hlt
  · rw [eq'] at h'
    obtain rfl := Option.some.inj ((list_at h).symm.trans h')
    obtain ⟨b,b1,b2⟩ := (hB i r h).1 n hn
    have hA : r.address.take n ∈ Named m v := fun k hk => by
      rw [List.length_take] at hk
      rw [List.take_take, min_eq_left (by omega)]
      exact (hB i r h).1 k (by omega)
    rw [to_address, X.callers _ b b1, Y.callers _ b (name_ahead ht F T _ b hA b1)]
    exact left0 b b2

end Cut

/-! ### The ranks of y -/

/-- The new rank of the child which the old rank selects. -/
def rankTo (v v' : SurfaceInput) (A : S12.Address) (face : Bool) (ε : ℚ) (rank : ℕ) : ℕ :=
  if h : ∃ rank' b n, TreeName v A b ∧ Picks v b face ε rank n ∧ Picks v' b face ε rank' n then h.choose else 0

theorem rankTo_picks {m : ℕ} {t : ℝ} {z a : ℂ} {v v' : SurfaceInput} {ρ ρ'} (ht : 0 < t) (h1 : t ≤ 1) (F : TreeFine v) (F' : TreeFine v') (T : Tie m t z a v v' ρ ρ') (A b : S12.Address) (face : Bool) (ε : ℚ) (rank n : ℕ)
    (hA : TreeName v A b) (hb : Encodable.encode b < m) (hε : 0 < ε) (h : Picks v b face ε rank n) : Picks v' b face ε (rankTo v v' A face ε rank) n := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hex : ∃ rank' b n, TreeName v A b ∧ Picks v b face ε rank n ∧ Picks v' b face ε rank' n := by
    obtain ⟨τ,⟨k,c,b1,b2,b3,b4⟩,-⟩ := id h
    obtain ⟨-,c₀,c',g1,g2,g3⟩ := (T.first b hb).kid n
    cases Option.some.inj (b2.symm.trans g1)
    have e1 : c'.2.1 = c.2.1 := show (signOf c').1 = (signOf c).1 by rw [g3.2.1]
    have e2 := rim_perim g3
    have e3 : (1 : ℝ) ≤ t⁻¹ := (one_le_inv₀ ht).2 h1
    obtain ⟨rank',h5⟩ := pick_exists F' hε' ((born_ahead ht (T.first b hb) _ _ _).2 b1) g2 (by rw [e2]; nlinarith)
    exact ⟨rank',b,n,hA,h,(e1.trans b3) ▸ h5⟩
  unfold rankTo
  rw [dite_eq_left hex]
  obtain ⟨b',n',g1,g2,g3⟩ := hex.choose_spec
  obtain rfl := name_unique F _ hA g1
  obtain rfl := picks_unique F hε' h g2
  exact g3

def ranksTo (v v' : SurfaceInput) (q : MosaicRequests) (l : List ℕ) : List ℕ :=
  q.mapIdx fun i r => match jumpOf r with | some (face,ε) => rankTo v v' r.address face ε (l[i]?.getD 0) | none => 0

theorem ranksTo_ranks (v v' : SurfaceInput) (q : MosaicRequests) (l : List ℕ) : Ranks q (rankTo v v') l (ranksTo v v' q l) := by
  refine ⟨List.length_mapIdx,fun i r h hj => ?_,fun i r face ε h hj => ?_⟩
  · rw [isJump_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hj
    unfold ranksTo
    rw [List.getElem?_mapIdx, h, Option.map_some, hj]
  · unfold ranksTo
    rw [List.getElem?_mapIdx, h, Option.map_some, hj]; rfl

/-- One number above all new times. -/
theorem top_exists (q : MosaicRequests) (u : MosaicMarks) (c : ℝ) : ∃ N : ℕ, ∀ r ∈ q, ∀ s ∈ r.times, c * mosaicTime u s < N := by
  obtain ⟨B,hB⟩ := (((q.flatMap MosaicRequest.times).map fun s => c * mosaicTime u s).finite_toSet).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt B
  exact ⟨N,fun r hr s hs => (hB (List.mem_map.2 ⟨s,List.mem_flatMap.2 ⟨r,hr,hs⟩,rfl⟩)).trans_lt hN⟩

/-- A tree is tied with itself. -/
theorem tie_refl {m : ℕ} {v : SurfaceInput} {ρ} (hv : ∀ d, ∃ p, nodeAt v d = some p) : Tie m 1 0 1 v v ρ ρ := by
  refine ⟨fun b _ => ⟨?_,by rw [affine_id]; rfl,fun j => ⟨by rw [affine_id]; rfl,?_⟩⟩,fun d _ _ s _ => by rw [affine_id]; rfl⟩
  · obtain ⟨p,hp⟩ := hv b
    exact ⟨p,p,hp,hp,by rw [P887.convertNode_one]⟩
  · obtain ⟨p,hp⟩ := hv (kid b j)
    exact ⟨p,p,hp,hp,rfl,rfl,rfl,fun k => (div_one _).symm,rfl⟩

/-- **One list cuts both** (`P2030.Cuts`). -/
theorem Gap1_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2030.Gap1 := by
  intro e i hnorm
  set q := mosaicRequests e.1.key.requests with hq
  have pi : (0 : ℝ) < (ratio i)⁻¹ := by positivity
  refine ⟨fun h' => seedsTo q (topOf q h') (1 : ℝ)⁻¹,fun h' => seedsTo q (topOf q h') (ratio i)⁻¹,fun h' => ⟨seeds_keep q (topOf_pos q h') (by norm_num),seeds_keep q (topOf_pos q h') pi⟩,?_⟩
  intro Ω Ω' _ _ _ _ x y T T' F F' L N hx hy s ex hv c i' hc hl hs e' G hn hG hg S ρ hS m Γ hΓ hR
  rintro rfl rfl
  have ey : K13.HasExploration (inputLaw y) := by
    obtain ⟨k,hk⟩ := ex
    exact ⟨k,by rw [show inputLaw y = inputLaw x from s]; exact hk⟩
  have shown : ∀ {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}, IsSurface .free x → K13.HasExploration (inputLaw x) → ∀ᵐ ω ∂x.primary.law, Shown x ω := fun {Ω} _ {x} hx ex => by
    filter_upwards [P2136.Gap2_of hT hF .free Ω x hx ex,P2137.Gap3_of hT hF .free Ω x hx ex] with ω h1 h2 using ⟨h1.1,h1.2,h2⟩
  have fx := hΓ.fst_ae (sample_ae hi hx.1 ((P2036.facts_sample hT hF hx.1).and ((live_ae hT hF hx.1).and ((shown hx.1 ex).and (P2135.Gap1_of hT hF .free Ω x hx.1 ex e'.1 m)))))
  have fy := hΓ.snd_ae (sample_ae hi hy.1 ((P2036.facts_sample hT hF hy.1).and ((live_ae hT hF hy.1).and (shown hy.1 ey))))
  filter_upwards [fx,fy,hR] with r ⟨x1,x2,x3,x4⟩ ⟨y1,y2,y3⟩ hr
  filter_upwards [x4,cube_ae] with u hu cu hGu hB
  replace hu := hu (hg _ hGu).1.2.1 hB
  obtain ⟨D,D',V,V',TV,TV',-,rings⟩ := hr.rings
  have Fv := tree_fine x1 TV x2
  have Fv' := tree_fine y1 TV' y2
  obtain ⟨hsh,hint,hfr⟩ : marksHaveShape q u ∧ (∀ r ∈ q, ∀ c ∈ r.times, c.Interior u) ∧ CutFree q := by
    obtain ⟨bound,hb⟩ := (hg _ hGu).1.2.1
    obtain ⟨j,hj⟩ := (show ∀ᶠ j in atTop, (r.1.1,u) ∈ finiteChartEvent x.primary e'.1 bound j from hb).exists
    exact ⟨hj.1.1,interior_of hj.2.1,free_of hj.2.1⟩
  have hv0 : ∀ d, ∃ p, nodeAt (surfaceInput x r.1.1) d = some p := fun d => (x2 d).imp fun _ h => h.1
  have hv0' : ∀ d, ∃ p, nodeAt (surfaceInput y r.2.1) d = some p := fun d => (y2 d).imp fun _ h => h.1
  have t0 : 0 < ratio i' := by positivity
  have t1 : ratio i' ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have tie : Tie m (ratio i') (P1602.shellShift c) (size c) (surfaceInput x r.1.1) (surfaceInput y r.2.1) (ringPath (surfaceInput x r.1.1) D V) (ringPath (surfaceInput y r.2.1) D' V') :=
    ⟨fun b hb => P2031.first_at hr.link.first hv0 hv0' hb,rings⟩
  -- the top of the bands
  obtain ⟨N₁,n1⟩ := top_exists q u (1 : ℝ)⁻¹
  obtain ⟨N₂,n2⟩ := top_exists q u (ratio i')⁻¹
  set h' := Encodable.encode (listTo (max N₁ N₂ + 1) q) with hh
  have eT : listTo (topOf q h') q = listTo (max N₁ N₂ + 1) q := topOf_list q _
  have eT' : Encodable.encode (listTo (topOf q h') q) = h' := congrArg _ eT
  have top : ∀ {c : ℝ} {M : ℕ}, M ≤ max N₁ N₂ → (∀ r ∈ q, ∀ s ∈ r.times, c * mosaicTime u s < M) →
      ∀ r ∈ q, onClock r = true → ∀ lo hi k, MosaicTime.mark lo hi k ∈ r.times → c * mosaicTime u (.mark lo hi k) < topOf q h' := fun {c M} hM h r hr hc lo hi k hm => by
    rw [top_eq eT hr hc hm]
    refine (h r hr _ hm).trans_le ?_
    exact_mod_cast hM.trans (Nat.le_succ _)
  have hcut : CutOnce q := hnorm.form.cut
  refine ⟨h',ranksTo (surfaceInput x r.1.1) (surfaceInput y r.2.1) q u.2,?_,?_,?_⟩
  · have : mosaicRequests h' = listTo (max N₁ N₂ + 1) q := by simp [hh, mosaicRequests]
    unfold P2030.SameNames
    rw [this]; exact names_to
  · have := exact_of (x := x) (y := x) (z := 0) (a := 1) (e := e') one_pos one_ne_zero Fv x3 x3 TV TV (tie_refl hv0) hB hsh hint hcut hfr hu cu (topOf_pos q h') (top (le_max_left _ _) n1)
      (R := fun _ _ _ k => k) (l' := u.2) ⟨hsh.1,hsh.2.1,fun _ _ _ _ _ _ => rfl⟩ fun _ _ _ _ _ _ _ _ _ h => h
    rw [← hq, eT'] at this
    exact this
  · have := exact_of (e := e') t0 (P2030.size_ne c) Fv x3 y3 TV TV' tie hB hsh hint hcut hfr hu cu (topOf_pos q h') (top (le_max_right _ _) n2)
      (ranksTo_ranks (surfaceInput x r.1.1) (surfaceInput y r.2.1) q u.2) (rankTo_picks t0 t1 Fv Fv' tie)
    rw [← hq, eT'] at this
    exact this

end CriticalFK.P2284
#print axioms CriticalFK.P2284.Gap1_of
