import CriticalFK.P2030Plan
import CriticalFK.P2030Defs
import CriticalFK.P2031Known

/-! P2285: `P2030.Gap2` (`SameKeys`), the two codes read the same marks. Nothing is compared at a finite size. (1) Names below m pass from the tree of x to the tree of y (`names_same`: the births, signs and perimeters of the first m
addresses correspond, `P2031.FirstAt`). (2) The marks of one name are given by the tree: the birth is the last prefix whose node has a source, the target is the first label ≠ 1 (`keys_value`, a sharper form of `P964.keys_stable`).
(3) Sources and labels of the nodes are equal (`noArea`), and both codes are realized from some size on. The sets N, N' of `AtCuts` are empty. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2285
open S15 I01 P598 P1899 P701 P557
open P1995 (Picks TreeName Settled)
open P964 (limT Conv Keyed LastFresh Clear)
open P2031 (FirstAt)
open P2067 (unitOf Step Letter name_nil name_snoc)

/-! ### Names -/
section Names
variable {t : ℝ} {z a : ℂ} {v v' : SurfaceInput} {b : S12.Address}

/-- The unit of the cutoffs. -/
theorem unit_same (ht : 0 < t) (H : FirstAt t z a v v' []) : unitOf v' = t⁻¹ * unitOf v := by
  obtain ⟨p,p',h1,h2,h3⟩ := H.node
  unfold unitOf
  rw [h1,h2]
  show perimOf p' = t⁻¹ * perimOf p
  rw [show perimOf p' = perimOf (convertNode t p) from show perimOf (noArea p') = perimOf (noArea (convertNode t p)) by rw [h3],P1996.perim_unit ht]

/-- The children which a cutoff selects. -/
theorem picks_same (ht : 0 < t) (H : FirstAt t z a v v' b) {face : Bool} {cut : ℝ} {rank n : ℕ} (h : Picks v b face cut rank n) : Picks v' b face (t⁻¹ * cut) rank n := by
  have big : ∀ i τ, (∃ k c, BornAt v' b i k τ ∧ nodeAt v' (kid b i) = some c ∧ c.2.1 = face ∧ t⁻¹ * cut < perimOf c) ↔
      ∃ k c, BornAt v b i k (t.toNNReal * τ) ∧ nodeAt v (kid b i) = some c ∧ c.2.1 = face ∧ cut < perimOf c := fun i τ => by
    obtain ⟨-,c,c',h4,h5,h6⟩ := H.kid i
    have e1 : c'.2.1 = c.2.1 := congrArg (fun p : Bool × Bool => p.1) h6.2.1
    have e2 := P2031.rim_perim h6
    constructor
    · rintro ⟨k,d,g1,g2,g3,g4⟩
      cases h5.symm.trans g2
      exact ⟨k,c,(P2031.born_first ht H _ _ _).1 g1,h4,e1 ▸ g3,by rw [e2] at g4; exact lt_of_mul_lt_mul_left g4 (inv_pos.2 ht).le⟩
    · rintro ⟨k,d,g1,g2,g3,g4⟩
      cases h4.symm.trans g2
      exact ⟨k,c',(P2031.born_first ht H _ _ _).2 g1,h5,e1.trans g3,by rw [e2]; exact mul_lt_mul_of_pos_left g4 (inv_pos.2 ht)⟩
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  obtain ⟨τ,h1,h2⟩ := h
  refine ⟨t.toNNReal⁻¹ * τ,(big _ _).2 (by rw [P1996.time_back ht]; exact h1),?_⟩
  rw [← h2]
  congr 1
  ext i
  constructor
  · rintro ⟨σ,g1,g2⟩
    refine ⟨t.toNNReal * σ,?_,(big _ _).1 g2⟩
    have := mul_lt_mul_of_pos_left g1 hT
    rwa [P1996.time_back ht] at this
  · rintro ⟨σ,g1,g2⟩
    exact ⟨t.toNNReal⁻¹ * σ,mul_lt_mul_of_pos_left g1 (inv_pos.2 hT),(big _ _).2 (by rw [P1996.time_back ht]; exact g2)⟩

theorem step_same (ht : 0 < t) (H0 : FirstAt t z a v v' []) (H : FirstAt t z a v v' b) {i : ℕ} {d : S12.Address} (h : Step v b i d) : Step v' b i d := by
  obtain ⟨face,κ,rank,n,h1,h2,h3,rfl⟩ := h
  refine ⟨face,κ,rank,n,h1,h2,?_,rfl⟩
  rw [unit_same ht H0,mul_left_comm]
  exact picks_same ht H h3

theorem names_same (ht : 0 < t) {m : ℕ} (H : ∀ b : S12.Address, Encodable.encode b < m → FirstAt t z a v v' b) (uniq : ∀ A b b', TreeName v A b → TreeName v A b' → b = b') (A : S12.Address) :
    (∀ n ≤ A.length, ∃ b, TreeName v (A.take n) b ∧ Encodable.encode b < m) → ∀ b, TreeName v A b → TreeName v' A b := by
  induction A using List.reverseRecOn with
  | nil => exact fun _ b h => h
  | append_singleton A i ih =>
    intro hB b hb
    have h0 : Encodable.encode ([] : S12.Address) < m := by
      obtain ⟨b0,g1,g2⟩ := hB 0 (Nat.zero_le _)
      obtain rfl : b0 = [] := name_nil.1 g1
      exact g2
    obtain ⟨c,h1,h2⟩ := name_snoc.1 hb
    obtain ⟨c',h3,h4⟩ := hB A.length (by simp)
    rw [List.take_left] at h3
    obtain rfl := uniq _ _ _ h1 h3
    refine name_snoc.2 ⟨c,ih (fun n hn => ?_) c h1,?_⟩
    · obtain ⟨d,g1,g2⟩ := hB n (by simp; omega)
      rw [List.take_append_of_le_length hn] at g1
      exact ⟨d,g1,g2⟩
    · unfold Letter at h2 ⊢
      split_ifs at h2 ⊢
      · cases i with
        | zero => exact h2
        | succ i => exact step_same ht (H _ h0) (H _ h0) h2
      · exact step_same ht (H _ h0) (H _ h4) h2

end Names

/-! ### The marks of one name -/
section Marks
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {ω : Ω} {p' : PrimaryData Ω'} {ω' : Ω'} {n : S12.Address}

/-- The name n has a caller, and different prefixes have different disks. -/
def Named (p : PrimaryData Ω) (ω : Ω) (n : S12.Address) : Prop := ∀ᶠ j in atTop, (∃ c, mosaicCaller (p.finite j ω) n = some c) ∧ ∀ i ≤ n.length, ∀ l ≤ n.length, ∀ c d,
  mosaicCaller (p.finite j ω) (n.take i) = some c → mosaicCaller (p.finite j ω) (n.take l) = some d → c.disk.key = d.disk.key → n.take i = n.take l

theorem fresh_ev (T : P1697.Typ p ω) {a : ℕ → S12.Address} (ha : ∀ i, P873.Follows p ω (n.take i) (a i)) : ∀ᶠ j in atTop, ∀ i ≤ n.length,
    (mosaicCaller (p.finite j ω) (n.take i)).map (·.fresh) = some (decide ((limT (p.limit ω) (a i)).1 ≠ 0)) := by
  have : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (n.length + 1), (mosaicCaller (p.finite j ω) (n.take i)).map (·.fresh) = some (decide ((limT (p.limit ω) (a i)).1 ≠ 0)) :=
    (Finset.eventually_all _).2 fun i _ => by filter_upwards [ha i,P964.fresh_fin T.conv (T.keyed (a i))] with j h1 h2; rw [h1,h2]
  exact this.mono fun j h i hi => h i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- **The marks of a name, read from the tree** (proof of `P964.keys_stable`). -/
theorem keys_value (T : P1697.Typ p ω) {a : ℕ → S12.Address} (ha : ∀ i, P873.Follows p ω (n.take i) (a i)) (h : Named p ω n) : ∃ J N, (∀ᶠ j in atTop, LastFresh (p.finite j ω) n J) ∧
    ((limT (p.limit ω) (a n.length)).2.2.1 N ≠ .inr 1 ∧ ∀ i < N, (limT (p.limit ω) (a n.length)).2.2.1 i = .inr 1) ∧
    ∀ᶠ j in atTop, callerMarkKeys (p.finite j ω) n = [(n.take J,0),(n.take J,N+1)] := by
  have hall := fresh_ev T ha
  obtain ⟨J,hJ⟩ : ∃ J, ∀ᶠ j in atTop, LastFresh (p.finite j ω) n J := by
    obtain ⟨j,⟨⟨c,hc⟩,-⟩,h2⟩ := (h.and hall).exists
    obtain ⟨J,-,h3,-⟩ := P964.last_fresh n hc
    refine ⟨J,?_⟩
    filter_upwards [h,hall] with j' ⟨⟨c',hc'⟩,_⟩ h4
    obtain ⟨J',-,h5,-⟩ := P964.last_fresh n hc'
    have : J' = J := h5.unique h3 fun i hi => by rw [h4 i hi,h2 i hi]
    rwa [← this]
  have hA : P873.Follows p ω n (a n.length) := by have := ha n.length; rwa [List.take_length] at this
  have hpair : ∀ᶠ j in atTop, ∃ c b, finiteCaller (p.finite j ω) (a n.length) = some c ∧ finiteCaller (p.finite j ω) (a J) = some b ∧
      b.fresh = true ∧ c.poolKey = b.poolKey ∧ c.originalRim = b.originalRim ∧ Clear (p.finite j ω).2.1 c := by
    filter_upwards [h,hJ,hA,ha J] with j ⟨⟨c,hc⟩,_⟩ h2 h3 h4
    obtain ⟨J',b,h5,h6,-,h7,h8⟩ := P964.last_fresh n hc
    obtain rfl := h5.unique h2 fun _ _ => rfl
    refine ⟨c,b,by rw [← h3]; exact hc,by rw [← h4]; exact h6,?_,h7,h8,P964.clear_mosaic n hc⟩
    have := h5.fresh
    rw [h6] at this
    simpa using this
  have hex := (T.keyed (a n.length)).some
  have hps : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (Nat.find hex + 1), ∀ c, finiteCaller (p.finite j ω) (a n.length) = some c →
      (P964.Pick (p.finite j ω).2.1 c i ↔ (limT (p.limit ω) (a n.length)).2.2.1 i ≠ .inr 1) :=
    (Finset.eventually_all _).2 fun i _ => P964.pick_stable T.base.scale T.conv T.keyed hpair i
  refine ⟨J,Nat.find hex,hJ,⟨Nat.find_spec hex,fun i hi => not_not.1 (Nat.find_min hex hi)⟩,?_⟩
  filter_upwards [h,hJ,hA,hps] with j ⟨⟨c,hc⟩,hu⟩ h2 h3 h4
  have hc' : finiteCaller (p.finite j ω) (a n.length) = some c := by rw [← h3]; exact hc
  have hT : targetPoolIndex (p.finite j ω) n = some (Nat.find hex) := by
    have hx : ∃ i, ∃ t, c.targetAt (p.finite j ω).2.1 i = some t ∧ t ∈ c.eligible ∧ t ≠ c.active :=
      ⟨_,(h4 _ (by simp) c hc').2 (Nat.find_spec hex)⟩
    unfold targetPoolIndex
    simp only [hc]
    rw [dite_eq_left hx]
    refine congrArg some ((Nat.find_eq_iff hx).2 ⟨(h4 _ (by simp) c hc').2 (Nat.find_spec hex),fun i hi hn => ?_⟩)
    exact Nat.find_min hex hi ((h4 i (Finset.mem_range.2 (Nat.lt_succ_of_lt hi)) c hc').1 hn)
  unfold callerMarkKeys
  rw [P964.poolBirth_eq hc hu h2,hT]; rfl

/-- **Nodes with the same sources and labels give the same marks.** -/
theorem keys_same (T : P1697.Typ p ω) (T' : P1697.Typ p' ω') {a : ℕ → S12.Address} (ha : ∀ i, P873.Follows p ω (n.take i) (a i)) (ha' : ∀ i, P873.Follows p' ω' (n.take i) (a i))
    (h : Named p ω n) (h' : Named p' ω' n) (hs : ∀ i, (limT (p'.limit ω') (a i)).1 = (limT (p.limit ω) (a i)).1)
    (hl : (limT (p'.limit ω') (a n.length)).2.2.1 = (limT (p.limit ω) (a n.length)).2.2.1) :
    ∃ q, (∀ᶠ j in atTop, callerMarkKeys (p.finite j ω) n = q) ∧ ∀ᶠ j in atTop, callerMarkKeys (p'.finite j ω') n = q := by
  obtain ⟨J,N,h1,⟨h2,h3⟩,h4⟩ := keys_value T ha h
  obtain ⟨J',N',h1',⟨h2',h3'⟩,h4'⟩ := keys_value T' ha' h'
  rw [hl] at h2' h3'
  obtain rfl : J = J' := by
    obtain ⟨j,⟨g1,g2⟩,g3,g4⟩ := ((h1.and (fresh_ev T ha)).and (h1'.and (fresh_ev T' ha'))).exists
    exact g1.unique g3 fun i hi => by rw [g2 i hi,g4 i hi,hs]
  obtain rfl : N = N' := by
    rcases lt_trichotomy N N' with g | g | g
    · exact (h2 (h3' _ g)).elim
    · exact g
    · exact (h2' (h3 _ g)).elim
  exact ⟨_,h4,h4'⟩

/-- Every request of an admissible list has a name. -/
theorem named_of {h : ℕ} {m : MosaicMarks} (ha : eventuallyAdmissible p ω h m) {q : MosaicRequest} (hq : q ∈ mosaicRequests h) : Named p ω q.address :=
  ha.mono fun j hj => ⟨by
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hq
    have h1 : readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) h m :=
      List.mem_map.2 ⟨(q,i),List.mk_mem_zipIdx_iff_getElem?.2 hi,rfl⟩
    exact P964.piece_caller (hj.2.1 _ h1).2.1,fun i hi l hl c d => hj.2.2.2.2.2.2.2.2.2 q hq q hq i hi l hl c d⟩

theorem chart_same {h : ℕ} (key : ∀ q ∈ mosaicRequests h, ∃ k, (∀ᶠ j in atTop, callerMarkKeys (p.finite j ω) q.address = k) ∧ ∀ᶠ j in atTop, callerMarkKeys (p'.finite j ω') q.address = k) :
    ∀ᶠ j in atTop, chartMarkKeys (p.finite j ω) h = chartMarkKeys (p'.finite j ω') h := by
  have h1 : ∀ᶠ j in atTop, ∀ q ∈ (mosaicRequests h).toFinset, callerMarkKeys (p.finite j ω) q.address = callerMarkKeys (p'.finite j ω') q.address :=
    (Finset.eventually_all _).2 fun q hq => by
      obtain ⟨k,g1,g2⟩ := key q (List.mem_toFinset.1 hq)
      filter_upwards [g1,g2] with j e1 e2; rw [e1,e2]
  filter_upwards [h1] with j hj
  unfold chartMarkKeys
  refine congrArg List.dedup (List.flatMap_congr fun q hq => ?_)
  split
  · rfl
  · rfl
  · exact hj q (List.mem_toFinset.2 hq)

end Marks

/-! ### Two surfaces -/
section Two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {ω : Ω} {ω' : Ω'}

theorem node_all (S : P1860.Fit x ω) (d : S12.Address) : ∃ p, nodeAt (surfaceInput x ω) d = some p := by
  obtain ⟨p,hp,-⟩ := P964.present S.sam.typ.conv.good d
  exact ⟨p,by show (match (x.primary.limit ω).tree d with | .inl _ => none | .inr p => some p) = some p; rw [hp]⟩

theorem name_only (S : P1860.Fit x ω) (A b b' : S12.Address) (h : TreeName (surfaceInput x ω) A b) (h' : TreeName (surfaceInput x ω) A b') : b = b' := by
  obtain ⟨j,h1,h2⟩ := ((P1866.code_ev S.sam.fine.full (P2136.follows_of S A b h)).and (P1866.code_ev S.sam.fine.full (P2136.follows_of S A b' h'))).exists
  exact Encodable.encode_injective (h1.symm.trans h2)

theorem lim_node {d : S12.Address} {q : S12.PrimaryNode} (h : nodeAt (surfaceInput x ω) d = some q) : (limT (x.primary.limit ω) d).1 = q.2.2.2.1 ∧ (limT (x.primary.limit ω) d).2.2.1 = q.2.2.2.2.2.2.2.1 := by
  change (match (x.primary.limit ω).tree d with | .inl _ => none | .inr p => some p) = some q at h
  cases hd : (x.primary.limit ω).tree d with
  | inl u => rw [hd] at h; cases h
  | inr r => rw [hd] at h; cases h; simp [limT,P964.tl,P661.nodePart,hd]

theorem lim_same {t : ℝ} {z a : ℂ} {b : S12.Address} (H : FirstAt t z a (surfaceInput x ω) (surfaceInput y ω') b) :
    (limT (y.primary.limit ω') b).1 = (limT (x.primary.limit ω) b).1 ∧ (limT (y.primary.limit ω') b).2.2.1 = (limT (x.primary.limit ω) b).2.2.1 := by
  obtain ⟨q,q',h1,h2,h3⟩ := H.node
  rw [(lim_node h1).1,(lim_node h1).2,(lim_node h2).1,(lim_node h2).2]
  exact ⟨show (noArea q').2.2.2.1 = (noArea (convertNode t q)).2.2.2.1 by rw [h3],show (noArea q').2.2.2.2.2.2.2.1 = (noArea (convertNode t q)).2.2.2.2.2.2.2.1 by rw [h3]⟩

/-- **The marks agree at one pair of good samples.** -/
theorem marks_same (S : P1860.Fit x ω) (S' : P1860.Fit y ω') {c : GridCode} {i m : ℕ} (hF : FirstAlike c i m (surfaceInput x ω) (surfaceInput y ω')) {h h' : ℕ} {u : MosaicMarks}
    (hB : P1995.Below m (surfaceInput x ω) (mosaicRequests h) u) (hn : P2030.SameNames h h') {c₁ c₂ : FiniteChartCode} (r₁ : c₁.key.requests = h') (r₂ : c₂.key.requests = h') {u₁ u₂ : MosaicMarks}
    (s₁ : ∃ bound, (ω,u₁) ∈ stableChartEvent x.primary c₁ bound) (s₂ : ∃ bound, (ω',u₂) ∈ stableChartEvent y.primary c₂ bound) : c₁.key.marks = c₂.key.marks := by
  have ht : 0 < ratio i := by unfold ratio; positivity
  have H : ∀ b : S12.Address, Encodable.encode b < m → FirstAt (ratio i) (P1602.shellShift c) (size c) (surfaceInput x ω) (surfaceInput y ω') b := fun b hb =>
    P2031.first_at hF (node_all S) (node_all S') hb
  obtain ⟨b₁,s₁⟩ := s₁
  obtain ⟨b₂,s₂⟩ := s₂
  have R₁ : ∀ᶠ j in atTop, c₁.Realized (x.primary.finite j ω) (x.primary.scale j) u₁ := Eventually.mono s₁ fun j hj => hj.2
  have R₂ : ∀ᶠ j in atTop, c₂.Realized (y.primary.finite j ω') (y.primary.scale j) u₂ := Eventually.mono s₂ fun j hj => hj.2
  have A₁ : eventuallyAdmissible x.primary ω h' u₁ := R₁.mono fun j hj => r₁ ▸ hj.1
  have A₂ : eventuallyAdmissible y.primary ω' h' u₂ := R₂.mono fun j hj => r₂ ▸ hj.1
  have key : ∀ q ∈ mosaicRequests h', ∃ k, (∀ᶠ j in atTop, callerMarkKeys (x.primary.finite j ω) q.address = k) ∧ ∀ᶠ j in atTop, callerMarkKeys (y.primary.finite j ω') q.address = k := fun q hq => by
    have h1 : q.address ∈ (mosaicRequests h).map MosaicRequest.address := by rw [← show _ = _ from hn]; exact List.mem_map_of_mem hq
    obtain ⟨s,hs,e⟩ := List.mem_map.1 h1
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.1 hs
    have h2 := (hB k s hk).1
    rw [e] at h2
    have h3 : ∀ n, ∃ b, TreeName (surfaceInput x ω) (q.address.take n) b ∧ Encodable.encode b < m := fun n => by
      rcases le_total n q.address.length with g | g
      · exact h2 n g
      · have := h2 _ le_rfl; rwa [List.take_length,← List.take_of_length_le g] at this
    choose a a1 a2 using h3
    refine keys_same S.sam.typ S'.sam.typ (a := a) (fun n => P2136.follows_of S _ _ (a1 n)) (fun n => P2136.follows_of S' _ _ ?_) (named_of A₁ hq) (named_of A₂ hq) (fun n => (lim_same (H _ (a2 n))).1)
      (lim_same (H _ (a2 _))).2
    refine names_same ht H (name_only S) _ (fun l hl => ?_) _ (a1 n)
    rw [List.take_take]; exact ⟨_,a1 _,a2 _⟩
  obtain ⟨j,g1,g2,g3⟩ := (R₁.and (R₂.and (chart_same key))).exists
  rw [P1598.marks_eq g1,P1598.marks_eq g2,r₁,r₂,g3]

end Two

/-- **`P2030.Gap2`**, from named steps. -/
theorem Gap2_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2030.Gap2 := by
  intro Ω Ω' _ _ _ _ x y T T' F F' L N hx hy s ex hv c i hc hl hs e G he hG hg S ρ hS m Γ hΓ hR
  refine ⟨∅,∅,⟨.empty,measure_empty⟩,⟨.empty,measure_empty⟩,?_⟩
  have f1 : ∀ᵐ r ∂Γ, P1860.Fit x r.1.1 := ae_of_ae_map measurable_fst.aemeasurable (hΓ.left.ae_le (P2067.sample_ae hi hx.1 (P2078.fit hT hF hx.1)))
  have f2 : ∀ᵐ r ∂Γ, P1860.Fit y r.2.1 := ae_of_ae_map measurable_snd.aemeasurable (hΓ.right.ae_le (P2067.sample_ae hi hy.1 (P2078.fit hT hF hy.1)))
  filter_upwards [f1,f2,hR] with r F1 F2 hr
  exact .of_forall fun u _ hB h' l w l' w' hC _ _ c₁ c₂ h1 h2 => marks_same F1 F2 hr.link.first hB hC.names h1.requests h2.requests h1.stable h2.stable

end CriticalFK.P2285
#print axioms CriticalFK.P2285.Gap2_of
