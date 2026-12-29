import CriticalFK.P2150Move

/-! P2150, part 3: marks near their old places. `home_of`: every mark number of a tiling has one place. `close_near`: near these places the order of all stops and cuts stays, so the family is `Close` as soon as no moved mark is a birth.
`loose_near`: the free points of the new arcs stay (an inner point of the arc is free, and rims are continuous). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2150
open P1548
open P598 (BornAt nodeAt lifeOf perimOf below' kid)
open P2067 (Alive TreeFine ringPath)
open P2148 (Fine tt)
open K13 (Visit)

variable {v : I01.SurfaceInput} {Λ : List Part} {a b : S12.Address} {g : ℕ → ℝ} {P Q : Part}

/-- The place of the mark number k (1 if there is no such mark). -/
def placeOf (Λ : List Part) (k : ℕ) : ℝ := if h : ∃ φ, ∃ P ∈ Λ, ∃ x, P.Uses k x φ then h.choose else 1

theorem place_eq (H : Whole v Λ) (hP : P ∈ Λ) {k : ℕ} {x : ℕ × S12.Address} {φ : ℝ} (h : P.Uses k x φ) : placeOf Λ k = φ := by
  have h' : ∃ φ, ∃ P ∈ Λ, ∃ x, P.Uses k x φ := ⟨φ,P,hP,x,h⟩
  unfold placeOf
  rw [dite_eq_left h']
  obtain ⟨Q,hQ,x',q⟩ := h'.choose_spec
  exact ((H.marks Q hQ P hP _ _ _ _ _ _ q h).1 rfl).2

theorem place_pos (H : Whole v Λ) (k : ℕ) : 0 < placeOf Λ k := by
  by_cases h : ∃ φ, ∃ P ∈ Λ, ∃ x, P.Uses k x φ
  swap
  · unfold placeOf; rw [dite_eq_right h]; exact one_pos
  obtain ⟨φ,P,hP,x,h⟩ := h
  rw [place_eq H hP h]
  have hp := H.proper P hP
  cases P with
  | sweep a e f =>
    obtain ⟨τ,h1,-,rfl⟩ := h
    obtain ⟨s,t,-,-,k1,k2,-⟩ := hp
    rcases h1 with rfl | rfl
    · exact k1.2.1
    · exact k2.2.1
  | rest a e =>
    obtain ⟨τ,rfl,-,rfl⟩ := h
    obtain ⟨s,-,-,k1,-⟩ := hp
    exact k1.2.1
  | bridge => exact h.elim
  | slice a i e f =>
    rcases h.1 with rfl | rfl
    · exact hp.2.1.1
    · exact hp.2.2.1.1
  | central e f =>
    rcases h.1 with rfl | rfl
    · exact hp.1.1
    · exact hp.2.1.1

theorem place_stop (H : Whole v Λ) {x : Stop} (hx : StopIn Λ a x) : stopMv (placeOf Λ) x = x := by
  cases x with
  | mark k τ => 
    obtain ⟨P,hP,h⟩ := hx.uses k τ rfl
    simp only [stopMv, place_eq H hP h, Real.toNNReal_coe]
  | _ => rfl

theorem place_cut (H : Whole v Λ) {x : Cut} (hx : CutIn Λ b x) : cutMv (placeOf Λ) x = x := by
  cases x with
  | mark k φ =>
    obtain ⟨P,hP,e,f,h,h'⟩ := hx
    simp only [cutMv, place_eq H hP (arc_uses h (h'.imp Eq.symm Eq.symm))]
  | _ => rfl

theorem place_time (H : Whole v Λ) {x : Stop} (hx : StopIn Λ a x) {s : ℝ≥0} (h : x.At v a s) : newTime (placeOf Λ) x s = s := by
  cases x with
  | mark k τ => 
    obtain ⟨P,hP,u⟩ := hx.uses k τ rfl
    simp only [newTime, place_eq H hP u, Real.toNNReal_coe]; exact h.1.symm
  | _ => rfl

theorem newTime_cont (x : Stop) (s : ℝ≥0) : Continuous fun g : ℕ → ℝ => newTime g x s := by
  cases x with
  | mark k τ => exact continuous_real_toNNReal.comp (continuous_apply k)
  | _ => exact continuous_const

theorem cutPos_cont (x : Cut) : Continuous fun g : ℕ → ℝ => (cutMv g x).pos := by
  cases x with
  | mark k τ => exact continuous_apply k
  | _ => exact continuous_const

theorem stops_finite (Λ : List Part) : {p : S12.Address × Stop | StopIn Λ p.1 p.2}.Finite := by
  let refs : Part → Set (S12.Address × Stop) := fun P => match P with
    | .sweep a e f => {(a,e),(a,f)}
    | .rest a e => {(a,e)}
    | .bridge a i | .slice a i _ _ => {(a,.jump i)}
    | .central _ _ => ∅
  have hr : ∀ P, (refs P).Finite := fun P => by cases P <;> simp [refs]
  refine ((List.finite_toSet Λ).biUnion fun P _ => hr P).subset ?_
  rintro ⟨a,x⟩ (⟨P,hP,⟨f,rfl⟩ | ⟨e,rfl⟩ | rfl⟩ | ⟨i,h,P,hP,rfl | ⟨e,f,rfl⟩⟩) <;> refine mem_biUnion hP ?_
  · exact .inl rfl
  · exact .inr rfl
  · exact rfl
  · exact congrArg (Prod.mk a) h
  · exact congrArg (Prod.mk a) h

theorem cuts_finite (Λ : List Part) : {p : S12.Address × Cut | CutIn Λ p.1 p.2}.Finite := by
  let refs : Part → Set (S12.Address × Cut) := fun P => match P with
    | .slice a i e f => {(kid a i,e),(kid a i,f)}
    | .central e f => {([],e),([],f)}
    | _ => ∅
  have hr : ∀ P, (refs P).Finite := fun P => by cases P <;> simp [refs]
  refine ((List.finite_toSet Λ).biUnion fun P _ => hr P).subset ?_
  rintro ⟨b,x⟩ ⟨P,hP,e,f,⟨a,i,rfl,h⟩ | ⟨rfl,h⟩,h1 | h1⟩ <;> refine mem_biUnion hP ?_ <;> cases h <;> cases h1
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rfl
  · exact .inr rfl

/-- **The order stays.** -/
theorem close_near (F : Base v) (H : Whole v Λ) : ∀ᶠ g in 𝓝 (placeOf Λ), (∀ a k τ, StopIn Λ a (.mark k τ) → ∀ i k', ¬ BornAt v a i k' (g k).toNNReal) → Close v Λ g := by
  have ct : ∀ {a x s}, StopIn Λ a x → x.At v a s → Tendsto (fun g => newTime g x s) (𝓝 (placeOf Λ)) (𝓝 s) := fun {a x s} hx h => by
    have := (newTime_cont x s).tendsto (placeOf Λ)
    rwa [place_time H hx h] at this
  have cc : ∀ {b x}, CutIn Λ b x → Tendsto (fun g => (cutMv g x).pos) (𝓝 (placeOf Λ)) (𝓝 x.pos) := fun {b x} hx => by
    have := (cutPos_cont x).tendsto (placeOf Λ)
    rwa [place_cut H hx] at this
  have e1 : ∀ᶠ g in 𝓝 (placeOf Λ), ∀ p ∈ {p : S12.Address × Stop | StopIn Λ p.1 p.2}, ∀ q ∈ {p : S12.Address × Stop | StopIn Λ p.1 p.2}, ∀ s t, p.2.At v p.1 s → q.2.At v q.1 t → s < t → newTime g p.2 s < newTime g q.2 t := by
    refine (eventually_all_finite (stops_finite Λ)).2 fun p hp => (eventually_all_finite (stops_finite Λ)).2 fun q hq => ?_
    by_cases h : ∃ s t, p.2.At v p.1 s ∧ q.2.At v q.1 t ∧ s < t
    · obtain ⟨s,t,h1,h2,h3⟩ := h
      filter_upwards [(ct hp h1).eventually_lt (ct hq h2) h3] with g hg s' t' h1' h2' _
      rwa [P2148.at_only F.tree h1' h1, P2148.at_only F.tree h2' h2]
    · exact .of_forall fun g s t h1 h2 h3 => absurd ⟨s,t,h1,h2,h3⟩ h
  have e2 : ∀ᶠ g in 𝓝 (placeOf Λ), ∀ p ∈ {p : S12.Address × Stop | StopIn Λ p.1 p.2}, ∀ s, p.2.At v p.1 s → (Alive v p.1 s → Alive v p.1 (newTime g p.2 s)) ∧ (0 < s → 0 < newTime g p.2 s) := by
    refine (eventually_all_finite (stops_finite Λ)).2 fun p hp => ?_
    by_cases h : ∃ s, p.2.At v p.1 s
    · obtain ⟨s,h1⟩ := h
      have e3 : ∀ᶠ g in 𝓝 (placeOf Λ), Alive v p.1 s → Alive v p.1 (newTime g p.2 s) := by
        by_cases ha : Alive v p.1 s
        · obtain ⟨ℓ,hℓ,h2⟩ := P2148.alive_more ha
          filter_upwards [(ct hp h1).eventually_lt_const (lt_add_of_pos_right s hℓ)] with g hg _ using P2148.alive_mono h2 hg.le
        · exact .of_forall fun g h => absurd h ha
      have e4 : ∀ᶠ g in 𝓝 (placeOf Λ), 0 < s → 0 < newTime g p.2 s := by
        by_cases ha : 0 < s
        · filter_upwards [(ct hp h1).eventually_const_lt ha] with g hg _ using hg
        · exact .of_forall fun g h => absurd h ha
      filter_upwards [e3,e4] with g g1 g2 s' h1'
      rw [P2148.at_only F.tree h1' h1]; exact ⟨g1,g2⟩
    · exact .of_forall fun g s h1 => absurd ⟨s,h1⟩ h
  have e5 : ∀ᶠ g in 𝓝 (placeOf Λ), ∀ p ∈ {p : S12.Address × Cut | CutIn Λ p.1 p.2}, (cutMv g p.2).Inner := by
    refine (eventually_all_finite (cuts_finite Λ)).2 fun p hp => ?_
    have hi : p.2.Inner := by
      obtain ⟨P,hP,e,f,h1,h2⟩ := hp
      have c := arc_cuts (H.proper P hP) h1
      rcases h2 with h2 | h2 <;> rw [h2]; exacts [c.1,c.2.1]
    have t := cc hp
    generalize p.2 = x at hi t
    cases x with
    | start => exact .of_forall fun g => trivial
    | stop => exact .of_forall fun g => trivial
    | mark k φ => exact t.eventually (Ioo_mem_nhds hi.1 hi.2)
  have e6 : ∀ᶠ g in 𝓝 (placeOf Λ), ∀ p ∈ {p : S12.Address × Cut | CutIn Λ p.1 p.2}, ∀ q ∈ {p : S12.Address × Cut | CutIn Λ p.1 p.2}, p.2.pos < q.2.pos → (cutMv g p.2).pos < (cutMv g q.2).pos := by
    refine (eventually_all_finite (cuts_finite Λ)).2 fun p hp => (eventually_all_finite (cuts_finite Λ)).2 fun q hq => ?_
    by_cases h : p.2.pos < q.2.pos
    · filter_upwards [(cc hp).eventually_lt (cc hq) h] with g hg _ using hg
    · exact .of_forall fun g h' => absurd h' h
  filter_upwards [e1,e2,e5,e6] with g g1 g2 g5 g6 hb
  refine ⟨fun a x s hx h => ?_,fun a x y s t hx hy h1 h2 h => g1 (a,x) hx (a,y) hy s t h1 h2 h,fun a x s hx h => (g2 (a,x) hx s h).1,fun b x hx => g5 (b,x) hx,fun b x y hx hy h => g6 (b,x) hx (b,y) hy h⟩
  cases x with
  | start => exact h
  | jump i => exact h
  | mark k τ =>
    have h0 := (g2 (a,.mark k τ) hx s h).2 (h.1 ▸ h.2.1)
    exact ⟨rfl,h0,hb a k τ hx⟩

theorem bulk_closed (F : Base v) (hP : Proper v P) : IsClosed (bulk v P) := by
  have key : ∀ {S : Set ST1.Sphere} {X : Set ST1.Sphere}, IsClosed X → S = X → IsClosed S := fun h e => e ▸ h
  cases P with
  | sweep a e f =>
    obtain ⟨s,t,-,-,h1,h2,-⟩ := hP
    refine key (X := P1996.span v a s t) isClosed_closure (Set.ext fun z => ⟨?_,fun hz => ⟨s,t,h1,h2,hz⟩⟩)
    rintro ⟨s₁,t₁,g1,g2,g3⟩
    rw [P2148.at_only F.tree h1 g1, P2148.at_only F.tree h2 g2]; exact g3
  | rest a e =>
    obtain ⟨s,-,-,h1,-⟩ := hP
    refine key (X := P598.rest .marks v a s) isClosed_closure (Set.ext fun z => ⟨?_,fun hz => ⟨s,h1,hz⟩⟩)
    rintro ⟨s₁,g1,g3⟩
    rw [P2148.at_only F.tree h1 g1]; exact g3
  | bridge => exact isClosed_empty
  | slice => exact isClosed_empty
  | central => exact isClosed_empty

/-- **Free points stay.** -/
theorem loose_near {r : Full} {V : S12.Address → Visit} (h : Fine (tt r) V) {π ρ : List Part} (h1 : Fits r π) (h2 : Tiling r π ρ) : ∀ᶠ g in 𝓝 (placeOf (π ++ ρ)),
    ∀ P ∈ ρ, ∀ b e f, ArcOf P b e f → ∃ y ∈ arc r b (cutMv g e).pos (cutMv g f).pos, ∀ Q ∈ π, (∃ d, Q.home = some d ∧ Behind b d) → y ∉ bulk r.1.1 Q := by
  have F : Base r.1.1 := base_of h
  have H := whole_of h1 h2
  refine (eventually_all_finite (List.finite_toSet ρ)).2 fun P hP => ?_
  by_cases hh : ∃ b e f, ArcOf P b e f
  swap
  · exact .of_forall fun g b e f h => absurd ⟨b,e,f,h⟩ hh
  obtain ⟨b,e,f,hA⟩ := hh
  have hb : ∀ {b'} {e' f'}, ArcOf P b' e' f' → b' = b := fun {b' e' f'} h' => by
    rcases hA with ⟨a,i,rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases h' with ⟨a',i',h',rfl⟩ | ⟨h',rfl⟩ <;> cases h' <;> rfl
  have hm : P ∈ π ++ ρ := List.mem_append_right _ hP
  have hc := arc_cuts (H.proper P hm) hA
  have hp : (V b).positive = true := by
    rcases hA with ⟨a,i,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨⟨k,τ,c,-,q1,q2⟩,-⟩ := H.proper _ hm
      obtain ⟨c',q3,q4⟩ := P2148.kid_positive h.good (kid a i)
      cases Option.some.inj (q1.symm.trans q3)
      exact q4.symm.trans q2
    · exact h.good.tour.tour.blue.positive
  obtain ⟨y,hy,hfree⟩ := h2.loose P hP b e f hA
  rw [P2148.arc_eq h.good] at hy
  obtain ⟨T,hT,rfl⟩ := hy
  have ho : IsOpen {T | ∀ Q ∈ π, (∃ d, Q.home = some d ∧ Behind b d) → ringPath r.1.1 r.2 V b T ∉ bulk r.1.1 Q} := by
    have e0 : {T | ∀ Q ∈ π, (∃ d, Q.home = some d ∧ Behind b d) → ringPath r.1.1 r.2 V b T ∉ bulk r.1.1 Q} = ⋂ Q ∈ {Q | Q ∈ π}, {T | (∃ d, Q.home = some d ∧ Behind b d) → ringPath r.1.1 r.2 V b T ∉ bulk r.1.1 Q} := by
      ext T; simp only [mem_iInter, mem_ofPred_eq]
    rw [e0]
    refine (List.finite_toSet π).isOpen_biInter fun Q hQ => ?_
    by_cases hd : ∃ d, Q.home = some d ∧ Behind b d
    · simp only [hd, true_imp_iff]
      exact ((bulk_closed F (h1.proper Q hQ)).preimage (P2148.ring_cont h.good hp)).isOpen_compl
    · simp only [hd, false_imp_iff]
      exact isOpen_univ
  have hT' : T ∈ closure (Ioo e.pos f.pos) := by rw [closure_Ioo hc.2.2.ne]; exact hT
  obtain ⟨T₁,t1,t2⟩ := mem_closure_iff.1 hT' _ ho hfree
  have cc : ∀ {x}, CutIn (π ++ ρ) b x → Tendsto (fun g => (cutMv g x).pos) (𝓝 (placeOf (π ++ ρ))) (𝓝 x.pos) := fun {x} hx => by
    have := (cutPos_cont x).tendsto (placeOf (π ++ ρ))
    rwa [place_cut H hx] at this
  filter_upwards [(cc ⟨P,hm,e,f,hA,.inl rfl⟩).eventually_lt_const t2.1,(cc ⟨P,hm,e,f,hA,.inr rfl⟩).eventually_const_lt t2.2] with g g1 g2 b' e' f' hA'
  obtain rfl := hb hA'
  obtain ⟨rfl,rfl⟩ := arc_only hA hA'
  refine ⟨_,?_,t1⟩
  rw [P2148.arc_eq h.good]
  exact mem_image_of_mem _ ⟨g1.le,g2.le⟩

end CriticalFK.P2150
