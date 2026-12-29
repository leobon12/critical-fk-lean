import CriticalFK.P2191Ring

/-! P2191, part 5: the callers of x and y with numbers below m are twins (`Setting.twin`); ticks name one cut (`tick_unique`); designated jumps are partners (`Setting.picked`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2191
open I01 P2069 P1995 P598 P2067 P1645 P2114 P1998
open P1153 (path)

/-- The premises of `P2114.Gap8`. -/
structure Setting (v v' : SurfaceInput) (γ γ' : S12.Address → ℝ → ST1.Sphere) (z a : ℂ) (m : ℕ) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (g : S12.Address → ℝ → ℝ)
    (q : MosaicRequests) (u : MosaicMarks) (C : ℕ → Bool → ℝ) (q' : MosaicRequests) (u' : MosaicMarks) (C' : ℕ → Bool → ℝ) : Prop where
  fine : TreeFine v
  fine' : TreeFine v'
  sides : Sides v
  sides' : Sides v'
  partners : Partners m (reframe z a v) v' φ θ
  twinned : Twinned v v' γ γ' m φ θ g
  cuts : CutPair v v' q u C q' u' C' m φ θ g

/-- The node of a caller. -/
def nd (v : SurfaceInput) (b : S12.Address) : S12.PrimaryNode := P661.nodePart (v.1 b)

theorem nd_of {v : SurfaceInput} {b p} (h : nodeAt v b = some p) : p = nd v b := by
  unfold nodeAt at h
  unfold nd P661.nodePart
  cases e : v.1 b with
  | inl => rw [e] at h; cases h
  | inr => rw [e] at h; exact (Option.some.inj h).symm

theorem nd_eq {v : SurfaceInput} (F : TreeFine v) (b : S12.Address) : nodeAt v b = some (nd v b) := by
  obtain ⟨p,h,-⟩ := F.live b
  rw [h, nd_of h]

/-- The points of partner rings. -/
def Rel (v v' : SurfaceInput) (m : ℕ) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (g : S12.Address → ℝ → ℝ) (d : S12.Address) (c : ℝ) (d' : S12.Address) (c' : ℝ) : Prop :=
  RingPair v v' m φ θ d d' ∧ 0 < c ∧ c < 1 ∧ c' = g d c

/-- The caller b and its partner. -/
def duo (v v' : SurfaceInput) (m : ℕ) (φ : S12.Address → S12.Address) (θ : S12.Address → ℝ≥0 ≃o ℝ≥0) (g : S12.Address → ℝ → ℝ) (b : S12.Address) : Duo :=
  ⟨v,v',b,φ b,nd v b,nd v' (φ b),θ b,Rel v v' m φ θ g⟩

variable {v v' : SurfaceInput} {γ γ' : S12.Address → ℝ → ST1.Sphere} {z a : ℂ} {m : ℕ} {φ : S12.Address → S12.Address} {θ : S12.Address → ℝ≥0 ≃o ℝ≥0} {g : S12.Address → ℝ → ℝ}
  {q : MosaicRequests} {u : MosaicMarks} {C : ℕ → Bool → ℝ} {q' : MosaicRequests} {u' : MosaicMarks} {C' : ℕ → Bool → ℝ}
theorem mother_lt {b n} (h : Encodable.encode (kid b n) < m) : Encodable.encode b < m := (P1991.encode_kid b n).trans_lt h

variable (E : Setting v v' γ γ' z a m φ θ g q u C q' u' C')
include E

theorem Setting.pair_fn {d d₁ d₂} (h : RingPair v v' m φ θ d d₁) (h' : RingPair v v' m φ θ d d₂) : d₁ = d₂ := by
  rcases h with ⟨h1,h2⟩ | ⟨b,n,n',s,τ,L,L',hb,rfl,rfl,k,k'⟩ <;> rcases h' with ⟨h1',h2'⟩ | ⟨b₁,n₁,n₁',s₁,τ₁,L₁,L₁',hb₁,e,rfl,j,j'⟩
  · rw [h2,h2']
  · exact absurd (e.symm.trans h1) (P1553.kid_ne _ _)
  · exact absurd h1' (P1553.kid_ne _ _)
  · obtain ⟨rfl,rfl⟩ := kid_both e
    obtain ⟨rfl,-⟩ := kid_unique E.fine k j
    rw [E.fine'.apart _ _ _ _ _ _ k'.1 j'.1]

theorem Setting.pair_inj {d d₁ d₂} (h : RingPair v v' m φ θ d₁ d) (h' : RingPair v v' m φ θ d₂ d) : d₁ = d₂ := by
  rcases h with ⟨h1,h2⟩ | ⟨b,n,n',s,τ,L,L',hb,rfl,rfl,k,k'⟩ <;> rcases h' with ⟨h1',h2'⟩ | ⟨b₁,n₁,n₁',s₁,τ₁,L₁,L₁',hb₁,rfl,e,j,j'⟩
  · rw [h1,h1']
  · exact absurd (e.symm.trans h2) (P1553.kid_ne _ _)
  · exact absurd h2' (P1553.kid_ne _ _)
  · obtain ⟨e1,rfl⟩ := kid_both e
    obtain rfl := E.cuts.inj _ _ hb hb₁ e1
    obtain rfl := (θ b).injective (kid_unique E.fine' k' j').1
    rw [E.fine.apart _ _ _ _ _ _ k.1 j.1]

theorem Setting.kid_eq {b n} (h : Encodable.encode (kid b n) < m) : ∃ n', φ (kid b n) = kid (φ b) n' := by
  obtain ⟨n',h1,-⟩ := E.partners.kids b n (mother_lt h) h
  exact ⟨n',h1⟩

theorem Setting.kid_back {b b₁ n'} (hb : Encodable.encode b < m) (h : φ b = kid b₁ n') : ∃ a n, b = kid a n ∧ b₁ = φ a ∧ Encodable.encode a < m := by
  rcases P1553.root_or_kid b with (rfl | rfl) | ⟨a,n,rfl⟩
  · rw [E.partners.blue] at h; exact absurd h.symm (P1553.kid_ne _ _)
  · rw [E.partners.red] at h; exact absurd h.symm (kid_red _ _)
  · obtain ⟨n₁,h1⟩ := E.kid_eq hb
    exact ⟨a,n,rfl,(kid_both (h.symm.trans h1)).1,mother_lt hb⟩

theorem Setting.ring_mono {d d' c₁ c₂} (h : RingPair v v' m φ θ d d') (h1 : c₁ ∈ Icc (0:ℝ) 1) (h2 : c₂ ∈ Icc (0:ℝ) 1) : g d c₁ < g d c₂ ↔ c₁ < c₂ := (E.twinned.ring d d' h).1.mono.lt_iff_lt h1 h2

/-- **The callers with numbers below m are twins.** -/
theorem Setting.twin {b} (hb : Encodable.encode b < m) : Twin (duo v v' m φ θ g b) where
  fine := E.fine
  fine' := E.fine'
  sides := E.sides
  sides' := E.sides'
  node := nd_eq E.fine b
  node' := nd_eq E.fine' (φ b)
  there l H d c h := by
    obtain ⟨H',d',h1,h2⟩ := E.twinned.there b l H d c hb h
    exact ⟨H',d',_,⟨h1,(here_frac h).1,(here_frac h).2,rfl⟩,h2⟩
  back l H' d' c' h := by
    obtain ⟨H,d,c,h1,h2,h3⟩ := E.twinned.back b l H' d' c' hb h
    exact ⟨H,d,c,⟨h1,(here_frac h3).1,(here_frac h3).2,h2⟩,h3⟩
  order l H₁ H₁' H₂ H₂' := by
    rintro ⟨d,c,d',_,⟨h1,-,-,rfl⟩,h2,h3⟩ ⟨e,x,e',_,⟨k1,-,-,rfl⟩,k2,k3⟩
    exact E.twinned.order b l _ _ _ _ _ _ _ _ _ _ hb h2 k2 h1 k1 h3 k3
  fn := by
    rintro d c d₁ c₁ d₂ c₂ ⟨h1,-,-,rfl⟩ ⟨k1,-,-,rfl⟩
    exact ⟨E.pair_fn h1 k1,rfl⟩
  inj := by
    rintro d c d₁ c₁ d₂ c₂ ⟨h1,h2,h3,h4⟩ ⟨k1,k2,k3,k4⟩
    obtain rfl := E.pair_inj h1 k1
    exact ⟨rfl,(E.twinned.ring _ _ h1).1.mono.injOn ⟨h2.le,h3.le⟩ ⟨k2.le,k3.le⟩ (h4.symm.trans k4)⟩
  aim := by
    obtain ⟨d,d',c,h1,h2,h3⟩ := E.twinned.aim b _ _ hb (nd_eq E.fine b) (nd_eq E.fine' (φ b))
    exact ⟨d,c,d',_,⟨h1,(here_frac h2).1,(here_frac h2).2,rfl⟩,h2,h3⟩
  dense := by
    refine dense_rim E.fine E.sides (fun b => Encodable.encode b < m) (fun b n h => mother_lt h) (fun b hb => ?_) _ b _ le_rfl hb (nd_eq E.fine b)
    obtain ⟨d,d',c,h1,h2,h3⟩ := E.twinned.aim b _ _ hb (nd_eq E.fine b) (nd_eq E.fine' (φ b))
    exact ⟨_,_,_,h2⟩
  dense' := by
    refine dense_rim E.fine' E.sides' (fun b' => ∃ b, Encodable.encode b < m ∧ b' = φ b) ?_ ?_ _ (φ b) _ le_rfl ⟨b,hb,rfl⟩ (nd_eq E.fine' (φ b))
    · rintro b₁ n ⟨b,hb,h⟩
      obtain ⟨a,-,-,h1,h2⟩ := E.kid_back hb h.symm
      exact ⟨a,h2,h1⟩
    · rintro _ ⟨b,hb,rfl⟩
      obtain ⟨d,d',c,h1,h2,h3⟩ := E.twinned.aim b _ _ hb (nd_eq E.fine b) (nd_eq E.fine' (φ b))
      exact ⟨_,_,_,h3⟩

theorem Setting.source {b} (hb : Encodable.encode b < m) : Source (duo v v' m φ θ g b) := by
  rcases E.twinned.source b _ _ hb (nd_eq E.fine b) (nd_eq E.fine' (φ b)) with h | ⟨d,d',c,h1,h2,h3⟩
  · exact .inl h
  · exact .inr ⟨d,c,d',_,⟨h1,(here_frac h2).1,(here_frac h2).2,rfl⟩,h2,h3⟩

/-- Fractions of partner rings. -/
theorem Setting.frac {b d d' c} (h : RingPair v v' m φ θ d d') (h0 : 0 ≤ c) (h1 : c ≤ 1) : Frac (duo v v' m φ θ g b) d d' c (g d c) where
  low := h0
  high := h1
  low' := by
    rw [← (E.twinned.ring _ _ h).1.zero]
    exact (E.twinned.ring _ _ h).1.mono.monotoneOn ⟨le_rfl,zero_le_one⟩ ⟨h0,h1⟩ h0
  high' := by
    conv_rhs => rw [← (E.twinned.ring _ _ h).1.one]
    exact (E.twinned.ring _ _ h).1.mono.monotoneOn ⟨h0,h1⟩ ⟨zero_le_one,le_rfl⟩ h1
  sep := by
    rintro x _ ⟨-,h2,h3,rfl⟩
    have := E.ring_mono h ⟨h2.le,h3.le⟩ ⟨h0,h1⟩
    exact ⟨fun k => (this.2 k).le,fun k => (this.1 k).le⟩
  own := by
    rintro e x e' x' ⟨k,-⟩
    exact ⟨fun e1 => E.pair_fn (e1 ▸ k) h,fun e1 => E.pair_inj (e1 ▸ k) h⟩

/-- **A designated jump of y** is the partner of the one of x. -/
theorem Setting.picked {b i r' n' s τ' f L'} (hb : Encodable.encode b < m) (h : Picked v' q' u' i r' (φ b) n' s τ') (hk : Kid v' (φ b) n' s τ' f L') : ∃ r n τ L, Picked v q u i r b n s τ ∧ r.isChunk = r'.isChunk ∧
    τ' = θ b τ ∧ φ (kid b n) = kid (φ b) n' ∧ Encodable.encode (kid b n) < m ∧ Kid v b n s τ f L := by
  obtain ⟨r,n,τ,h1,h2,h3,h4,h5⟩ := E.cuts.jump i r' b n' s τ' hb h
  obtain ⟨p,p',k1,k2,k3,-⟩ := (E.partners.route _ h5).nodes
  obtain ⟨-,c,e1,e2,-⟩ := hk
  rw [h4] at k2
  cases Option.some.inj (k2.symm.trans e1)
  obtain ⟨_,_,_,-,-,-,-,-,h6⟩ := id h1.2.2
  exact ⟨r,n,τ,perimOf p,h1,h2,h3,h4,h5,h6,p,k1,(congrArg Prod.fst k3).symm.trans e2,rfl⟩

omit E

/-! ### Ticks -/

theorem jumpIs_unique (F : TreeFine v) {i A b n k τ n' k' τ'} (h : JumpIs v q u i A b n k τ) (h' : JumpIs v q u i A b n' k' τ') : n = n' ∧ τ = τ' := by
  obtain ⟨r,f,ε,q1,-,q3,q4,q5,q6⟩ := h
  obtain ⟨r₂,f₂,ε₂,p1,-,p3,p4,p5,p6⟩ := h'
  cases q1.symm.trans p1
  cases q3.symm.trans p3
  obtain rfl := picks_unique F (by exact_mod_cast q4) q5 p5
  exact ⟨rfl,F.once _ _ _ _ _ _ q6 p6⟩

theorem time_unique (F : TreeFine v) {x A b t c c'} (h : TimeOf v q u x A b t c) (h' : TimeOf v q u x A b t c') : c = c' := by
  cases t with
  | start => exact Eq.trans h (Eq.symm h')
  | stop => exact h.elim
  | mark => exact Prod.ext (NNReal.eq (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm)
  | beforeJump i | afterJump i =>
    obtain ⟨h1,n,k,h2⟩ := h
    obtain ⟨h1',n',k',h2'⟩ := h'
    exact Prod.ext (jumpIs_unique F h2 h2').2 (h1.trans h1'.symm)

/-- **A tick is one cut.** -/
theorem tick_unique (F : TreeFine v) {b t c c'} (h : TickIs v q u C b t c) (h' : TickIs v q u C b t c') : c = c' := by
  cases t with
  | start => exact h.2.trans h'.2.symm
  | first i | last i =>
    obtain ⟨-,r,h1,-,h2⟩ := h
    obtain ⟨-,r',h1',-,h2'⟩ := h'
    cases h1.symm.trans h1'
    exact time_unique F h2 h2'

theorem time_good {x A b t c} (h : TimeOf v q u x A b t c) : Good c := by
  cases t with
  | start => rw [show c = origin from h]; exact good_true 0
  | stop => exact h.elim
  | mark => intro e; rw [h.2] at e; cases e
  | afterJump => intro e; rw [h.1] at e; cases e
  | beforeJump =>
    obtain ⟨-,n,k,-,-,-,-,-,-,-,-,p,c,-,-,-,h1,-⟩ := h
    exact fun _ => h1

theorem tick_good {b t c} (h : TickIs v q u C b t c) : Good c := by
  cases t with
  | start => rw [h.2]; exact good_true 0
  | first | last => obtain ⟨-,_,-,-,h2⟩ := h; exact time_good h2

theorem tick_live {b p t c} (hp : nodeAt v b = some p) (h : TickIs v q u C b t c) : (c.1 : ℝ≥0∞) < lifeOf p := by
  obtain ⟨p',h1,h2⟩ := h.1
  cases Option.some.inj (hp.symm.trans h1); exact h2

/-- The cuts at a designated jump. -/
theorem jump_ticks {i r b n s τ} (h : Picked v q u i r b n s τ) : TickIs v q u C b (.first i) (τ,false) ∧ TickIs v q u C b (.last i) (τ,true) := by
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨r₁,f,ε,q1,-,q3,-,-,p,c,e1,-,-,-,e2,-⟩ := id h3
  cases h1.symm.trans q1
  have hl : Alive v b τ := ⟨p,e1,e2⟩
  constructor
  · refine ⟨hl,r,h1,h2,?_⟩
    cases r <;> first | exact ⟨rfl,n,_,h3⟩ | cases q3
  · refine ⟨hl,r,h1,h2,?_⟩
    cases r <;> first | exact ⟨rfl,n,_,h3⟩ | cases q3

theorem frac_range {x t c} (h : FracOf x t c) : 0 ≤ c ∧ c ≤ 1 := by
  cases t with
  | start => rw [show c = 0 from h]; exact ⟨le_rfl,zero_le_one⟩
  | stop => rw [show c = 1 from h]; exact ⟨zero_le_one,le_rfl⟩
  | mark => exact ⟨h.2.1.le,h.2.2.le⟩
  | beforeJump => exact h.elim
  | afterJump => exact h.elim

end CriticalFK.P2191
