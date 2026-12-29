import CriticalFK.P1553End

/-! P2043, part 1: **one mate up to the end, without children** (`follow`, `Follow.jump_eq`, `cut_iff`, `piece_eq`): as `P1553.follow`, but only from arrivals, jumps, breaks and readouts, since the
statement on children is what is proved here. Cuts of the two addresses have the same NUMBERS, since jumps have the same sizes. No probability. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2043
open CriticalFK.I01
open P1552 P1553
open P598 (kid)

/-- What the neighbouring statements say about two explorations in one part P of W. -/
structure Near (W P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop where
  arrivals : Arrivals P O w V w' V'
  jumps : Jumps W P O w V w' V'
  breaks : Breaks P O w V w' V'
  readouts : Readouts W P O w V w' V'
  rims : Rims P O w V w' V'

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits}

theorem follow (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hR : Near W P O w V w' V')
    (hPO : onSphere P ⊆ onSphere O) (hPW : onSphere P ⊆ onSphere W) {a : S12.Address} {u₀ : ℝ≥0} (hau : (V a).start ≤ u₀)
    (hu : (u₀ : ℝ≥0∞) < life w.2 (V a).caller (V a).goal) (hrem : remnant w.2 (V a).caller (V a).goal u₀ ⊆ onSphere P) :
    ∃ m k γ₀ H b, Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b := by
  set n := (V a).caller with hn
  set j := (V a).goal with hj
  have hv : Visited V n := ⟨a,rfl⟩
  obtain ⟨m,k,haim,htar,hmate⟩ := hR.arrivals n hv j u₀ hu hrem
  have hP : ∀ x, u₀ ≤ x → (x : ℝ≥0∞) < life w.2 n j → track w.2 n j x ∈ onSphere P := fun x h1 h2 => hrem (hF.around n hv j u₀ x h1 h2)
  have hi := h.level.inj n hv j
  -- the length of what is left
  obtain ⟨L,hL⟩ : ∃ L : ℝ≥0, life w.2 n j = L := ⟨_,(ENNReal.coe_toNNReal (hF.finite n hv j).ne).symm⟩
  have huL : u₀ < L := by rw [hL] at hu; exact_mod_cast hu
  obtain ⟨H,rfl⟩ := exists_add_of_le huL.le
  have hH : 0 < H := pos_of_lt_add_right huL
  have hlt : ∀ x : ℝ≥0, ((u₀ + x : ℝ≥0) : ℝ≥0∞) < life w.2 n j ↔ x < H := fun x => by
    rw [hL]; exact ⟨fun hx => (add_lt_add_iff_left u₀).1 (by exact_mod_cast hx),fun hx => by exact_mod_cast (add_lt_add_iff_left u₀).2 hx⟩
  have between : ∀ x < H, ∃ r : ℝ≥0, u₀ + x < r ∧ (r : ℝ≥0∞) < life w.2 n j := fun x hx => by
    obtain ⟨y,h1,h2⟩ := exists_between hx
    exact ⟨u₀ + y,(add_lt_add_iff_left _).2 h1,(hlt y).2 h2⟩
  -- the mates have one common shift
  obtain ⟨r₁,hr₁,hr₁'⟩ := between 0 hH
  rw [add_zero] at hr₁
  obtain ⟨ρ₁,M₁⟩ := hmate r₁ hr₁.le hr₁'
  have hm : Visited V' m := M₁.right
  have hi' := h'.level.inj m hm k
  have inP : ∀ r : ℝ≥0, (r : ℝ≥0∞) < life w.2 n j → ∀ x ∈ Icc u₀ r, track w.2 n j x ∈ onSphere P := fun r hr x hx =>
    hP x hx.1 (lt_of_le_of_lt (by exact_mod_cast hx.2) hr)
  obtain ⟨γ₀,hγ₁⟩ := together h.level h'.level hR.readouts hPO M₁ hr₁ (inP r₁ hr₁')
  obtain ⟨g₁,e₁⟩ := hγ₁ 0 (by rwa [add_zero])
  rw [add_zero, add_zero] at e₁
  rw [add_zero] at g₁
  have g₁' : (γ₀ : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast g₁) M₁.alive'
  have key : ∀ r : ℝ≥0, u₀ < r → (r : ℝ≥0∞) < life w.2 n j → ∃ ρ, Mates O w.2 V n j r w'.2 V' m k ρ ∧
      ∀ x : ℝ≥0, u₀ + x < r → γ₀ + x < ρ ∧ track w'.2 m k (γ₀ + x) = track w.2 n j (u₀ + x) := fun r hr hr' => by
    obtain ⟨ρ,M⟩ := hmate r hr.le hr'
    obtain ⟨γ,hγ⟩ := together h.level h'.level hR.readouts hPO M hr (inP r hr')
    obtain ⟨g,e⟩ := hγ 0 (by rwa [add_zero])
    rw [add_zero, add_zero] at e
    rw [add_zero] at g
    obtain rfl := hi' (lt_trans (by exact_mod_cast g) M.alive') g₁' (e.trans e₁.symm)
    exact ⟨ρ,M,hγ⟩
  have run : ∀ x < H, ((γ₀ + x : ℝ≥0) : ℝ≥0∞) < life w'.2 m k ∧ track w'.2 m k (γ₀ + x) = track w.2 n j (u₀ + x) := fun x hx => by
    obtain ⟨r,h1,h2⟩ := between x hx
    obtain ⟨ρ,M,hγ⟩ := key r (lt_of_le_of_lt le_self_add h1) h2
    exact ⟨lt_trans (by exact_mod_cast (hγ x h1).1) M.alive',(hγ x h1).2⟩
  -- one address follows
  obtain ⟨b,hb⟩ := h'.coverings.covered m hm k γ₀ g₁'
  have hfol : ∀ x < H, Covers w'.2 V' m k (γ₀ + x) b := fun x hx => by
    obtain ⟨r,h1,h2⟩ := between x hx
    obtain ⟨ρ,M,hγ⟩ := key r (lt_of_le_of_lt le_self_add h1) h2
    exact stays h'.coverings hR.breaks M (inP r h2) hγ (fun y hy hyr => covers_self a (hau.trans hy) hyr h2) hb x h1
  have meet : ∀ x < H, ∃ r ρ, Meet P O w.2 V n j (u₀ + x) r w'.2 V' m k (γ₀ + x) ρ := fun x hx => by
    obtain ⟨r,h1,h2⟩ := between x hx
    obtain ⟨ρ,M,hγ⟩ := key r (lt_of_le_of_lt le_self_add h1) h2
    exact ⟨r,ρ,M,h1,(hγ x h1).1,(hγ x h1).2.symm,hP _ le_self_add ((hlt x).2 hx)⟩
  have hinc : ∀ σ, ∀ x < H, side w.2 n j σ (u₀ + x) - side w.2 n j σ u₀ = side w'.2 m k σ (γ₀ + x) - side w'.2 m k σ γ₀ := fun σ x hx => by
    obtain ⟨r,h1,h2⟩ := between x hx
    obtain ⟨ρ,M,hγ⟩ := key r (lt_of_le_of_lt le_self_add h1) h2
    exact (hR.readouts n j r m k ρ M u₀ x γ₀ x h1 (hγ x h1).1 e₁.symm (hγ x h1).2.symm fun z hz => inP r h2 z ⟨hz.1,hz.2.trans h1.le⟩).2 σ
      fun z hz hzj => (piece_in hz.1 (lt_of_le_of_lt (by exact_mod_cast hz.2) ((hlt x).2 hx)) hzj).trans (hrem.trans hPW)
  -- both begin at the time 0, or none
  have hzO : track w.2 n j u₀ ∈ onSphere O := hPO (hP u₀ le_rfl hu)
  have B1 : Before w.2 n j (track w.2 n j u₀) (track w.2 n j r₁) := ⟨_,_,hr₁.le,hr₁',rfl,rfl⟩
  have B2 : Before w'.2 m k (track w.2 n j u₀) (track w.2 n j r₁) := ⟨_,_,g₁.le,M₁.alive',e₁,M₁.point.symm⟩
  have hz : u₀ = 0 ↔ γ₀ = 0 := by
    constructor
    · intro e
      by_contra h0
      obtain ⟨y,hy,hyO⟩ := just_before (h'.level.cont m hm k) g₁' (by rw [e₁]; exact hzO) h0
      have hyl : (y : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast hy) g₁'
      obtain ⟨x1,x2,hx,hx2,f1,f2⟩ := ((M₁.past _ hyO _ hzO).2 ⟨⟨y,γ₀,hy.le,g₁',rfl,e₁⟩,B2⟩).1
      obtain rfl := hi hx2 hu f2
      rw [e] at hx
      obtain rfl := le_antisymm hx zero_le
      rw [← e, ← e₁] at f1
      exact hy.ne (hi' hyl g₁' f1.symm)
    · intro e
      by_contra h0
      obtain ⟨y,hy,hyO⟩ := just_before (h.level.cont n hv j) hu hzO h0
      have hyl : (y : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast hy) hu
      obtain ⟨x1,x2,hx,hx2,f1,f2⟩ := ((M₁.past _ hyO _ hzO).1 ⟨⟨y,u₀,hy.le,hu,rfl,rfl⟩,B1⟩).1
      obtain rfl := hi' hx2 g₁' (f2.trans e₁.symm)
      rw [e] at hx
      obtain rfl := le_antisymm hx zero_le
      rw [← e, e₁] at f1
      exact hy.ne (hi hyl hu f1.symm)
  exact ⟨m,k,γ₀,H,b,hH,hL,hm,M₁.look,haim,htar,run,meet,hinc,hfol,hz⟩


/-! ### Jumps after a shift of time -/

theorem left_shift (u : ℝ≥0) {x : ℝ≥0} (hx : 0 < x) : 𝓝[<] (u + x) = map (fun h => u + h) (𝓝[<] x) := by
  refine le_antisymm (fun s hs => ?_) (shift_tendsto u x)
  obtain ⟨l,hl,hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hx).1 (mem_map.1 hs)
  refine (mem_nhdsLT_iff_exists_Ioo_subset' (show u + l < u + x from (add_lt_add_iff_left u).2 hl)).2 ⟨u + l,(add_lt_add_iff_left u).2 hl,fun y hy => ?_⟩
  obtain ⟨z,rfl⟩ := exists_add_of_le (le_self_add.trans hy.1.le)
  exact hs ⟨(add_lt_add_iff_left u).1 hy.1,(add_lt_add_iff_left u).1 hy.2⟩

theorem leftLim_shift {f g : ℝ≥0 → ℝ} {u γ H x : ℝ≥0} (h0 : 0 < x) (hx : x < H) (h : ∀ y < H, f (u + y) = g (γ + y)) :
    Function.leftLim f (u + x) = Function.leftLim g (γ + x) := by
  have e : map f (𝓝[<] (u + x)) = map g (𝓝[<] (γ + x)) := by
    rw [left_shift u h0, left_shift γ h0, map_map, map_map]
    refine map_congr (eventually_nhdsWithin_of_forall fun y hy => h y (lt_trans hy hx))
  have n1 : (𝓝[<] (u + x)).NeBot := by rw [left_shift u h0]; have := nhdsLT_neBot_of_exists_lt ⟨0,h0⟩; exact this.map _
  have n2 : (𝓝[<] (γ + x)).NeBot := by rw [left_shift γ h0]; have := nhdsLT_neBot_of_exists_lt ⟨0,h0⟩; exact this.map _
  by_cases ht : ∃ y, Tendsto f (𝓝[<] (u + x)) (𝓝 y)
  · obtain ⟨y,hy⟩ := ht
    have hy' : Tendsto g (𝓝[<] (γ + x)) (𝓝 y) := by unfold Tendsto at hy ⊢; rwa [← e]
    rw [leftLim_eq_of_tendsto hy, leftLim_eq_of_tendsto hy']
  · have ht' : ¬∃ y, Tendsto g (𝓝[<] (γ + x)) (𝓝 y) := by unfold Tendsto at ht ⊢; rwa [← e]
    rw [leftLim_eq_of_not_tendsto f ht, leftLim_eq_of_not_tendsto g ht', h x hx]

section Lemmas
variable {a b : S12.Address} {m k : ℕ} {u₀ γ₀ H : ℝ≥0}

/-- The two addresses jump by the same amount. -/
theorem jump_eq (hF : Finish w V) (hF' : Finish w' V') (hf : Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b)
    (ho : Own w (V a).caller (V a).goal u₀ w' m k (V' b).goal γ₀ H) {x : ℝ≥0} (hx : x < H) (h0 : 0 < x) (σ : S07.Side) :
    P1552.jump w.2 (V a).caller (V a).goal σ (u₀ + x) = P1552.jump w'.2 m (V' b).goal σ (γ₀ + x) := by
  have hs := hf.sides hF hF' ho σ
  exact congrArg₂ (· - ·) (hs x hx) (leftLim_shift h0 hx hs)

/-- Pieces inside P are the same. -/
theorem piece_eq (hR : Near W P O w V w' V') (hPW : onSphere P ⊆ onSphere W)
    (hP : remnant w.2 (V a).caller (V a).goal u₀ ⊆ onSphere P)
    (hf : Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b) (ho : Own w (V a).caller (V a).goal u₀ w' m k (V' b).goal γ₀ H)
    {x : ℝ≥0} (hx : x < H) (h0 : 0 < x) {σ : S07.Side} (hj : P1552.jump w.2 (V a).caller (V a).goal σ (u₀ + x) ≠ 0) :
    closure (piece w.2 (V a).caller (V a).goal σ (u₀ + x)) = closure (piece w'.2 m (V' b).goal σ (γ₀ + x)) := by
  obtain ⟨r,ρ,M⟩ := hf.meet x hx
  have p1 : 0 < u₀ + x := add_pos_of_nonneg_of_pos zero_le h0
  have p2 : 0 < γ₀ + x := add_pos_of_nonneg_of_pos zero_le h0
  obtain ⟨-,-,h3,h4⟩ := hR.jumps _ _ _ _ _ _ _ _ M p1 p2 σ
  rw [((((ho.own x hx).2 _ le_rfl).2 σ).2 p2).2]
  have i1 := ((piece_in (lt_add_of_pos_right _ h0) ((time_iff hf.life x).2 hx) hj).trans hP).trans hPW
  rwa [inter_eq_left.2 i1, inter_eq_left.2 (h3.1 i1)] at h4

theorem later_iff (hF : Finish w V) (hF' : Finish w' V') (hf : Follow P O w V (V a).caller (V a).goal (V a).start w' V' m k (V' b).start H b)
    (ho : Own w (V a).caller (V a).goal (V a).start w' m k (V' b).goal (V' b).start H) (x : ℝ≥0) (σ : S07.Side) :
    ((V a).Later w.2.1 ((V a).start + x,σ) ↔ (V' b).Later w'.2.1 ((V' b).start + x,σ)) ∧
      ((V a).Later w.2.1 ((V a).start + x,σ) → (V a).size w.2.1 ((V a).start + x,σ) = (V' b).size w'.2.1 ((V' b).start + x,σ)) := by
  obtain ⟨c1,-⟩ := hf.covers 0 hf.pos
  have hl := ho.life
  have hJ := fun (h0 : 0 < x) (hx : x < H) => jump_eq hF hF' hf ho hx h0 σ
  rw [← c1] at hl hJ
  have key : ∀ {A : Prop}, ((V a).start < (V a).start + x ↔ 0 < x) := fun {_} => lt_add_iff_pos_right _
  have E : ∀ {D : K13.Data} {U : K13.Visit} (h0 : 0 < x), U.Later D.1 (U.start + x,σ) ↔
      ((U.start + x : ℝ≥0) : ℝ≥0∞) < life D U.caller U.goal ∧ P1552.jump D U.caller U.goal σ (U.start + x) ≠ 0 := fun h0 =>
    ⟨fun h => h.1.2,fun h => ⟨⟨add_pos_of_nonneg_of_pos zero_le h0,h⟩,lt_add_of_pos_right _ h0⟩⟩
  have Z : ∀ {D : K13.Data} {U : K13.Visit}, U.Later D.1 (U.start + x,σ) → 0 < x := fun h => (lt_add_iff_pos_right _).1 h.2
  constructor
  · constructor
    · intro h
      have h0 := Z h
      obtain ⟨h1,h2⟩ := (E h0).1 h
      have hx := (time_iff hf.life x).1 h1
      exact (E h0).2 ⟨(time_iff hl x).2 hx,by rwa [← hJ h0 hx]⟩
    · intro h
      have h0 := Z h
      obtain ⟨h1,h2⟩ := (E h0).1 h
      have hx := (time_iff hl x).1 h1
      exact (E h0).2 ⟨(time_iff hf.life x).2 hx,by rwa [hJ h0 hx]⟩
  · intro h
    have h0 := Z h
    have hx := (time_iff hf.life x).1 ((E h0).1 h).1
    exact congrArg abs (hJ h0 hx)

/-- **Cuts have the same numbers.** -/
theorem cut_iff (hF : Finish w V) (hF' : Finish w' V') (hf : Follow P O w V (V a).caller (V a).goal (V a).start w' V' m k (V' b).start H b)
    (ho : Own w (V a).caller (V a).goal (V a).start w' m k (V' b).goal (V' b).start H) (i : ℕ) (x : ℝ≥0) (σ : S07.Side) :
    (V a).Cut w.2.1 i ((V a).start + x,σ) ↔ (V' b).Cut w'.2.1 i ((V' b).start + x,σ) := by
  have hI := later_iff hF hF' hf ho
  have T : ∀ {D : K13.Data} {U : K13.Visit} {l : ℝ≥0 × S07.Side}, U.Later D.1 l → ∃ y, l = (U.start + y,l.2) := fun {D U l} h => by
    obtain ⟨y,hy⟩ := exists_add_of_le h.2.le
    exact ⟨y,Prod.ext hy rfl⟩
  have inj : ∀ s : ℝ≥0, Function.Injective fun l : ℝ≥0 × S07.Side => (s + l.1,l.2) := fun s l l' h => by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    exact Prod.ext (add_left_cancel h1) h2
  have im : ∀ {D : K13.Data} {U : K13.Visit} (z : ℝ), {l | U.Later D.1 l ∧ z < U.size D.1 l} =
      (fun l : ℝ≥0 × S07.Side => (U.start + l.1,l.2)) '' {l | U.Later D.1 (U.start + l.1,l.2) ∧ z < U.size D.1 (U.start + l.1,l.2)} := fun {D U} z => by
    ext l
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨y,hy⟩ := T h1
      rw [hy] at h1 h2
      exact ⟨(y,l.2),⟨h1,h2⟩,hy.symm⟩
    · rintro ⟨l',h1,rfl⟩; exact h1
  unfold K13.Visit.Cut
  by_cases hL : (V a).Later w.2.1 ((V a).start + x,σ)
  swap
  · exact ⟨fun h => absurd h.1 hL,fun h => absurd ((hI x σ).1.2 h.1) hL⟩
  have hL' := (hI x σ).1.1 hL
  have hsz := (hI x σ).2 hL
  rw [im, im, (inj _).encard_image, (inj _).encard_image, hsz]
  have e : {l : ℝ≥0 × S07.Side | (V a).Later w.2.1 ((V a).start + l.1,l.2) ∧ (V' b).size w'.2.1 ((V' b).start + x,σ) < (V a).size w.2.1 ((V a).start + l.1,l.2)} =
      {l | (V' b).Later w'.2.1 ((V' b).start + l.1,l.2) ∧ (V' b).size w'.2.1 ((V' b).start + x,σ) < (V' b).size w'.2.1 ((V' b).start + l.1,l.2)} := by
    ext l
    constructor
    · rintro ⟨h1,h2⟩; exact ⟨(hI _ _).1.1 h1,by rwa [← (hI _ _).2 h1]⟩
    · rintro ⟨h1,h2⟩; have h3 := (hI _ _).1.2 h1; exact ⟨h3,by rwa [(hI _ _).2 h3]⟩
  rw [e]
  refine and_congr (iff_of_true hL hL') (and_congr_right fun _ => ⟨fun h l hl hs => ?_,fun h l hl hs => ?_⟩)
  · obtain ⟨y,hy⟩ := T hl
    rw [hy] at hl hs ⊢
    have h3 := (hI _ _).1.2 hl
    have := h _ h3 (by rw [(hI _ _).2 h3]; exact hs)
    have h1 : _ + y = _ + x := congrArg Prod.fst this
    have h2 : l.2 = σ := congrArg Prod.snd this
    rw [add_left_cancel h1, h2]
  · obtain ⟨y,hy⟩ := T hl
    rw [hy] at hl hs ⊢
    have := h _ ((hI _ _).1.1 hl) (by rw [← (hI _ _).2 hl]; exact hs)
    have h1 : _ + y = _ + x := congrArg Prod.fst this
    have h2 : l.2 = σ := congrArg Prod.snd this
    rw [add_left_cancel h1, h2]

end Lemmas
end Two

end CriticalFK.P2043
#print axioms CriticalFK.P2043.follow
#print axioms CriticalFK.P2043.cut_iff
