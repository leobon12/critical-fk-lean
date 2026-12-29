import CriticalFK.P1552Route

/-! P1552: **one passage of the first input is a passage of the second** (`passage`), from the statements of the gaps for two copies. No probability here. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1552
open CriticalFK.I01
open K13 (Data)
open P598 (nodeAt signOf sourceOf lifeOf sideOf BornAt KidMatch kid)

/-- All five statements about two copies. -/
structure Match (W P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop where
  curves : Curves P O w V w' V'
  jumps : Jumps W P O w V w' V'
  breaks : Breaks P O w V w' V'
  readouts : Readouts W P O w V w' V'
  children : Children W P O w V w' V'

/-- All three statements about one copy. -/
structure Good (w : Full) (V : Visits) : Prop where
  tour : Tour w V
  births : Births w V
  coverings : Coverings w V
  level : Level w V

theorem shows_sides {w : Full} {V : Visits} {a : S12.Address} {p} (h : (V a).Shows w.2.1 a p) (k : Fin 2) (t : ℝ≥0) :
    sideOf p k t = side w.2 (V a).caller (V a).goal (sideIx k) ((V a).start + t) := by
  fin_cases k
  · exact (h.sides t).1
  · exact (h.sides t).2

theorem shows_life {w : Full} {V : Visits} {a : S12.Address} {p} (h : (V a).Shows w.2.1 a p) (t : ℝ≥0) :
    (t : ℝ≥0∞) < lifeOf p ↔ (((V a).start + t : ℝ≥0) : ℝ≥0∞) < life w.2 (V a).caller (V a).goal := by
  have : lifeOf p = life w.2 (V a).caller (V a).goal - (V a).start := h.life
  rw [this, lt_tsub_iff_left, ENNReal.coe_add]

theorem node_shows {w : Full} {V : Visits} (hT : Tour w V) (a : S12.Address) : ∃ p, nodeAt w.1.1 a = some p ∧ (V a).Shows w.2.1 a p := (hT.2 a).1

/-- A continuous curve which is in an open window at the time x stays there for a short time. -/
theorem goes_on {f : ℝ≥0 → Sph} {L : ℝ≥0∞} (hf : ContinuousOn f {u | (u : ℝ≥0∞) < L}) {x : ℝ≥0} (hx : (x : ℝ≥0∞) < L) {P : Window}
    (h : f x ∈ onSphere P) : ∃ r > x, (r : ℝ≥0∞) < L ∧ ∀ y ∈ Icc x r, f y ∈ onSphere P := by
  have ho : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < L} := isOpen_lt ENNReal.continuous_coe continuous_const
  have h1 : ∀ᶠ y : ℝ≥0 in 𝓝 x, (y : ℝ≥0∞) < L ∧ f y ∈ onSphere P :=
    Filter.Eventually.and (ho.mem_nhds hx) ((hf.continuousAt (ho.mem_nhds hx)).preimage_mem_nhds ((P202.isOpen_onSphere P).mem_nhds h))
  obtain ⟨r,hr,hs⟩ := (mem_nhdsGT_iff_exists_Ioc_subset (a := x)).1 (mem_nhdsWithin_of_mem_nhds h1)
  refine ⟨r,hr,(hs ⟨hr,le_rfl⟩).1,fun y hy => ?_⟩
  rcases hy.1.eq_or_lt with e | e
  · rwa [← e]
  · exact (hs ⟨e,hy.2⟩).2

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits} {n j m k : ℕ} {r ρ u γ : ℝ≥0} {a b : S12.Address}

/-- The children which two mates lose where they meet. -/
theorem kid_match (hB : Births w V) (hB' : Births w' V') (hR : Match W P O w V w' V') (hme : Meet P O w.2 V (V a).caller (V a).goal u r w'.2 V' m k γ ρ)
    (hu : 0 < u) (hγ : 0 < γ) (ha : Covers w.2 V (V a).caller (V a).goal u a) (hb : Covers w'.2 V' m k γ b) {σ : S07.Side} {i i' : ℕ}
    (hi : (V a).Cut w.2.1 i (u,σ)) (hi' : (V' b).Cut w'.2.1 i' (γ,σ)) : KidMatch .marks (points W) w.1.1 (kid a i) w'.1.1 (kid b i') := by
  obtain ⟨h1,h2,h3,h4⟩ := hR.jumps _ _ _ _ _ _ _ _ hme hu hγ σ
  obtain ⟨c1,c2,x,c3,c4,c5,c6⟩ := id hb
  obtain ⟨-,e⟩ := c6 γ c3.le
  obtain ⟨-,e⟩ := e σ
  obtain ⟨e1,e2⟩ := e hγ
  have k1 := hB.core _ _ _ _ hi
  have k2 := hB'.core _ _ _ _ hi'
  rw [c1, e2] at k2
  have s1 := hB.sign _ _ _ _ hi
  have s2 := hB'.sign _ _ _ _ hi'
  rw [c1, e1] at s2
  refine ⟨?_,fun hc => ?_,?_,?_⟩
  · rw [k1, k2]; exact h3
  · rw [k1] at hc
    exact hR.children _ _ _ _ _ _ _ _ hme _ _ ha hb _ _ _ hi hi' hc
  · rw [k1, k2]; exact h4
  · rw [s1, s2]; simp only [h1]

/-- **One passage.** -/
theorem passage (h : Good w V) (h' : Good w' V') (hR : Match W P O w V w' V') (hPO : onSphere P ⊆ onSphere O) {p : S12.PrimaryNode} {s t : ℝ≥0}
    (hp : nodeAt w.1.1 a = some p) (hst : s < t) (ht : (t : ℝ≥0∞) < lifeOf p) (hP : P598.trunk .marks w.1.1 a s t ⊆ onSphere P) :
    ∃ a' s', SamePassage .marks (points W) w.1.1 a s t w'.1.1 a' s' := by
  obtain ⟨p₀,hp₀,hs⟩ := node_shows h.tour a
  obtain rfl := Option.some.inj (hp₀.symm.trans hp)
  set n := (V a).caller with hn
  set j := (V a).goal with hj
  set σ₀ := (V a).start with hσ
  have hv : Visited V n := ⟨a,rfl⟩
  have ht' := (shows_life hs t).1 ht
  rw [h.births.trunk a s t hst ht'] at hP
  -- a little more time
  obtain ⟨r,hr,hrl,hrP⟩ := goes_on (h.level.cont n hv j) ht' (hP ⟨_,⟨by gcongr,le_rfl⟩,rfl⟩)
  have hP' : ∀ x ∈ Icc (σ₀ + s) r, track w.2 n j x ∈ onSphere P := fun x hx => by
    rcases le_total x (σ₀ + t) with hx' | hx'
    · exact hP ⟨x,⟨hx.1,hx'⟩,rfl⟩
    · exact hrP x ⟨hx',hx.2⟩
  have hsr : σ₀ + s < r := lt_of_le_of_lt (by gcongr) hr
  have hzP := hP' r ⟨hsr.le,le_rfl⟩
  -- the mate
  have hzz : Before w.2 n j (track w.2 n j r) (track w.2 n j r) := ⟨r,r,le_rfl,hrl,rfl,rfl⟩
  obtain ⟨m,k,hm,hlook,hz',hpast⟩ := hR.curves n hv j _ hzP ((h.level.line n hv j _ _).1 hzz)
  obtain ⟨ρ,ρ',-,hρ,-,hρz⟩ := (h'.level.line m hm k _ _).2 hz'
  have hM : Mates O w.2 V n j r w'.2 V' m k ρ' := ⟨hv,hm,hlook,hrl,hρ,hρz.symm,hPO hzP,fun x hx y hy => by
    simpa only [h.level.line n hv j, h'.level.line m hm k] using hpast x hx y hy⟩
  clear hz' hpast
  obtain ⟨γ₀,hγ⟩ := together h.level h'.level hR.readouts hPO hM hsr hP'
  have hγ0 := hγ 0 (by rwa [add_zero])
  rw [add_zero, add_zero] at hγ0
  have ha : ∀ x, σ₀ + s ≤ x → x < r → Covers w.2 V n j x a := fun x hx hxr => covers_self a (le_self_add.trans hx) hxr hrl
  obtain ⟨b,hb⟩ := h'.coverings.covered m hm k γ₀ (lt_trans (by exact_mod_cast hγ0.1) hρ)
  have hst' := stays h'.coverings hR.breaks hM hP' hγ ha hb
  have hsum : ∀ x : ℝ≥0, σ₀ + (s + x) = σ₀ + s + x := fun x => (add_assoc _ _ _).symm
  have hH : ∀ x ≤ t - s, σ₀ + s + x < r := fun x hx => by
    refine lt_of_le_of_lt ?_ hr
    rw [add_assoc]
    have : s + x ≤ t := by
      calc s + x ≤ s + (t - s) := by gcongr
        _ = t := add_tsub_cancel_of_le hst.le
    gcongr
  obtain ⟨q,hq,hqs⟩ := node_shows h'.tour b
  obtain ⟨b1,b2,R,b3,b4,b5,b6⟩ := hst' (t - s) (hH _ le_rfl)
  have hs' : (V' b).start + (γ₀ - (V' b).start) = γ₀ := add_tsub_cancel_of_le hb.2.1
  have hsum' : ∀ x : ℝ≥0, (V' b).start + (γ₀ - (V' b).start + x) = γ₀ + x := fun x => by rw [← add_assoc, hs']
  have hme : ∀ x ≤ t - s, Meet P O w.2 V n j (σ₀ + s + x) r w'.2 V' m k (γ₀ + x) ρ' := fun x hx =>
    ⟨hM,hH x hx,(hγ x (hH x hx)).1,(hγ x (hH x hx)).2.symm,hP' _ ⟨le_self_add,(hH x hx).le⟩⟩
  have hme0 := hme 0 zero_le
  rw [add_zero, add_zero] at hme0
  obtain ⟨g1,g2,g3⟩ := hR.breaks _ _ _ _ _ _ _ _ hme0 a b (ha _ le_rfl hsr) hb
  have hag : ∀ x ≤ t - s, γ₀ + x ≤ R := fun x hx => le_trans (by gcongr) b3.le
  have hsz : s = 0 ↔ γ₀ - (V' b).start = 0 := by
    have e1 : s = 0 ↔ (V a).start = σ₀ + s := by rw [← hσ]; exact ⟨fun e => by rw [e, add_zero],fun e => by simpa using e.symm⟩
    rw [e1, g1]
    exact ⟨fun e => by rw [e, tsub_self],fun e => le_antisymm hb.2.1 (tsub_eq_zero_iff_le.1 e)⟩
  -- jumps of the first are jumps of the second
  have hjump : ∀ (x : ℝ≥0) (c : S07.Side), 0 < x → x ≤ t - s →
      (jump w.2 n j c (σ₀ + s + x) ≠ 0 ↔ jump w'.2 m (V' b).goal c (γ₀ + x) ≠ 0) := fun x c h0 hx => by
    obtain ⟨h1,h2,-⟩ := hR.jumps _ _ _ _ _ _ _ _ (hme x hx) (add_pos_of_nonneg_of_pos zero_le h0) (add_pos_of_nonneg_of_pos zero_le h0) c
    rw [((b6 _ (hag x hx)).2 c).2 (add_pos_of_nonneg_of_pos zero_le h0) |>.1, ne_iff_lt_or_gt, ne_iff_lt_or_gt, h1, h2]
  have hlb : ∀ x ≤ t - s, ((γ₀ + x : ℝ≥0) : ℝ≥0∞) < life w'.2 m (V' b).goal := fun x hx =>
    lt_of_le_of_lt (by exact_mod_cast hag x hx) b4
  have hla : ∀ x ≤ t - s, ((σ₀ + s + x : ℝ≥0) : ℝ≥0∞) < life w.2 n j := fun x hx => lt_trans (by exact_mod_cast hH x hx) hrl
  have hkid : ∀ (x : ℝ≥0) (c : S07.Side) i i', 0 < x → x ≤ t - s → (V a).Cut w.2.1 i (σ₀ + s + x,c) → (V' b).Cut w'.2.1 i' (γ₀ + x,c) →
      KidMatch .marks (points W) w.1.1 (kid a i) w'.1.1 (kid b i') := fun x c i i' h0 hx hi hi' =>
    kid_match h.births h'.births hR (hme x hx) (add_pos_of_nonneg_of_pos zero_le h0) (add_pos_of_nonneg_of_pos zero_le h0)
      (ha _ le_self_add (hH x hx)) (hst' x (hH x hx)) hi hi'
  refine ⟨b,γ₀ - (V' b).start,p₀,q,hp,hq,?_,hsz,fun e => ?_,?_,?_,fun x c h0 hx => ⟨fun i hi => ?_,fun i hi => ?_⟩,fun c x y hxy hy hc => ?_⟩
  · exact hs.sign.trans ((by rw [g2, g3] : ((V a).positive,(V a).up) = ((V' b).positive,(V' b).up)).trans hqs.sign.symm)
  · -- the source of the caller is seen in P: both routes begin there
    rw [h.births.source a p₀ hp, h'.births.source b q hq, ← hσ]
    subst e
    have e2 : (V' b).start = γ₀ := le_antisymm hb.2.1 (tsub_eq_zero_iff_le.1 (hsz.1 rfl))
    rw [e2]
    simp only [add_zero] at hγ0 hP' hsr hme0
    have hi := h.level.inj n hv j
    have hi' := h'.level.inj m hm k
    have hl0 : ((σ₀ : ℝ≥0) : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast hsr) hrl
    have hg0 : ((γ₀ : ℝ≥0) : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast hγ0.1) hρ
    have hxO : track w.2 n j σ₀ ∈ onSphere O := hPO (hP' _ ⟨le_rfl,hsr.le⟩)
    have hB1 : Before w.2 n j (track w.2 n j σ₀) (track w.2 n j r) := ⟨_,_,hsr.le,hrl,rfl,rfl⟩
    have hB2 : Before w'.2 m k (track w.2 n j σ₀) (track w.2 n j r) := ⟨_,_,hγ0.1.le,hρ,hγ0.2,hρz⟩
    -- if one route comes from somewhere, it shows a point of O just before
    have before : ∀ {f : ℝ≥0 → Sph} {L : ℝ≥0∞} {x : ℝ≥0}, ContinuousOn f {u | (u : ℝ≥0∞) < L} → (x : ℝ≥0∞) < L → f x ∈ onSphere O → x ≠ 0 →
        ∃ y < x, f y ∈ onSphere O := fun {f L x} hf hx hfx h0 => by
      have ho : IsOpen {u : ℝ≥0 | (u : ℝ≥0∞) < L} := isOpen_lt ENNReal.continuous_coe continuous_const
      have h1 : ∀ᶠ y in 𝓝[<] x, f y ∈ onSphere O := mem_nhdsWithin_of_mem_nhds
        ((hf.continuousAt (ho.mem_nhds hx)).preimage_mem_nhds ((P202.isOpen_onSphere O).mem_nhds hfx))
      have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,pos_iff_ne_zero.2 h0⟩
      obtain ⟨y,hy,hy'⟩ := (h1.and self_mem_nhdsWithin).exists
      exact ⟨y,hy',hy⟩
    refine not_congr ⟨fun e => ?_,fun e => ?_⟩
    · by_contra h0
      obtain ⟨y,hy,hyO⟩ := before (h'.level.cont m hm k) hg0 (by rw [hγ0.2]; exact hxO) h0
      have hyl : (y : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast hy) hg0
      have := ((hM.past _ hyO _ hxO).2 ⟨⟨y,γ₀,hy.le,hg0,rfl,hγ0.2⟩,hB2⟩).1
      obtain ⟨x1,x2,hx,hx2,e1,e2'⟩ := this
      obtain rfl := hi hx2 hl0 e2'
      rw [e] at hx
      obtain rfl := le_antisymm hx zero_le
      rw [← e, ← hγ0.2] at e1
      exact hy.ne (hi' hyl hg0 e1.symm)
    · by_contra h0
      obtain ⟨y,hy,hyO⟩ := before (h.level.cont n hv j) hl0 hxO h0
      have hyl : (y : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast hy) hl0
      have := ((hM.past _ hyO _ hxO).1 ⟨⟨y,σ₀,hy.le,hl0,rfl,rfl⟩,hB1⟩).1
      obtain ⟨x1,x2,hx,hx2,e1,e2'⟩ := this
      obtain rfl := hi' hx2 hg0 (e2'.trans hγ0.2.symm)
      rw [e] at hx
      obtain rfl := le_antisymm hx zero_le
      rw [← e, hγ0.2] at e1
      exact hy.ne (hi hyl hl0 e1.symm)
  · rw [shows_life hqs, hsum', b1]; exact hlb _ le_rfl
  · -- the trunk
    have hl2 := hlb _ le_rfl
    rw [← hsum', ← b1] at hl2
    rw [h.births.trunk a s t hst ht', h'.births.trunk b _ _ (lt_add_of_pos_right _ (tsub_pos_of_lt hst)) hl2, hsum', hs', b1]
    have e : σ₀ + t = σ₀ + s + (t - s) := by rw [add_assoc, add_tsub_cancel_of_le hst.le]
    rw [e]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,rfl⟩ := exists_add_of_le hx.1
      have hy : y ≤ t - s := (add_le_add_iff_left _).1 hx.2
      exact ⟨γ₀ + y,⟨le_self_add,by gcongr⟩,(b6 _ (hag y hy)).1.trans (hγ y (hH y hy)).2⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,rfl⟩ := exists_add_of_le hx.1
      have hy : y ≤ t - s := by simpa using hx.2
      exact ⟨σ₀ + s + y,⟨le_self_add,by gcongr⟩,((b6 _ (hag y hy)).1.trans (hγ y (hH y hy)).2).symm⟩
  · have hi1 := (h.births.born a i c _).1 hi
    rw [← hσ, hsum] at hi1
    have hj' := (hjump x _ h0 hx).1 hi1.1.1.2.2
    have hlx := hlb x hx
    rw [← b1] at hj' hlx
    obtain ⟨i',hi'⟩ := h'.births.all b (γ₀ + x) (sideIx c) ⟨⟨add_pos_of_nonneg_of_pos zero_le h0,hlx,hj'⟩,
      hb.2.1.trans_lt (lt_add_of_pos_right _ h0)⟩
    exact ⟨i',(h'.births.born b i' c _).2 (by rwa [hsum']),hkid x _ i i' h0 hx hi1 hi'⟩
  · have hi1 := (h'.births.born b i c _).1 hi
    rw [hsum'] at hi1
    have hj1 : jump w'.2 (V' b).caller (V' b).goal (sideIx c) (γ₀ + x) ≠ 0 := hi1.1.1.2.2
    rw [b1] at hj1
    obtain ⟨i',hi'⟩ := h.births.all a (σ₀ + s + x) (sideIx c) ⟨⟨add_pos_of_nonneg_of_pos zero_le h0,hla x hx,(hjump x _ h0 hx).2 hj1⟩,
      lt_of_le_of_lt le_self_add (lt_add_of_pos_right _ h0)⟩
    exact ⟨i',(h.births.born a i' c _).2 (by rwa [← hσ, hsum]),hkid x _ i' i h0 hx hi' hi1⟩
  · -- the side lengths
    rw [shows_sides hs, shows_sides hs, shows_sides hqs, shows_sides hqs, hsum', hsum', b1, ← hσ, hsum, hsum]
    have hx := hxy.trans hy
    have ex : σ₀ + s + x + (y - x) = σ₀ + s + y := by rw [add_assoc, add_tsub_cancel_of_le hxy]
    have ex' : γ₀ + x + (y - x) = γ₀ + y := by rw [add_assoc, add_tsub_cancel_of_le hxy]
    have := (hR.readouts n j r m k ρ' hM (σ₀ + s + x) (y - x) (γ₀ + x) (y - x) (by rw [ex]; exact hH y hy) (by rw [ex']; exact (hγ y (hH y hy)).1)
      (hγ x (hH x hx)).2.symm (by rw [ex, ex']; exact (hγ y (hH y hy)).2.symm)
      (fun z hz => hP' z ⟨le_self_add.trans hz.1,hz.2.trans (by rw [ex]; exact (hH y hy).le)⟩)).2 (sideIx c) ?_
    · rw [ex, ex'] at this
      rw [this]
      have e1 := ((b6 _ (hag y hy)).2 (sideIx c)).1
      have e2 := ((b6 _ (hag x hx)).2 (sideIx c)).1
      linarith
    · rintro z hz hzj
      rw [ex] at hz
      obtain ⟨y',rfl⟩ := exists_add_of_le (le_self_add.trans hz.1.le)
      have h1 : x < y' := by simpa using hz.1
      have h2 : y' ≤ y := by simpa using hz.2
      have h0 : 0 < y' := zero_le.trans_lt h1
      obtain ⟨i,hi⟩ := h.births.all a (σ₀ + s + y') (sideIx c) ⟨⟨add_pos_of_nonneg_of_pos zero_le h0,hla y' (h2.trans hy),hzj⟩,
        lt_of_le_of_lt le_self_add (lt_add_of_pos_right _ h0)⟩
      have := hc i y' h1 h2 ((h.births.born a i c _).2 (by rwa [← hσ, hsum]))
      rwa [h.births.core _ _ _ _ hi] at this

end Two

end CriticalFK.P1552
#print axioms CriticalFK.P1552.passage
