import CriticalFK.P1767Turn
import CriticalFK.P1855Coin

/-! P1767: **the turned contents of one disk are exchanged between two explorations** (`swap_turned`). This is `P1855.swap_ends` with other readings:
outside one reads that the disk Q is the caller a, lies around K in U, and has the direction b; inside one reads the turned content. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1767
open I01 K13 P1832 P1855 P1586

variable {S : Set Tour} {g : Sphered × Data → Input} {r r' : Tour} {K : Set ℂ} {U : Window}

/-- The disk at the address a lies around K in U, has the closed place Q and the direction b. -/
def AtK (K : Set ℂ) (U : Window) (a : S12.Address) (Q : Set Sph) (b : Bool) (v : Input) : Prop :=
  P1432.DiskAround K U v a ∧ coreCode v a = P1761.codeOf (closure Q) ∧ upAt a v = b

/-- `P1855.disk_iff` for a set K. -/
theorem diskK_iff (hT : Typical r) {V : S12.Address → Visit} {b : S12.Address} (hV : Told r V b) (K : Set ℂ) (U : Window) : P1432.DiskAround K U r.1 b ↔
    b ≠ [] ∧ b ≠ [0] ∧ (V b).positive = true ∧ closure (cell r (V b)) ⊆ pt '' (U : Set ℂ) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, pt '' Metric.closedBall y δ ⊆ closure (cell r (V b)) := by
  obtain ⟨⟨p,hp,sp⟩,hc,-⟩ := hV
  have hc' : P598.core .marks r.1 b = closure (cell r (V b)) := hc
  have hs : p.2.1 = (V b).positive := congrArg Prod.fst sp.sign
  unfold P1432.DiskAround
  rw [hc']
  constructor
  · rintro ⟨h1,h2,q,hq,h3,-,-,h4,h5⟩
    obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
    exact ⟨h1,h2,hs ▸ h3,h4,h5⟩
  · rintro ⟨h1,h2,h3,h4,h5⟩
    have h6 := hT.pos b p h1 h2 hp (hs.trans h3)
    exact ⟨h1,h2,p,hp,hs.trans h3,h6.1,h6.2,h4,h5⟩

theorem cell_of_code (hS : GoodSet S) (hr : r ∈ S) {V : S12.Address → Visit} (hV : IsTour r.2 V) (ht : ∀ b, Told r V b) {a : S12.Address} {Q : Set Sph}
    (hQ : interior (closure Q) = Q) (h0 : a ≠ []) (h1 : a ≠ [0]) (hp : (V a).positive = true) (h : coreCode r.1 a = P1761.codeOf (closure Q)) :
    cell r (V a) = Q := by
  have hf := positive_fresh hV h0 h1 hp
  have h3 : closure (cell r (V a)) = closure Q := by
    refine code_inj isClosed_closure isClosed_closure ?_
    rw [← h]
    funext i
    change _ = decide (K13.core r.1 a ∩ _).Nonempty
    rw [(ht a).2.1]; rfl
  have h4 := hS.regular r hr _ hf.2.2.2.1.1.1 hf.2.2.2.2.1
  rw [← hf.2.2.2.2.2, h3, hQ] at h4
  exact h4.symm

theorem up_told {V : S12.Address → Visit} {a : S12.Address} (h : Told r V a) : upAt a r.1 = (V a).up := by
  obtain ⟨⟨p,hp,sp⟩,-⟩ := h
  unfold upAt
  rw [node_inr hp]
  exact congrArg Prod.snd sp.sign

/-- **Outside of Q**: like outside, and the same ends there, give the same address, direction and place of the disk Q. -/
theorem out_turned (hS : GoodSet S) (hr : r ∈ S) (hr' : r' ∈ S) {Q : Set Sph} (hQ : interior (closure Q) = Q)
    (hρ : r.2.2 = r'.2.2) (hroot : SameRoots r r')
    (hL : ∀ n m, Lead r n → Lead r' m → SameCaller r r' n m → ¬region r n ⊆ Q → Like r r' n m ∧ SameBit r r' n m ∧ SameEnds r r' n m)
    (hB : ∀ n m, Lead r n → Lead r' m → region r n = Q → SameBit r r' n m) {a : S12.Address} {b : Bool}
    (h : AtK K U a Q b r.1) : AtK K U a Q b r'.1 := by
  obtain ⟨V,hV,nV,tV⟩ := told (hS.typical r hr)
  obtain ⟨W,hW,nW,tW⟩ := told (hS.typical r' hr')
  obtain ⟨d1,d2,d3⟩ := h
  have hd := (diskK_iff (hS.typical r hr) (tV a) K U).1 d1
  have h1 := cell_of_code hS hr hV tV hQ hd.1 hd.2.1 hd.2.2.1 d2
  have key := outside_same hV hW nV nW hd.1 hd.2.1 hroot hρ
    (fun n m a1 a2 a3 a4 => by
      obtain ⟨b1,b2,b3⟩ := hL n m a1 a2 a3 (h1 ▸ a4)
      exact ⟨linked_of hS hr hr' b1 b3,b2⟩)
    fun n m a1 a2 a3 => hB n m a1 a2 (a3.trans h1)
  obtain ⟨ha,-⟩ := (key a).resolve_left fun h => h.2 rfl
  refine ⟨(diskK_iff (hS.typical r' hr') (tW a) K U).2 ?_,(code_same (tV a) (tW a) (same_cell ha)).symm.trans d2,?_⟩
  · rw [← same_cell ha, ← ha.positive]; exact hd
  · rw [up_told (tW a), ← ha.up, ← up_told (tV a)]; exact d3

/-- **Inside of Q**: like inside, and the same ends there, give the same turned content of the disk Q, whatever its address is. -/
theorem in_turned (hS : GoodSet S) (hr : r ∈ S) (hr' : r' ∈ S) {Q : Set Sph} (hQ : interior (closure Q) = Q)
    (hL : ∀ n m, Lead r n → Lead r' m → SameCaller r r' n m → region r n ⊆ Q →
      Like r r' n m ∧ (region r n ≠ Q → SameBit r r' n m) ∧ SameEnds r r' n m) {a a' : S12.Address} {b b' : Bool}
    (h : AtK K U a Q b r.1) (h' : AtK K U a' Q b' r'.1) : coreT a r.1 = coreT a' r'.1 := by
  obtain ⟨V,hV,nV,tV⟩ := told (hS.typical r hr)
  obtain ⟨W,hW,nW,tW⟩ := told (hS.typical r' hr')
  have hd := (diskK_iff (hS.typical r hr) (tV a) K U).1 h.1
  have hd' := (diskK_iff (hS.typical r' hr') (tW a') K U).1 h'.1
  have p1 := hd.2.2.1
  have p2 := hd'.2.2.1
  have h1 := cell_of_code hS hr hV tV hQ hd.1 hd.2.1 p1 h.2.1
  have h2 := cell_of_code hS hr' hW tW hQ hd'.1 hd'.2.1 p2 h'.2.1
  obtain ⟨g1,s1,q1,l1,k1,c1⟩ := positive_fresh hV hd.1 hd.2.1 p1
  obtain ⟨g2,s2,q2,l2,k2,c2⟩ := positive_fresh hW hd'.1 hd'.2.1 p2
  have hs : SameCaller r r' (V a).caller (W a').caller :=
    ⟨l1.1.1,l2.1.1,c1.symm.trans (h1.trans (h2.symm.trans c2)),⟨fun _ => k2,fun _ => k1⟩⟩
  have hT : Twin r r' (V a) (W a') := ⟨hs,g1.trans g2.symm,s1.trans s2.symm,q1.subset,q2.subset,h1.trans h2.symm⟩
  have rV : interior (closure (cell r (V a))) = cell r (V a) := by rw [c1]; exact hS.regular r hr _ l1.1.1 k1
  refine turned_same hd.1 hd'.1 tV tW (p1.trans p2.symm) (inside_same hV hW nV nW hd.1 hd'.1 c1 rV hT fun n m a1 a2 a3 a4 => ?_)
  obtain ⟨b1,b2,b3⟩ := hL n m a1 a2 a3 (a4.trans (c1.symm.trans h1).subset)
  exact ⟨linked_of hS hr hr' b1 b3,fun h => b2 fun h' => h (h'.trans (c1.symm.trans h1).symm)⟩

/-- The disk Q is at a with the direction b, and its turned content is in C. -/
def EvT (g : Sphered × Data → Input) (K : Set ℂ) (U : Window) (a : S12.Address) (Q : Set Sph) (b : Bool) (C : Set Content) (x : Ground) : Set Fresh :=
  {s | AtK K U a Q b (tourAt g x s).1 ∧ coreT a (tourAt g x s).1 ∈ C}

variable {x x' y y' : Ground} {Q : Set Sph}

/-- **Exchange of the turned contents**, for four fixed grounds. -/
theorem swap_turned (hS : GoodSet S) (hx : Full S g x) (hx' : Full S g x') (hy : Full S g y) (hy' : Full S g y')
    (hQ : interior (closure Q) = Q) (o : OutLike y x Q) (o' : OutLike y' x' Q) (i : InLike y x' Q)
    (i' : InLike y' x Q) (K : Set ℂ) (U : Window) (a a' : S12.Address) (b b' : Bool) (C : Set P1586.Content)
    (hmy : MeasurableSet (EvT g K U a Q b C y)) (hmy' : MeasurableSet (EvT g K U a' Q b' univ y'))
    (hmx : MeasurableSet (EvT g K U a Q b univ x)) (hmx' : MeasurableSet (EvT g K U a' Q b' C x')) :
    freshLaw y.2 (EvT g K U a Q b C y) * freshLaw y'.2 (EvT g K U a' Q b' univ y') =
      freshLaw x.2 (EvT g K U a Q b univ x) * freshLaw x'.2 (EvT g K U a' Q b' C x') := by
  obtain ⟨Ω,_,μ,X,Y,hμ,hX,hY,lX,lY,hG⟩ := couple (sideLaw x x') (sideLaw y y') (Pairs y y' x x' Q)
    (fun i k => Meet (sideChart y y' i) (sideChart x x' k)) pairs_left pairs_right (by
      rintro (n | n) (m | m) ⟨h1,h2,h3,h4⟩
      · exact ends_move (sized_ground hS hy hx h3 (o.like n m h1 h2 h3 h4).1.field)
      · exact ends_move (sized_ground hS hy hx' h3 (i n m h1 h2 h3 h4).1.field)
      · exact ends_move (sized_ground hS hy' hx h3 (i' n m h1 h2 h3 h4).1.field)
      · exact ends_move (sized_ground hS hy' hx' h3 (o'.like n m h1 h2 h3 h4).1.field))
  -- the root points
  let ρ : Measure Sph := pointLaw x.2 (rootCaller (withBase x.2) true)
  let ρ' : Measure Sph := pointLaw x'.2 (rootCaller (withBase x'.2) true)
  have i1 : IsProbabilityMeasure ρ := point_prob _ _
  have i2 : IsProbabilityMeasure ρ' := point_prob _ _
  have eρ : pointLaw y.2 (rootCaller (withBase y.2) true) = ρ :=
    point_move (sized_ground hS hy hx (o.roots true) (o.like _ _ o.lead.1 o.lead.2.1 (o.roots true) o.lead.2.2).1.field)
  have eρ' : pointLaw y'.2 (rootCaller (withBase y'.2) true) = ρ' :=
    point_move (sized_ground hS hy' hx' (o'.roots true) (o'.like _ _ o'.lead.1 o'.lead.2.1 (o'.roots true) o'.lead.2.2).1.field)
  have := ends_prob x.2
  have := ends_prob x'.2
  have := ends_prob y.2
  have := ends_prob y'.2
  let Pr : Measure (Ω × (Sph × Sph)) := μ.prod (ρ.prod ρ')
  -- the four draws
  have key {T : Ω → ℕ ⊕ ℕ → S11.CallerEndpoints} (hT : Measurable T) {κ κ' : Measure (ℕ → S11.CallerEndpoints)} [IsProbabilityMeasure κ]
      [IsProbabilityMeasure κ'] (h : μ.map (fun ω => ((fun a => T ω (.inl a)),(fun b => T ω (.inr b)))) = κ.prod κ') :
      Pr.map (fun q => (((fun n => T q.1 (.inl n)),q.2.1),((fun n => T q.1 (.inr n)),q.2.2))) = (κ.prod ρ).prod (κ'.prod ρ') := by
    have hm : Measurable fun ω => ((fun a => T ω (.inl a)),(fun b => T ω (.inr b))) :=
      (measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp hT).prodMk (measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp hT)
    have h1 : Pr.map (Prod.map (fun ω => ((fun a => T ω (.inl a)),(fun b => T ω (.inr b)))) id) = (κ.prod κ').prod (ρ.prod ρ') := by
      rw [← Measure.map_prod_map _ _ hm measurable_id, h, Measure.map_id]
    have hc : Measurable fun p : ((ℕ → S11.CallerEndpoints) × (ℕ → S11.CallerEndpoints)) × (Sph × Sph) => ((p.1.1,p.2.1),(p.1.2,p.2.2)) := by fun_prop
    have h2 : ((κ.prod κ').prod (ρ.prod ρ')).map (fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))) = (κ.prod ρ).prod (κ'.prod ρ') :=
      four κ κ' ρ ρ'
    rw [← h2, ← h1, Measure.map_map hc (hm.prodMap measurable_id)]
    rfl
  let sx : Ω × (Sph × Sph) → Fresh := fun q => ((fun n => X q.1 (.inl n)),q.2.1)
  let sx' : Ω × (Sph × Sph) → Fresh := fun q => ((fun n => X q.1 (.inr n)),q.2.2)
  let sy : Ω × (Sph × Sph) → Fresh := fun q => ((fun n => Y q.1 (.inl n)),q.2.1)
  let sy' : Ω × (Sph × Sph) → Fresh := fun q => ((fun n => Y q.1 (.inr n)),q.2.2)
  have mX (k) : Measurable fun q : Ω × (Sph × Sph) => X q.1 k := (measurable_pi_apply k).comp (hX.comp measurable_fst)
  have mY (k) : Measurable fun q : Ω × (Sph × Sph) => Y q.1 k := (measurable_pi_apply k).comp (hY.comp measurable_fst)
  have m1 : Measurable sx := (measurable_pi_iff.2 fun n => mX _).prodMk measurable_snd.fst
  have m2 : Measurable sx' := (measurable_pi_iff.2 fun n => mX _).prodMk measurable_snd.snd
  have m3 : Measurable sy := (measurable_pi_iff.2 fun n => mY _).prodMk measurable_snd.fst
  have m4 : Measurable sy' := (measurable_pi_iff.2 fun n => mY _).prodMk measurable_snd.snd
  have kX : Pr.map (fun q => (sx q,sx' q)) = (freshLaw x.2).prod (freshLaw x'.2) := key hX (κ := endsLaw x.2) (κ' := endsLaw x'.2) lX
  have kY : Pr.map (fun q => (sy q,sy' q)) = (freshLaw y.2).prod (freshLaw y'.2) := by
    have := key hY (κ := endsLaw y.2) (κ' := endsLaw y'.2) lY
    rw [fresh_eq, fresh_eq]
    unfold K13.freshAt
    rw [eρ, eρ']
    exact this
  have iF (u : Ground) : IsProbabilityMeasure (freshLaw u.2) := by rw [fresh_eq]; exact freshAt_prob _
  have fst {f f' : Ω × (Sph × Sph) → Fresh} (hf : Measurable f) (hf' : Measurable f') {u u' : Ground}
      (h : Pr.map (fun q => (f q,f' q)) = (freshLaw u.2).prod (freshLaw u'.2)) : Pr.map f = freshLaw u.2 ∧ Pr.map f' = freshLaw u'.2 := by
    have := iF u; have := iF u'
    constructor
    · have := congrArg (Measure.map Prod.fst) h
      rw [Measure.map_map measurable_fst (hf.prodMk hf'), ← Measure.fst, Measure.fst_prod] at this
      exact this
    · have := congrArg (Measure.map Prod.snd) h
      rw [Measure.map_map measurable_snd (hf.prodMk hf'), ← Measure.snd, Measure.snd_prod] at this
      exact this
  have gx := ae_of_ae_map m1.aemeasurable (by rw [(fst m1 m2 kX).1]; exact hx)
  have gx' := ae_of_ae_map m2.aemeasurable (by rw [(fst m1 m2 kX).2]; exact hx')
  have gy := ae_of_ae_map m3.aemeasurable (by rw [(fst m3 m4 kY).1]; exact hy)
  have gy' := ae_of_ae_map m4.aemeasurable (by rw [(fst m3 m4 kY).2]; exact hy')
  have gG : ∀ᵐ q ∂Pr, ∀ i k, Pairs y y' x x' Q i k → Meet (sideChart y y' i) (sideChart x x' k) (Y q.1 i) (X q.1 k) :=
    Measure.quasiMeasurePreserving_fst.ae hG
  -- the events agree
  have ev : ∀ᵐ q ∂Pr, (sy q ∈ EvT g K U a Q b C y ∧ sy' q ∈ EvT g K U a' Q b' univ y') ↔
      (sx q ∈ EvT g K U a Q b univ x ∧ sx' q ∈ EvT g K U a' Q b' C x') := by
    filter_upwards [gx, gx', gy, gy', gG] with q ⟨r1,u1⟩ ⟨r2,u2⟩ ⟨r3,u3⟩ ⟨r4,u4⟩ hq
    have b1 := ground_at u1
    have b2 := ground_at u2
    have b3 := ground_at u3
    have b4 := ground_at u4
    have out {p p' : Ground} {s s' : Fresh} (v1 : tourAt g p s ∈ S) (v2 : tourAt g p' s' ∈ S) (c1 : groundOf (tourAt g p s) = p)
        (c2 : groundOf (tourAt g p' s') = p') (hρ : s.2 = s'.2) (O : OutLike p p' Q)
        (hq : ∀ n m, Lead (bare p) n → Lead (bare p') m → SameCaller (bare p) (bare p') n m → ¬region (bare p) n ⊆ Q →
          Meet (chartOf p n) (chartOf p' m) (s.1 n) (s'.1 m)) (c : S12.Address) (u : Bool) :
        AtK K U c Q u (tourAt g p s).1 ↔ AtK K U c Q u (tourAt g p' s').1 := by
      have like : ∀ n m, Like (bare p) (bare p') n m → Like (tourAt g p s) (tourAt g p' s') n m := fun n m h =>
        like_bare.2 (by rw [c1, c2]; exact h)
      have L : ∀ n m, Lead (tourAt g p s) n → Lead (tourAt g p' s') m → SameCaller (tourAt g p s) (tourAt g p' s') n m →
          ¬region (tourAt g p s) n ⊆ Q → Like (tourAt g p s) (tourAt g p' s') n m ∧ SameBit (tourAt g p s) (tourAt g p' s') n m ∧
            SameEnds (tourAt g p s) (tourAt g p' s') n m := fun n m a1 a2 a3 a4 =>
        ⟨like n m (O.like n m a1 a2 a3 a4).1,(O.like n m a1 a2 a3 a4).2,ends_link (hq n m a1 a2 a3 a4)⟩
      have R : SameRoots (tourAt g p s) (tourAt g p' s') := O.roots
      have B : ∀ n m, Lead (tourAt g p s) n → Lead (tourAt g p' s') m → region (tourAt g p s) n = Q →
          SameBit (tourAt g p s) (tourAt g p' s') n m := O.own
      refine ⟨fun h => out_turned hS v1 v2 hQ hρ R L B h,fun h => ?_⟩
      refine out_turned hS v2 v1 hQ hρ.symm (fun b => SameCaller.sym (R b)) (fun n m a1 a2 a3 a4 => ?_) (fun n m a1 a2 a3 hc => ?_) h
      · have a3' := SameCaller.sym a3
        obtain ⟨d1,d2,d3⟩ := L m n a2 a1 a3' fun h => a4 ((SameCaller.reg a3).subset.trans h)
        refine ⟨?_,SameBit.sym d2,⟨SamePoint.sym d3.1,fun i => SamePoint.sym (d3.2 i)⟩⟩
        have hr := (SameCaller.reg a3)
        refine ⟨a3,?_,?_,fun k k' f1 f2 f3 f4 => ?_⟩
        · rw [hr]; exact d1.field.symm
        · rw [hr]; exact d1.loops.symm
        · have f5 := SameCaller.sym f1
          refine (d1.bits k' k f5 (f1.2.2.2.1 f2) ?_ ?_).symm
          · rw [← hr, ← SameCaller.reg f1]; exact f3
          · intro T hT hk
            rw [d1.loops, ← hr] at hT
            exact f4 T hT (by rw [SameCaller.reg f1]; exact hk)
      · exact SameBit.sym (B m n a2 a1 ((SameCaller.reg hc).symm.trans a3)) hc
    have q1 := out (p := y) (p' := x) (s := sy q) (s' := sx q) r3 r1 b3 b1 rfl o (fun n m a1 a2 a3 a4 => hq (.inl n) (.inl m) ⟨a1,a2,a3,a4⟩) a b
    have q2 := out (p := y') (p' := x') (s := sy' q) (s' := sx' q) r4 r2 b4 b2 rfl o'
      (fun n m a1 a2 a3 a4 => hq (.inr n) (.inr m) ⟨a1,a2,a3,a4⟩) a' b'
    have q3 : AtK K U a Q b (tourAt g y (sy q)).1 → AtK K U a' Q b' (tourAt g x' (sx' q)).1 →
        coreT a (tourAt g y (sy q)).1 = coreT a' (tourAt g x' (sx' q)).1 := fun h h' =>
      in_turned hS r3 r2 hQ (fun n m a1 a2 a3 a4 => ⟨like_bare.2 (by rw [b3, b2]; exact (i n m a1 a2 a3 a4).1),(i n m a1 a2 a3 a4).2,
        ends_link (hq (.inl n) (.inr m) ⟨a1,a2,a3,a4⟩)⟩) h h'
    constructor
    · rintro ⟨⟨h1,h3⟩,h4,-⟩
      exact ⟨⟨q1.1 h1,mem_univ _⟩,q2.1 h4,q3 h1 (q2.1 h4) ▸ h3⟩
    · rintro ⟨⟨h1,-⟩,h4,h5⟩
      exact ⟨⟨q1.2 h1,(q3 (q1.2 h1) h4).symm ▸ h5⟩,q2.2 h4,mem_univ _⟩
  have := iF x; have := iF x'; have := iF y; have := iF y'
  rw [← Measure.prod_prod, ← Measure.prod_prod, ← kX, ← kY, Measure.map_apply (m3.prodMk m4) (hmy.prod hmy'),
    Measure.map_apply (m1.prodMk m2) (hmx.prod hmx')]
  exact measure_congr (eventuallyEqSet_iff.2 ev)

end CriticalFK.P1767
#print axioms CriticalFK.P1767.swap_turned
