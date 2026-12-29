import CriticalFK.P1855Ends

/-! P1855: the product identity for four fixed grounds (`swap_ends`), by one coupling of all fresh ends (`couple`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open I01 K13 P1832

variable {S : Set Tour} {g : Sphered × Data → Input}

/-- Which draws are coupled: outside of Q with the ground of the same side, inside of Q with the other one. -/
def Pairs (y y' x x' : Ground) (Q : Set Sph) : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop
  | .inl n, .inl m => Lead (bare y) n ∧ Lead (bare x) m ∧ SameCaller (bare y) (bare x) n m ∧ ¬region (bare y) n ⊆ Q
  | .inl n, .inr m => Lead (bare y) n ∧ Lead (bare x') m ∧ SameCaller (bare y) (bare x') n m ∧ region (bare y) n ⊆ Q
  | .inr n, .inr m => Lead (bare y') n ∧ Lead (bare x') m ∧ SameCaller (bare y') (bare x') n m ∧ ¬region (bare y') n ⊆ Q
  | .inr n, .inl m => Lead (bare y') n ∧ Lead (bare x) m ∧ SameCaller (bare y') (bare x) n m ∧ region (bare y') n ⊆ Q

theorem pairs_left {y y' x x' : Ground} {Q : Set Sph} : ∀ i i' k, Pairs y y' x x' Q i k → Pairs y y' x x' Q i' k → i = i' := by
  rintro (n | n) (n' | n') (m | m) ⟨h1,h2,h3,h4⟩ ⟨g1,g2,g3,g4⟩
  · exact congrArg _ (lead_unique h1 g1 ((SameCaller.reg h3).trans (SameCaller.reg g3).symm) (h3.2.2.2.trans g3.2.2.2.symm))
  · exact congrArg _ (lead_unique h1 g1 ((SameCaller.reg h3).trans (SameCaller.reg g3).symm) (h3.2.2.2.trans g3.2.2.2.symm))
  · exact absurd (((SameCaller.reg h3).trans (SameCaller.reg g3).symm).subset.trans g4) h4
  · exact absurd (((SameCaller.reg g3).trans (SameCaller.reg h3).symm).subset.trans h4) g4
  · exact absurd (((SameCaller.reg g3).trans (SameCaller.reg h3).symm).subset.trans h4) g4
  · exact absurd (((SameCaller.reg h3).trans (SameCaller.reg g3).symm).subset.trans g4) h4
  · exact congrArg _ (lead_unique h1 g1 ((SameCaller.reg h3).trans (SameCaller.reg g3).symm) (h3.2.2.2.trans g3.2.2.2.symm))
  · exact congrArg _ (lead_unique h1 g1 ((SameCaller.reg h3).trans (SameCaller.reg g3).symm) (h3.2.2.2.trans g3.2.2.2.symm))

theorem pairs_right {y y' x x' : Ground} {Q : Set Sph} : ∀ i k k', Pairs y y' x x' Q i k → Pairs y y' x x' Q i k' → k = k' := by
  rintro (n | n) (m | m) (m' | m') ⟨h1,h2,h3,h4⟩ ⟨g1,g2,g3,g4⟩
  · exact congrArg _ (lead_unique h2 g2 ((SameCaller.reg h3).symm.trans (SameCaller.reg g3)) (h3.2.2.2.symm.trans g3.2.2.2))
  · exact absurd g4 h4
  · exact absurd h4 g4
  · exact congrArg _ (lead_unique h2 g2 ((SameCaller.reg h3).symm.trans (SameCaller.reg g3)) (h3.2.2.2.symm.trans g3.2.2.2))
  · exact congrArg _ (lead_unique h2 g2 ((SameCaller.reg h3).symm.trans (SameCaller.reg g3)) (h3.2.2.2.symm.trans g3.2.2.2))
  · exact absurd h4 g4
  · exact absurd g4 h4
  · exact congrArg _ (lead_unique h2 g2 ((SameCaller.reg h3).symm.trans (SameCaller.reg g3)) (h3.2.2.2.symm.trans g3.2.2.2))

/-- Exchange of the middle factors of a product of four laws. -/
theorem four {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (κ : Measure α) (κ' : Measure β)
    (ρ : Measure γ) (ρ' : Measure δ) [IsProbabilityMeasure κ] [IsProbabilityMeasure κ'] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] :
    ((κ.prod κ').prod (ρ.prod ρ')).map (fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))) = (κ.prod ρ).prod (κ'.prod ρ') := by
  have hm : Measurable fun p : (α × β) × (γ × δ) => ((p.1.1,p.2.1),(p.1.2,p.2.2)) := by fun_prop
  symm
  refine Measure.prod_eq_generateFrom (generateFrom_prod (α := α) (β := γ)) (generateFrom_prod (α := β) (β := δ)) isPiSystem_prod isPiSystem_prod
    ⟨fun _ => univ,fun _ => ⟨univ,.univ,univ,.univ,univ_prod_univ⟩,fun _ => measure_lt_top _ _,iUnion_const _⟩
    ⟨fun _ => univ,fun _ => ⟨univ,.univ,univ,.univ,univ_prod_univ⟩,fun _ => measure_lt_top _ _,iUnion_const _⟩ ?_
  rintro _ ⟨a,ha,c,hc,rfl⟩ _ ⟨b,hb,d,hd,rfl⟩
  rw [Measure.map_apply hm ((MeasurableSet.prod ha hc).prod (MeasurableSet.prod hb hd))]
  have : (fun p : (α × β) × (γ × δ) => ((p.1.1,p.2.1),(p.1.2,p.2.2))) ⁻¹' ((a ×ˢ c) ×ˢ (b ×ˢ d)) = (a ×ˢ b) ×ˢ (c ×ˢ d) := by
    ext p; simp only [mem_preimage, mem_prod]; tauto
  rw [this]
  simp only [Measure.prod_prod]
  ring

/-- Charts of the two sides. -/
def sideChart (x x' : Ground) : ℕ ⊕ ℕ → S11.QuantumChart := Sum.elim (chartOf x) (chartOf x')
def sideLaw (x x' : Ground) : ℕ ⊕ ℕ → Measure S11.CallerEndpoints := Sum.elim (endLaw x) (endLaw x')

instance (x x' : Ground) (k : ℕ ⊕ ℕ) : IsProbabilityMeasure (sideLaw x x' k) := by
  rcases k with k | k <;> (unfold sideLaw; dsimp only [Sum.elim_inl, Sum.elim_inr]; infer_instance)

theorem sized_ground (hS : GoodSet S) {y x : Ground} (hy : Full S g y) (hx : Full S g x) {n m : ℕ} (h : SameCaller (bare y) (bare x) n m)
    (hf : restrictField (onRegion (region (bare y) n)) (realField (bare y).1) = restrictField (onRegion (region (bare y) n)) (realField (bare x).1)) :
    Sized (bare y) (bare x) n m := by
  have := freshAt_prob (y.2,rootCaller (withBase y.2) true)
  have := freshAt_prob (x.2,rootCaller (withBase x.2) true)
  unfold Full at hy hx
  rw [fresh_eq] at hy hx
  obtain ⟨s,h1,h2⟩ := hy.exists
  obtain ⟨t,h3,h4⟩ := hx.exists
  have e1 := ground_at h2
  have e2 := ground_at h4
  have hc : SameCaller (tourAt g y s) (tourAt g x t) n m := by
    have := h
    rw [← e1, ← e2] at this
    exact this
  have hf' : restrictField (onRegion (region (tourAt g y s) n)) (realField (tourAt g y s).1) =
      restrictField (onRegion (region (tourAt g y s) n)) (realField (tourAt g x t).1) := by
    rw [← e1, ← e2] at hf
    exact hf
  have := sized_bare.1 (hS.sized _ h1 _ h3 n m hc hf')
  rwa [e1, e2] at this

section Swap
variable {x x' y y' : Ground} {Q : Set Sph}

/-- The event "the disk at a has the closed place Q, the outside is in A, the inside in C", for the ends s over x. -/
def Ev (g : Sphered × Data → Input) (z : ℂ) (U : Window) (a : S12.Address) (Q : Set Sph) (A : Set P1761.Outer) (C : Set P1586.Content)
    (w : S10.WallSample) (x : Ground) : Set Fresh :=
  {s | At z U a Q (tourAt g x s).1 ∧ P1761.outer z U a ((tourAt g x s).1,w) ∈ A ∧ P1761.inside a (tourAt g x s).1 ∈ C}

/-- Ends of the two explorations which are coupled are the same points. -/
theorem ends_link {r r' : Tour} {n m : ℕ} (h : Meet (quantum r.2.1 n) (quantum r'.2.1 m) (r.2.1.2 n) (r'.2.1.2 m)) : SameEnds r r' n m := h

/-- **Exchange of the insides**, for four fixed grounds. -/
theorem swap_ends (hS : GoodSet S) (hx : Full S g x) (hx' : Full S g x') (hy : Full S g y) (hy' : Full S g y')
    (e : x.1 = y.1) (e' : x'.1 = y'.1) (hQ : interior (closure Q) = Q) (o : OutLike y x Q) (o' : OutLike y' x' Q) (i : InLike y x' Q)
    (i' : InLike y' x Q) (z : ℂ) (U : Window) (a a' : S12.Address) (A : Set P1761.Outer) (C : Set P1586.Content) (w w' : S10.WallSample)
    (hmy : MeasurableSet (Ev g z U a Q A C w y)) (hmy' : MeasurableSet (Ev g z U a' Q univ univ w' y'))
    (hmx : MeasurableSet (Ev g z U a Q A univ w x)) (hmx' : MeasurableSet (Ev g z U a' Q univ C w' x')) :
    freshLaw y.2 (Ev g z U a Q A C w y) * freshLaw y'.2 (Ev g z U a' Q univ univ w' y') =
      freshLaw x.2 (Ev g z U a Q A univ w x) * freshLaw x'.2 (Ev g z U a' Q univ C w' x') := by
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
  have ev : ∀ᵐ q ∂Pr, (sy q ∈ Ev g z U a Q A C w y ∧ sy' q ∈ Ev g z U a' Q univ univ w' y') ↔
      (sx q ∈ Ev g z U a Q A univ w x ∧ sx' q ∈ Ev g z U a' Q univ C w' x') := by
    filter_upwards [gx, gx', gy, gy', gG] with q ⟨r1,u1⟩ ⟨r2,u2⟩ ⟨r3,u3⟩ ⟨r4,u4⟩ hq
    have b1 := ground_at u1
    have b2 := ground_at u2
    have b3 := ground_at u3
    have b4 := ground_at u4
    have out {p p' : Ground} {s s' : Fresh} (v1 : tourAt g p s ∈ S) (v2 : tourAt g p' s' ∈ S) (c1 : groundOf (tourAt g p s) = p)
        (c2 : groundOf (tourAt g p' s') = p') (ep : p'.1 = p.1) (hρ : s.2 = s'.2) (O : OutLike p p' Q)
        (hq : ∀ n m, Lead (bare p) n → Lead (bare p') m → SameCaller (bare p) (bare p') n m → ¬region (bare p) n ⊆ Q →
          Meet (chartOf p n) (chartOf p' m) (s.1 n) (s'.1 m)) (b : S12.Address) (v : S10.WallSample) :
        (At z U b Q (tourAt g p s).1 ↔ At z U b Q (tourAt g p' s').1) ∧
        (At z U b Q (tourAt g p s).1 → P1761.outer z U b ((tourAt g p s).1,v) = P1761.outer z U b ((tourAt g p' s').1,v)) := by
      have hu : (tourAt g p s).1.2.1 = (tourAt g p' s').1.2.1 := (congrArg Prod.fst c1).trans (ep.symm.trans (congrArg Prod.fst c2).symm)
      have like : ∀ n m, Like (bare p) (bare p') n m → Like (tourAt g p s) (tourAt g p' s') n m := fun n m h =>
        like_bare.2 (by rw [c1, c2]; exact h)
      have L : ∀ n m, Lead (tourAt g p s) n → Lead (tourAt g p' s') m → SameCaller (tourAt g p s) (tourAt g p' s') n m →
          ¬region (tourAt g p s) n ⊆ Q → Like (tourAt g p s) (tourAt g p' s') n m ∧ SameBit (tourAt g p s) (tourAt g p' s') n m ∧
            SameEnds (tourAt g p s) (tourAt g p' s') n m := fun n m a1 a2 a3 a4 =>
        ⟨like n m (O.like n m a1 a2 a3 a4).1,(O.like n m a1 a2 a3 a4).2,ends_link (hq n m a1 a2 a3 a4)⟩
      have R : SameRoots (tourAt g p s) (tourAt g p' s') := O.roots
      have B : ∀ n m, Lead (tourAt g p s) n → Lead (tourAt g p' s') m → region (tourAt g p s) n = Q →
          SameBit (tourAt g p s) (tourAt g p' s') n m := O.own
      refine ⟨⟨fun h => (out_same hS v1 v2 hQ hu hρ R L B v h).1,fun h => ?_⟩,fun h => (out_same hS v1 v2 hQ hu hρ R L B v h).2⟩
      refine (out_same hS v2 v1 hQ hu.symm hρ.symm (fun b => SameCaller.sym (R b)) (fun n m a1 a2 a3 a4 => ?_) (fun n m a1 a2 a3 hc => ?_) v h).1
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
    have q1 := out (p := y) (p' := x) (s := sy q) (s' := sx q) r3 r1 b3 b1 e rfl o (fun n m a1 a2 a3 a4 => hq (.inl n) (.inl m) ⟨a1,a2,a3,a4⟩) a w
    have q2 := out (p := y') (p' := x') (s := sy' q) (s' := sx' q) r4 r2 b4 b2 e' rfl o'
      (fun n m a1 a2 a3 a4 => hq (.inr n) (.inr m) ⟨a1,a2,a3,a4⟩) a' w'
    have q3 : At z U a Q (tourAt g y (sy q)).1 → At z U a' Q (tourAt g x' (sx' q)).1 →
        P1761.inside a (tourAt g y (sy q)).1 = P1761.inside a' (tourAt g x' (sx' q)).1 := fun h h' =>
      in_same hS r3 r2 hQ (fun n m a1 a2 a3 a4 => ⟨like_bare.2 (by rw [b3, b2]; exact (i n m a1 a2 a3 a4).1),(i n m a1 a2 a3 a4).2,
        ends_link (hq (.inl n) (.inr m) ⟨a1,a2,a3,a4⟩)⟩) h h'
    constructor
    · rintro ⟨⟨h1,h2,h3⟩,h4,-,-⟩
      have h5 := q1.1.1 h1
      have h6 := q2.1.1 h4
      exact ⟨⟨h5,q1.2 h1 ▸ h2,mem_univ _⟩,h6,mem_univ _,q3 h1 h6 ▸ h3⟩
    · rintro ⟨⟨h1,h2,-⟩,h4,-,h5⟩
      have h6 := q1.1.2 h1
      exact ⟨⟨h6,(q1.2 h6).symm ▸ h2,(q3 h6 h4).symm ▸ h5⟩,q2.1.2 h4,mem_univ _,mem_univ _⟩
  have := iF x; have := iF x'; have := iF y; have := iF y'
  rw [← Measure.prod_prod, ← Measure.prod_prod, ← kX, ← kY, Measure.map_apply (m3.prodMk m4) (hmy.prod hmy'),
    Measure.map_apply (m1.prodMk m2) (hmx.prod hmx')]
  exact measure_congr (eventuallyEqSet_iff.2 ev)

end Swap
end CriticalFK.P1855
#print axioms CriticalFK.P1855.swap_ends
