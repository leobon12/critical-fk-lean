import CriticalFK.P2058Defs
import CriticalFK.P1853Tour
import CriticalFK.P2006Lists

/-! P2058: **`Curves`, `Arrivals`, `Jumps`, `Breaks`** from `Once` and `Single` for w', `Held` for w, and `Partners`. Deterministic; no time is measured. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2058
open CriticalFK.I01
open K13 (Data)
open P1552 P1553 P1993
open P598 (Inside)

/-- Two routes which run together up to z have the same past at z. -/
theorem past_of {D E : Data} {n j m k : ℕ} (hi : InjOn (track D n j) {u | (u : ℝ≥0∞) < life D n j}) (hi' : InjOn (track E m k) {u | (u : ℝ≥0∞) < life E m k})
    (θ : ℝ≥0 ≃o ℝ≥0) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < life D n j) (hs' : ((θ s : ℝ≥0) : ℝ≥0∞) < life E m k) (h : ∀ v ≤ s, track D n j v = track E m k (θ v)) (O : Window) :
    SamePast O (track D n j s) (Before D n j) (Before E m k) := by
  have low : ∀ {v}, v ≤ s → (v : ℝ≥0∞) < life D n j := fun hv => lt_of_le_of_lt (by exact_mod_cast hv) hs
  have low' : ∀ {v}, v ≤ θ s → (v : ℝ≥0∞) < life E m k := fun hv => lt_of_le_of_lt (by exact_mod_cast hv) hs'
  intro x _ y _
  constructor
  · rintro ⟨⟨u,u',h1,h2,rfl,rfl⟩,v,v',h3,h4,e,e'⟩
    obtain rfl := hi h4 hs e'
    obtain rfl := hi (low h3) h2 e
    exact ⟨⟨θ u,θ v,θ.monotone h1,low' (θ.monotone h3),(h u (h1.trans h3)).symm,(h v h3).symm⟩,θ v,θ v',θ.monotone h3,hs',(h v h3).symm,(h v' le_rfl).symm⟩
  · rintro ⟨⟨u,u',h1,h2,rfl,rfl⟩,v,v',h3,h4,e,e'⟩
    rw [h s le_rfl] at e'
    obtain rfl := hi' h4 hs' e'
    obtain rfl := hi' (low' h3) h2 e
    have g : ∀ {y}, y ≤ θ s → θ.symm y ≤ s := fun hy => by rw [← θ.le_iff_le, θ.apply_symm_apply]; exact hy
    have g' : ∀ {y}, y ≤ θ s → track D n j (θ.symm y) = track E m k y := fun hy => by rw [h _ (g hy), θ.apply_symm_apply]
    exact ⟨⟨θ.symm u,θ.symm v,θ.symm.monotone h1,low (g h3),g' (h1.trans h3),g' h3⟩,θ.symm v,s,g h3,hs,g' h3,rfl⟩

theorem caller_eq {U V W : Window} {w w' : Full} {A : Visits} (AL : Alike U V W w A w') (n : ℕ) : K13.caller w'.2.1 n = K13.caller w.2.1 n :=
  P1853.caller_over (r := (w'.1.1,w'.2)) (r' := (w.1.1,w.2)) ⟨AL.signed,AL.root⟩ n

theorem look_self (O : Window) {D E : Data} {n : ℕ} (h : K13.caller E.1 n = K13.caller D.1 n) : Look O D n E n := by
  unfold Look; rw [h]; exact ⟨rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

section Main
variable {U V W P Q : Window} {w w' : Full} {A A' : Visits}

/-- Everything which is used. -/
structure Uses (U V W P Q : Window) (w : Full) (A : Visits) (w' : Full) (A' : Visits) : Prop where
  good : Good w A
  good' : Good w' A'
  finish : Finish w A
  alike : Alike U V W w A w'
  ways : Ways P w A w' A'
  held : Held w A
  once : Once w' A'
  single : Single w' A'
  partners : Partners P w A w' A'
  hWV : onSphere W ⊆ onSphere V
  hPW : onSphere P ⊆ onSphere W
  hPQ : onSphere P ⊆ onSphere Q

variable (H : Uses U V W P Q w A w' A')
include H

/-- An address which covers a route at a point of P has a partner, and its cell is there. -/
theorem Uses.corr {n j : ℕ} {u : ℝ≥0} {b : S12.Address} (hb : Covers w.2 A n j u b) (hP : track w.2 n j u ∈ onSphere P) :
    (∃ b', Corr w A b w' A' b') ∧ (region w.2 n ∩ onSphere P).Nonempty := by
  obtain ⟨rfl,h1,r,h2,h3,-,h5⟩ := hb
  have hl : (u : ℝ≥0∞) < life w.2 (A b).caller (A b).goal := lt_trans (by exact_mod_cast h2) h3
  have hm := H.held.near b u h1 hl
  rw [(h5 u h2.le).1] at hm
  exact ⟨H.partners b ⟨_,hm,hP⟩,_,H.held.inside b hm,hP⟩

theorem Uses.curves : Curves P Q w A w' A' := by
  intro n hn j z hz hzz
  obtain ⟨s,s',-,hs,-,rfl⟩ := (H.good.level.line n hn j _ _).2 hzz
  obtain ⟨b,hb⟩ := H.good.coverings.covered n hn j s' hs
  obtain ⟨⟨b',C⟩,-⟩ := H.corr hb hz
  obtain ⟨rfl,-,r,h2,h3,-,h5⟩ := hb
  obtain ⟨θ,hθ,-⟩ := C.route
  have hl : (s' : ℝ≥0∞) < life w.2 (A b).caller (A b).goal := lt_trans (by exact_mod_cast h2) h3
  have hv : Visited A' (A b).caller := ⟨b',C.caller⟩
  have ht : ∀ v ≤ s', track w.2 (A b).caller j v = track w'.2 (A b).caller (A' b').goal (θ v) := fun v hv => by
    rw [← (h5 v (hv.trans h2.le)).1]
    exact ((hθ v).2 (lt_of_le_of_lt (by exact_mod_cast hv) hl)).1
  have hl' := (hθ s').1.1 hl
  refine ⟨_,(A' b').goal,hv,look_self Q (caller_eq H.alike _),(H.good'.level.line _ hv _ _ _).1 ⟨_,_,le_rfl,hl',(ht s' le_rfl).symm,(ht s' le_rfl).symm⟩,?_⟩
  have hp := past_of (H.good.level.inj _ hn j) (H.good'.level.inj _ hv _) θ hs hl' ht Q
  intro x hx y hy
  simpa only [H.good.level.line _ hn j, H.good'.level.line _ hv _] using hp x hx y hy

theorem Uses.arrivals : Arrivals P Q w A w' A' := by
  intro n hn j u hu hrem
  have hin : ∀ x, u ≤ x → (x : ℝ≥0∞) < life w.2 n j → track w.2 n j x ∈ onSphere P := fun x hx hxl => hrem (H.finish.around n hn j u x hx hxl)
  obtain ⟨b,hb⟩ := H.good.coverings.covered n hn j u hu
  obtain ⟨⟨b',C⟩,p,hp,hpP⟩ := H.corr hb (hin u le_rfl hu)
  have hbn : (A b).caller = n := hb.1
  have hv : Visited A' n := ⟨b',C.caller.trans hbn⟩
  have hR : (region w.2 n ∩ onSphere W).Nonempty := ⟨p,hp,H.hPW hpP⟩
  -- the goal is a target in P
  have hfin := H.finish.finite n hn j
  have hu' : u < (life w.2 n j).toNNReal := by rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hfin.ne]; exact hu
  have : (𝓝[<] (life w.2 n j).toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨u,hu'⟩
  have haim : aim w.2 n j ∈ onSphere P := by
    refine hrem ((isClosed_closure (s := ⋃ i ∈ {i : ℝ≥0 × S07.Side | u < i.1 ∧ (i.1 : ℝ≥0∞) < life w.2 n j ∧ jump w.2 n j i.2 i.1 ≠ 0}, piece w.2 n j i.2 i.1)).mem_of_tendsto
      (H.finish.arrives n hn j) ?_)
    filter_upwards [Ioo_mem_nhdsLT hu'] with x hx
    refine H.finish.around n hn j u x hx.1.le ?_
    rw [← ENNReal.coe_toNNReal hfin.ne]; exact_mod_cast hx.2
  have hlist := H.alike.list n hn hR
  obtain ⟨k,-,-,hk⟩ := (P2006.localTarget_iff w'.2 n V _ (aim w.2 n j)).1
    ((hlist _).trans ((P2006.localTarget_iff w.2 n V _ (aim w.2 n j)).2 ⟨j,H.hWV (H.hPW haim),rfl,rfl⟩))
  have hk' : aim w.2 n j = aim w'.2 n k := hk.symm
  obtain ⟨θ,hθ⟩ := H.ways n hn hv ⟨p,hp,hpP⟩ j k hk'
  have hsub : points P ⊆ points V := fun v hv => by
    obtain ⟨v',h1,h2⟩ := H.hWV (H.hPW (mem_image_of_mem _ hv))
    exact P202.pt_inj h2 ▸ h1
  refine ⟨n,k,hk',P2006.lists_smaller hsub fun i => (hlist i).symm,fun r hr hrl => ⟨θ r,?_⟩⟩
  have hl' := (hθ r).1.1 hrl
  have ht : ∀ v ≤ r, track w.2 n j v = track w'.2 n k (θ v) := fun v hv => ((hθ v).2 (lt_of_le_of_lt (by exact_mod_cast hv) hrl)).1
  exact ⟨hn,hv,look_self Q (caller_eq H.alike _),hrl,hl',ht r le_rfl,H.hPQ (hin r hr hrl),
    past_of (H.good.level.inj _ hn j) (H.good'.level.inj _ hv _) θ hrl hl' ht Q⟩

/-- **Where two mates meet**, they are routes of one caller, and the partner of the address which follows the first follows the second. -/
theorem Uses.core {n j m k : ℕ} {u r γ ρ : ℝ≥0} (hM : Meet P Q w.2 A n j u r w'.2 A' m k γ ρ) {b : S12.Address} (hb : Covers w.2 A n j u b) :
    m = n ∧ ∃ b' θ, Corr w A b w' A' b' ∧ Route w.2 (A b).caller (A b).goal w'.2 (A' b').goal θ ∧ (A' b').start = θ (A b).start ∧ θ u = γ ∧
      ∃ q : ℝ≥0, γ < q ∧ (q : ℝ≥0∞) < life w'.2 n (A' b').goal ∧ (q : ℝ≥0∞) < life w'.2 n k ∧ Agree w'.2 n (A' b').goal k q := by
  obtain ⟨M,hur,hγρ,hpt,hin⟩ := hM
  obtain ⟨⟨b',C⟩,-⟩ := H.corr hb hin
  obtain ⟨rfl,-,r₂,h2,h3,h4,h5⟩ := hb
  obtain ⟨θ,hθ,hst⟩ := C.route
  have hv : Visited A' (A b).caller := ⟨b',C.caller⟩
  have hi := H.good.level.inj _ M.left j
  have hul : (u : ℝ≥0∞) < life w.2 (A b).caller j := lt_trans (by exact_mod_cast h2) h4
  obtain ⟨r₃,h6,h7,h8⟩ := goes_on (H.good.level.cont _ M.left j) hul (H.hPQ hin)
  set r₁ := min (min r₂ r₃) r with hr₁
  have g0 : u < r₁ := lt_min (lt_min h2 h6) hur
  have g2 : r₁ ≤ r₂ := (min_le_left _ _).trans (min_le_left _ _)
  have g3 : r₁ ≤ r₃ := (min_le_left _ _).trans (min_le_right _ _)
  have g4 : r₁ ≤ r := min_le_right _ _
  have lb : ∀ x ≤ r₁, (x : ℝ≥0∞) < life w.2 (A b).caller (A b).goal := fun x hx => lt_of_le_of_lt (by exact_mod_cast hx.trans g2) h3
  have lj : ∀ x ≤ r₁, (x : ℝ≥0∞) < life w.2 (A b).caller j := fun x hx => lt_of_le_of_lt (by exact_mod_cast hx.trans g2) h4
  -- the arc after u, on both routes of w'
  have t1 : ∀ x ≤ r₁, track w'.2 (A b).caller (A' b').goal (θ x) = track w.2 (A b).caller j x := fun x hx => by
    rw [← ((hθ x).2 (lb x hx)).1]; exact (h5 x (hx.trans g2)).1
  have t2 : ∀ x ∈ Icc u r₁, ∃ γ : ℝ≥0, (γ : ℝ≥0∞) < life w'.2 m k ∧ track w'.2 m k γ = track w.2 (A b).caller j x := fun x hx => by
    have a1 : Before w.2 (A b).caller j (track w.2 (A b).caller j x) (track w.2 (A b).caller j x) := ⟨x,x,le_rfl,lj x hx.2,rfl,rfl⟩
    have a2 : Before w.2 (A b).caller j (track w.2 (A b).caller j x) (track w.2 (A b).caller j r) := ⟨x,r,hx.2.trans g4,M.alive,rfl,rfl⟩
    have hQ := h8 x ⟨hx.1,hx.2.trans g3⟩
    obtain ⟨_,γ',-,g,-,e⟩ := ((M.past _ hQ _ hQ).1 ⟨a1,a2⟩).1
    exact ⟨γ',g,e⟩
  have hL : Look Q w'.2 (A b).caller w'.2 m := by
    have := M.look
    unfold Look at this ⊢
    rwa [caller_eq H.alike]
  have hnm : (A b).caller = m := by
    refine H.single Q _ m hv M.right hL (A' b').goal k (θ u) (θ r₁) (θ.strictMono g0) ((hθ r₁).1.1 (lb _ le_rfl)) fun y hy => ?_
    have hx : θ.symm y ∈ Icc u r₁ := ⟨by rw [← θ.le_iff_le, θ.apply_symm_apply]; exact hy.1,by rw [← θ.le_iff_le, θ.apply_symm_apply]; exact hy.2⟩
    have e := t1 _ hx.2
    rw [θ.apply_symm_apply] at e
    rw [e]
    exact ⟨h8 _ ⟨hx.1,hx.2.trans g3⟩,t2 _ hx⟩
  subst hnm
  have hγl : (γ : ℝ≥0∞) < life w'.2 (A b).caller k := lt_trans (by exact_mod_cast hγρ) M.alive'
  have e1 : θ u = γ := (H.once _ hv _ _ _ _ ((hθ u).1.1 (lb u g0.le)) hγl ((t1 u g0.le).trans hpt)).1
  obtain ⟨γ₁,g5,g6⟩ := t2 r₁ ⟨g0.le,le_rfl⟩
  have l1 := (hθ r₁).1.1 (lb _ le_rfl)
  obtain ⟨e2,e3⟩ := H.once _ hv _ _ _ _ l1 g5 ((t1 r₁ le_rfl).trans g6.symm)
  obtain ⟨q,q1,q2⟩ := exists_between (θ.strictMono g0)
  refine ⟨rfl,b',θ,C,hθ,hst,e1,q,e1 ▸ q1,lt_trans (by exact_mod_cast q2) l1,lt_trans (by exact_mod_cast q2) (e2 ▸ g5),e3 q q2⟩

theorem Uses.jumps : Jumps W P Q w A w' A' := by
  intro n j u r m k γ ρ hM hu hγ σ
  have hul : (u : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast hM.lt) hM.mates.alive
  obtain ⟨b,hb⟩ := H.good.coverings.covered n hM.mates.left j u hul
  obtain ⟨rfl,b',θ,-,hθ,-,e,q,q1,-,-,q4⟩ := H.core hM hb
  obtain ⟨rfl,-,r₂,h2,h3,-,h5⟩ := hb
  obtain ⟨-,a⟩ := (hθ u).2 (lt_trans (by exact_mod_cast h2) h3)
  obtain ⟨a1,a2,a3⟩ := a σ
  obtain ⟨b1,b2⟩ := ((h5 u h2.le).2 σ).2 hu
  obtain ⟨c1,c2⟩ := ((q4 γ q1.le).2 σ).2 hγ
  rw [e] at a1 a2 a3
  rw [b1, c1] at a1; rw [b1, c1] at a2; rw [b2, c2] at a3
  exact ⟨a1,a2,by rw [a3],by rw [a3]⟩

theorem Uses.breaks : Breaks P Q w A w' A' := by
  intro n j u r m k γ ρ hM b b'' hb hb''
  obtain ⟨rfl,b',θ,C,hθ,hst,e,q,q1,q2,q3,q4⟩ := H.core hM hb
  have hc : Covers w'.2 A' m k γ b' := by
    refine ⟨C.caller.trans hb.1,?_,q,q1,q2,q3,q4⟩
    rw [hst, ← e]; exact θ.monotone hb.2.1
  obtain rfl := H.good'.coverings.unique _ _ _ _ _ hc hb''
  refine ⟨?_,C.positive.symm,C.up.symm⟩
  rw [hst, ← e]; exact θ.injective.eq_iff.symm

end Main
end CriticalFK.P2058
#print axioms CriticalFK.P2058.Uses.breaks
