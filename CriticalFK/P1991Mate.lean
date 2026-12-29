import CriticalFK.P1991Frame
import CriticalFK.P1991Order
import CriticalFK.P1998Special
import CriticalFK.P1853Pair
import CriticalFK.P1860Chain
import CriticalFK.P1552Core

/-! P1991: **a child of the first tree has a partner among the children of the second** (`kid_mate`): induction step over the addresses. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open CriticalFK.I01
open K13 (Data Visit)
open P1552 (Full Visits Tour Visited life track side jump piece Births sideIx)
open P1553 (aim height rimSpot)
open P1998 (Partner MovedEnds)
open P598 (BornAt)

/-- All that is used of one exploration. -/
structure Fine (w : Full) (V : Visits) : Prop where
  tour : Tour w V
  shown : K13.Realizes w.1.1 w.2
  births : Births w V
  finish : P1553.Finish w V
  contacts : Contacts w V
  nice : ∀ n, K13.Met w.2.1 n → P1860.NiceFan w.2.1 n

section One
variable {w : Full} {V : Visits}

theorem tour_met (h : K13.IsTour w.2 V) : ∀ a, K13.Met w.2.1 (V a).caller := by
  refine K13.address_cases _ ?_ ?_ fun a i ih => ?_
  · rw [h.blue.caller]; exact (h.roots true).1
  · rw [h.red.caller]; exact (h.roots false).1
  · obtain ⟨j,-,hj⟩ := h.children a i
    exact (P1860.child_met hj ih).1

theorem Fine.met (F : Fine w V) {n : ℕ} (hn : Visited V n) : K13.Met w.2.1 n := by
  obtain ⟨a,rfl⟩ := hn; exact tour_met F.tour.1 a

theorem passes_iff (U : Visit) (σ : S07.Side) (t : ℝ≥0) (i : ℕ) : U.Stays w.2.1 (t,σ) i ↔ Passes w.2 U.caller U.goal σ t i := by
  cases σ <;> exact Iff.rfl

theorem piece_eq {U : Visit} {t : ℝ≥0} {σ : S07.Side} {c : S05.PinchDisk S05.D} (h : S07.jumpComponent (U.branch w.2.1) t σ = some c) :
    piece w.2 U.caller U.goal σ t = (K13.quantum w.2.1 U.caller).embed '' (c.chart '' Metric.ball 0 1) := by
  have h' : S07.jumpComponent (K13.branchOf w.2.1 U.caller U.goal) t σ = some c := h
  unfold piece; rw [h']

theorem Fine.sign (F : Fine w V) {a : S12.Address} {i : ℕ} {t : ℝ≥0} {σ : S07.Side} (h : (V a).Cut w.2.1 i (t,σ)) :
    ((V (K13.kid a i)).positive,(V (K13.kid a i)).up) = if 0 < jump w.2 (V a).caller (V a).goal σ t then (true,S07.toBool σ) else (false,false) := by
  obtain ⟨p,hp,hs⟩ := (F.tour.2 (K13.kid a i)).1
  have := F.births.sign a i t σ h
  have hp' : P598.nodeAt w.1.1 (P598.kid a i) = some p := hp
  rw [hp'] at this
  exact hs.sign.symm.trans (Option.some.inj this)
end One

/-- The change of time of an address: the change of the clock of its branch, from its start on. -/
def shifted (Θ : ℝ≥0 ≃o ℝ≥0) (s₀ : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 where
  toFun s := Θ (s₀ + s) - Θ s₀
  invFun t := Θ.symm (Θ s₀ + t) - s₀
  left_inv s := by
    have : Θ s₀ ≤ Θ (s₀ + s) := Θ.monotone le_self_add
    simp only [add_tsub_cancel_of_le this, OrderIso.symm_apply_apply, add_tsub_cancel_left]
  right_inv t := by
    have : s₀ ≤ Θ.symm (Θ s₀ + t) := by rw [← Θ.le_iff_le, OrderIso.apply_symm_apply]; exact le_self_add
    simp only [add_tsub_cancel_of_le this, OrderIso.apply_symm_apply, add_tsub_cancel_left]
  map_rel_iff' {s t} := by
    have h : ∀ s, Θ s₀ ≤ Θ (s₀ + s) := fun s => Θ.monotone le_self_add
    show Θ (s₀ + s) - Θ s₀ ≤ Θ (s₀ + t) - Θ s₀ ↔ s ≤ t
    exact (tsub_le_tsub_iff_right (h t)).trans (Θ.le_iff_le.trans (add_le_add_iff_left _))

theorem shifted_add (Θ : ℝ≥0 ≃o ℝ≥0) (s₀ s : ℝ≥0) : Θ s₀ + shifted Θ s₀ s = Θ (s₀ + s) :=
  add_tsub_cancel_of_le (Θ.monotone le_self_add)

theorem iso_zero (Θ : ℝ≥0 ≃o ℝ≥0) : Θ 0 = 0 := by
  have := Θ.map_bot; rwa [bot_eq_zero] at this

structure Mate (z a : ℂ) (w : Full) (V : Visits) (w' : Full) (V' : Visits) (b b' : S12.Address) (Θ : ℝ≥0 ≃o ℝ≥0) : Prop where
  kind : (K13.caller w'.2.1 (V' b').caller).kind = 0 ↔ (K13.caller w.2.1 (V b).caller).kind = 0
  region : S11.callerRegion (K13.alone w'.2.1) 0 (V' b').caller = P701.affineSphere z a ⁻¹' S11.callerRegion (K13.alone w.2.1) 0 (V b).caller
  partner : Partner z a w.2 w'.2 (V b).caller (V' b').caller
  goal : (V' b').goal = (V b).goal
  start : (V' b').start = Θ (V b).start
  positive : (V' b').positive = (V b).positive
  up : (V' b').up = (V b).up
  fresh : (V' b').fresh = (V b).fresh
  begins : (V b).fresh = true → (V b).start = 0 ∧ (V b).touch ∈ S04.boundaryCircle ∧ (V' b').touch ∈ S04.boundaryCircle ∧
    P701.affineSphere z a ((K13.quantum w'.2.1 (V' b').caller).embed (V' b').touch) = (K13.quantum w.2.1 (V b).caller).embed (V b).touch
  cell : closure ((K13.quantum w'.2.1 (V' b').caller).embed '' (V' b').part) =
    P701.affineSphere z a ⁻¹' closure ((K13.quantum w.2.1 (V b).caller).embed '' (V b).part)
  route : Follows (P701.affineSphere z a) w.2 (V b).caller (V b).goal w'.2 (V' b').caller (V' b').goal Θ

section Two
variable {z a : ℂ} {VV O : Window} {n : ℕ} {w w' : Full} {V V' : Visits}

/-- Partners by region are partners by number. -/
theorem partner_of (F : Fine w V) (F' : Fine w' V') (E : MovedEnds z a VV O n w.2 w'.2) {R : Set Sph} {p : Bool} {m m' : ℕ} (h : K13.Names w.2.1 R p m)
    (h' : K13.Names w'.2.1 (P701.affineSphere z a ⁻¹' R) p m') : Partner z a w.2 w'.2 m m' := by
  unfold P1998.Partner
  by_cases hi : z = 0 ∧ a = 1
  · rw [ite_eq_left hi]
    obtain ⟨rfl,rfl⟩ := hi
    have E' := P1998.ends_one.1 E
    rw [P701.affine_id, preimage_id] at h'
    have o : P1853.Over (w.1.1,w.2) (w'.1.1,w'.2) := ⟨E'.field.symm,E'.root.symm⟩
    have key : ∀ l, (K13.Met w.2.1 l ∧ ((K13.caller w.2.1 l).kind = 0 ↔ p = true) ∧ S11.callerRegion (K13.alone w.2.1) 0 l = R) ↔
        (K13.Met w'.2.1 l ∧ ((K13.caller w'.2.1 l).kind = 0 ↔ p = true) ∧ S11.callerRegion (K13.alone w'.2.1) 0 l = R) := by
      intro l
      have e1 := P1853.met_over o l
      have e2 := P1853.caller_over o l
      dsimp only at e1 e2
      rw [← e1, ← e2]
      refine and_congr_right fun hl => ?_
      have := P1853.region_over F.shown F'.shown o hl
      dsimp only at this
      rw [this]
    rcases lt_trichotomy m m' with hl | hl | hl
    · exact absurd ((key m).1 h.1) (h'.2 m hl)
    · exact hl.symm
    · exact absurd ((key m').2 h'.1) (h.2 m' hl)
  · rw [ite_eq_right hi]
    have e : S11.callerRegion (K13.alone w.2.1) 0 m = R := h.1.2.2
    exact ⟨p,by rw [show S11.callerRegion (P598.alone w.2.1) 0 m = R from e]; exact h,by rw [show S11.callerRegion (P598.alone w.2.1) 0 m = R from e]; exact h'⟩

theorem closure_move (ha : a ≠ 0) (A : Set Sph) : closure (P701.affineSphere z a ⁻¹' A) = P701.affineSphere z a ⁻¹' closure A := by
  rw [← move_coe ha]; exact ((move z a ha).preimage_closure A).symm

/-- **Two fresh visits** of callers with corresponding regions are partners. -/
theorem fresh_mate (ha : a ≠ 0) (F : Fine w V) (F' : Fine w' V') (E : MovedEnds z a VV O n w.2 w'.2) (T : TwinCallers z a w V w' V') {b b' : S12.Address}
    {R : Set Sph} {p u u' : Bool} {m m' : ℕ} {x x' : Sph} (h : K13.Names w.2.1 R p m) (h' : K13.Names w'.2.1 (P701.affineSphere z a ⁻¹' R) p m')
    (e : (V b).Enters w.2.1 m p u x) (e' : (V' b').Enters w'.2.1 m' p u' x') (hu : (V' b').up = (V b).up) (hx : P701.affineSphere z a x' = x)
    (hm : (V b).caller < n) : ∃ Θ, Mate z a w V w' V' b b' Θ := by
  have hP := partner_of F F' E h h'
  have c := e.caller; have c' := e'.caller
  obtain ⟨s1,s2⟩ := E.first _ hm (V' b').caller (by rw [c]; exact h.1.1) (by rw [c, c']; exact hP)
  have hk : (K13.caller w'.2.1 (V' b').caller).kind = 0 ↔ (K13.caller w.2.1 (V b).caller).kind = 0 := by rw [c, c', h.1.2.1, h'.1.2.1]
  have hR : S11.callerRegion (K13.alone w'.2.1) 0 (V' b').caller = P701.affineSphere z a ⁻¹' S11.callerRegion (K13.alone w.2.1) 0 (V b).caller := by
    rw [c, c', h.1.2.2, h'.1.2.2]
  have hg : (V' b').goal = (V b).goal := e'.goal.trans e.goal.symm
  obtain ⟨Θ,hΘ⟩ := (T _ _ ⟨b,rfl⟩ ⟨b',rfl⟩ hk hR).2 s1 (V b).goal (V' b').goal (by rw [hg]; exact s2 _ (by rw [e.goal]; exact zero_le.trans_lt hm))
  refine ⟨Θ,hk,hR,by rw [c, c']; exact hP,hg,by rw [e.start, e'.start, iso_zero],e'.positive.trans e.positive.symm,hu,e'.fresh.trans e.fresh.symm,
    fun _ => ⟨e.start,e.circle,e'.circle,?_⟩,?_,hΘ⟩
  · rw [c, c', e.touch, e'.touch, hx]
  · rw [e.part, e'.part, ← closure_move ha]; exact congrArg closure hR

theorem rim_move {m m' : ℕ} (hA : ∃ A : S04.DiskAut, ∀ v ∈ Metric.closedBall (0 : ℂ) 1,
    P701.affineSphere z a ((K13.quantum w'.2.1 m').embed v) = (K13.quantum w.2.1 m).embed (S04.autMap A v)) (ha : a ≠ 0) :
    rimSet w'.2 m' = P701.affineSphere z a ⁻¹' rimSet w.2 m := by
  obtain ⟨A,hA⟩ := hA
  have hinj : Function.Injective (P701.affineSphere z a) := by rw [← move_coe ha]; exact (move z a ha).injective
  unfold rimSet
  ext p
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨S04.autMap A v,P88.autMap_circle A hv,(hA v (P1863.circle_closed hv)).symm⟩
  · rintro ⟨v,hv,h⟩
    rw [← P1853.circle_onto A] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact ⟨u,hu,hinj ((hA u (P1863.circle_closed hu)).trans h)⟩

theorem arc_moved (ha : a ≠ 0) (R A : Set Sph) : HasArc (P701.affineSphere z a ⁻¹' R) (P701.affineSphere z a ⁻¹' A) ↔ HasArc R A := by
  rw [← move_coe ha]
  set H := move z a ha
  constructor
  · rintro ⟨U,hU,⟨p,hp,hp'⟩,hs⟩
    refine ⟨H.symm ⁻¹' U,hU.preimage H.symm.continuous,⟨H p,by simpa using hp,hp'⟩,?_⟩
    rintro q ⟨hq,hq'⟩
    have := hs ⟨hq,by simpa using hq'⟩
    simpa using this
  · rintro ⟨U,hU,⟨p,hp,hp'⟩,hs⟩
    exact ⟨H ⁻¹' U,hU.preimage H.continuous,⟨H.symm p,by simpa using hp,by simpa using hp'⟩,fun q hq => hs hq⟩


theorem visited (b : S12.Address) : Visited V (V b).caller := ⟨b,rfl⟩

/-- **The partner of a child.** -/
theorem kid_mate (ha : a ≠ 0) (F : Fine w V) (F' : Fine w' V') (E : MovedEnds z a VV O n w.2 w'.2) (T : TwinCallers z a w V w' V') {b b' : S12.Address} {Θ : ℝ≥0 ≃o ℝ≥0}
    (M : Mate z a w V w' V' b b' Θ) (i : ℕ) (hm : (V (K13.kid b i)).caller < n) (hg : (V (K13.kid b i)).goal < n) :
    ∃ i' Θ', Mate z a w V w' V' (K13.kid b i) (K13.kid b' i') Θ' ∧
      ∀ t σ, (V b).Cut w.2.1 i (t,σ) → (V' b').Cut w'.2.1 i' (Θ t,σ) := by
  have hinj : Function.Injective (P701.affineSphere z a) := by rw [← move_coe ha]; exact (move z a ha).injective
  obtain ⟨⟨t,σ⟩,hcut,hch⟩ := F.tour.1.children b i
  have ht0 : 0 < t := hcut.1.1.1
  have htl : (t : ℝ≥0∞) < life w.2 (V b).caller (V b).goal := hcut.1.1.2.1
  have htj : jump w.2 (V b).caller (V b).goal σ t ≠ 0 := hcut.1.1.2.2
  have ht0' : 0 < Θ t := by rw [← iso_zero Θ]; exact Θ.strictMono ht0
  have htl' := (M.route.life t).2 htl
  obtain ⟨jp,jn⟩ := M.route.jump t σ ht0 htl
  have htj' : jump w'.2 (V' b').caller (V' b').goal σ (Θ t) ≠ 0 := by
    rcases lt_or_gt_of_ne htj with h | h
    · exact (jn.2 h).ne
    · exact (jp.2 h).ne'
  obtain ⟨i',hcut'⟩ := F'.births.all b' (Θ t) σ ⟨⟨ht0',htl',htj'⟩,by rw [M.start]; exact Θ.strictMono hcut.1.2⟩
  obtain ⟨j',hj',hch'⟩ := F'.tour.1.children b' i'
  obtain rfl := K13.cut_unique hcut' hj'
  have hpc := M.route.piece t σ ht0 htl htj
  have htr := M.route.track t htl
  have hs := F.sign hcut
  have hs' := F'.sign hcut'
  have hbits : (V' (K13.kid b' i')).up = (V (K13.kid b i)).up := by
    have : ((V' (K13.kid b' i')).positive,(V' (K13.kid b' i')).up) = ((V (K13.kid b i)).positive,(V (K13.kid b i)).up) := by
      rw [hs, hs']; simp only [jp]
    exact congrArg Prod.snd this
  suffices H : ∃ Θ', Mate z a w V w' V' (K13.kid b i) (K13.kid b' i') Θ' by
    obtain ⟨Θ',hΘ⟩ := H
    exact ⟨i',Θ',hΘ,fun u τ hu => by obtain ⟨rfl,rfl⟩ := Prod.mk.inj (K13.cut_unique hcut hu); exact hcut'⟩
  obtain ⟨c,hc,hch⟩ := hch
  obtain ⟨c',hc',hch'⟩ := hch'
  have e := piece_eq hc
  have e' := piece_eq hc'
  dsimp only at hch hch'
  rw [← e] at hch
  rw [← e', hpc] at hch'
  change if 0 < jump w.2 (V b).caller (V b).goal σ t then _ else _ at hch
  change if 0 < jump w'.2 (V' b').caller (V' b').goal σ (Θ t) then _ else _ at hch'
  simp only [jp] at hch'
  by_cases hpos : 0 < jump w.2 (V b).caller (V b).goal σ t
  · rw [ite_eq_left hpos] at hch hch'
    obtain ⟨m,h1,h2⟩ := hch
    obtain ⟨m',h1',h2'⟩ := hch'
    exact fresh_mate ha F F' E T h1 h1' h2 h2' hbits htr hm
  · rw [ite_eq_right hpos] at hch hch'
    have hneg : jump w.2 (V b).caller (V b).goal σ t < 0 := lt_of_le_of_ne (not_lt.1 hpos) htj
    have D : Down w.2 (V b).caller (V b).goal σ t := ⟨ht0,htl,hneg⟩
    have D' : Down w'.2 (V' b').caller (V' b').goal σ (Θ t) := ⟨ht0',htl',jn.2 hneg⟩
    obtain ⟨hA,hT⟩ := T _ _ (visited b) (visited b') M.kind M.region
    have hcl : closure (piece w'.2 (V' b').caller (V' b').goal σ (Θ t)) = P701.affineSphere z a ⁻¹' closure (piece w.2 (V b).caller (V b).goal σ t) := by
      rw [hpc, closure_move ha]
    have hsome : (∃ l, (V' b').Stays w'.2.1 (Θ t,σ) l) ↔ ∃ l, (V b).Stays w.2.1 (t,σ) l := by
      simp only [passes_iff]
      rw [F.contacts.some _ (visited b) _ _ _ D, F'.contacts.some _ (visited b') _ _ _ D', hcl, rim_move hA ha, arc_moved ha]
    rw [hsome] at hch'
    by_cases hst : ∃ l, (V b).Stays w.2.1 (t,σ) l
    · rw [ite_eq_left hst] at hch hch'
      -- the first target which stays
      set g := sInf {l | (V b).Stays w.2.1 (t,σ) l} with hgd
      have ec : (V (K13.kid b i)).caller = (V b).caller := by rw [hch]
      have eg : (V (K13.kid b i)).goal = g := by rw [hch]
      rw [ec] at hm; rw [eg] at hg
      obtain ⟨s1,s2⟩ := E.first _ hm (V' b').caller (F.met (visited b)) M.partner
      have same : ∀ l < n, (V' b').Stays w'.2.1 (Θ t,σ) l ↔ (V b).Stays w.2.1 (t,σ) l := fun l hl => by
        rw [passes_iff, passes_iff, F.contacts.stays _ (visited b) _ _ _ D, F'.contacts.stays _ (visited b') _ _ _ D', hcl, mem_preimage]
        rw [show P701.affineSphere z a (aim w'.2 (V' b').caller l) = aim w.2 (V b).caller l from s2 l hl]
      have hmem : (V b).Stays w.2.1 (t,σ) g := Nat.sInf_mem hst
      have hmem' : (V' b').Stays w'.2.1 (Θ t,σ) g := (same g hg).2 hmem
      have hgg : sInf {l | (V' b').Stays w'.2.1 (Θ t,σ) l} = g := by
        refine le_antisymm (Nat.sInf_le hmem') ?_
        have hle : sInf {l | (V' b').Stays w'.2.1 (Θ t,σ) l} ≤ g := Nat.sInf_le hmem'
        have hin : (V' b').Stays w'.2.1 (Θ t,σ) (sInf {l | (V' b').Stays w'.2.1 (Θ t,σ) l}) :=
          Nat.sInf_mem (s := {l | (V' b').Stays w'.2.1 (Θ t,σ) l}) ⟨g,hmem'⟩
        exact Nat.sInf_le ((same _ (hle.trans_lt hg)).1 hin)
      rw [hgg] at hch'
      obtain ⟨Θ',hΘ⟩ := hT s1 g g (s2 g hg)
      obtain ⟨k1,k2⟩ := F.contacts.keep _ (visited b) _ _ _ D g ((passes_iff _ _ _ _).1 hmem)
      obtain ⟨k1',k2'⟩ := F'.contacts.keep _ (visited b') _ _ _ D' g ((passes_iff _ _ _ _).1 hmem')
      have htime : Θ' t = Θ t := by
        refine F'.contacts.simple _ (visited b') g ((hΘ.life t).2 k1) k1' (hinj ?_)
        rw [hΘ.track t k1, k2, k2', htr]
      refine ⟨Θ',?_⟩
      constructor
      · rw [hch, hch']; exact M.kind
      · rw [hch, hch']; exact M.region
      · rw [hch, hch']; exact M.partner
      · rw [hch, hch']
      · rw [hch, hch']; exact htime.symm
      · rw [hch, hch']
      · rw [hch, hch']
      · rw [hch, hch']
      · intro hf; rw [hch] at hf; cases hf
      · rw [hch, hch']; dsimp only
        rw [← e, ← e', hcl]
      · rw [hch, hch']; exact hΘ
    · rw [ite_eq_right hst] at hch hch'
      obtain ⟨m,h1,h2⟩ := hch
      obtain ⟨m',h1',h2'⟩ := hch'
      exact fresh_mate ha F F' E T h1 h1' h2 h2' hbits htr hm

end Two
end CriticalFK.P1991
