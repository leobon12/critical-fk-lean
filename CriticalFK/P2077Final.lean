import CriticalFK.P2077Cross
import CriticalFK.P2006Plan

/-! P2077: **`P2006.Gap6`** (crossings). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2077
open CriticalFK.I01
open S11 P227
open K13 (Data)
open P1552 P1553
open P2006 (Live Meets SameWay Crossing Matched Few Based two Slots Pairs Frames Bases InRoom Entry localTarget_iff lists_smaller)

/-- The copies e 0, e 1, … as one sample. -/
def smp (ω : ℕ → Full) (e : ℕ → ℕ) : ComparisonSample := K13.gather fun s => (ω (e s)).2.1

/-- What `K13.Knows` shows of a crossing caller in V. -/
def loc (ω : ℕ → Full) (e : ℕ → ℕ) (V : Window) (x : ℕ × ℕ) : CellPattern × Option Sph × (ℕ → Option Sph) :=
  (restrictCaller (slotCaller K13.depth (smp ω e).1 x.1 x.2) V [], src (smp ω e) V x, fun k => P598.localTarget (ω (e x.1)).2.1 x.2 V k)

/-- The callers which are compared. -/
def Go (ω : ℕ → Full) (e : ℕ → ℕ) (V O₁ : Window) (s n : ℕ) : Prop :=
  K13.Met (ω (e s)).2.1 n ∧ CrossingCaller (K13.caller (ω (e s)).2.1 n) (points V) (points O₁)

theorem loc_finite {ω : ℕ → Full} {e : ℕ → ℕ} {V O₁ : Window} (few : Few V O₁ (ω (e 0)).2) (kn : ∀ s, K13.SameLocal V O₁ (ω (e s)).2 (ω (e 0)).2) :
    (loc ω e V '' {x | Go ω e V O₁ x.1 x.2}).Finite := by
  have h0 : {n | K13.Met (ω (e 0)).2.1 n ∧ CrossingCaller (K13.caller (ω (e 0)).2.1 n) (points V) (points O₁)}.Finite := few
  refine (h0.image fun n => loc ω e V (0, n)).subset ?_
  rintro _ ⟨⟨s, n⟩, ⟨hm, hc⟩, rfl⟩
  obtain ⟨m, m1, m2, m3, m4, m5⟩ := (kn s).1.2.2.2 n hm.1 hc
  have hk : (K13.caller (ω (e s)).2.1 n).kind = (K13.caller (ω (e 0)).2.1 m).kind := congrArg CellPattern.kind m3
  refine ⟨m, ⟨⟨m1, fun h => hm.2 (hk.trans h)⟩, m2⟩, ?_⟩
  have e2 : src (smp ω e) V (0, m) = src (smp ω e) V (s, n) := by
    have m4' : sourcePoint (smp ω e) s n ∈ onSphere V ∨ sourcePoint (smp ω e) 0 m ∈ onSphere V → sourcePoint (smp ω e) s n = sourcePoint (smp ω e) 0 m := m4
    unfold src
    by_cases h : sourcePoint (smp ω e) s n ∈ onSphere V ∨ sourcePoint (smp ω e) 0 m ∈ onSphere V
    · simp only [m4' h]
    · rw [not_or] at h
      rw [ite_eq_right h.1, ite_eq_right h.2]
  exact Prod.ext m3.symm (Prod.ext e2 (funext fun k => (m5 k).symm))

section one
variable {O O₁ : Window} {ω : ℕ → Full} {e : ℕ → ℕ} (Z : Wins (closure (points O)) O₁) {m : ℕ} (A : Balls (closure (points Z.V')) O₁ Z.δ m)

theorem facts (slots : ∀ t n, K13.Met (ω t).2.1 n → Slot K13.depth (K13.alone (ω t).2.1) 0 n) (pairs : ∀ s t, Matched (ω s).2 (ω t).2)
    (few : Few Z.V' O₁ (ω (e 0)).2) (kn : ∀ s, K13.SameLocal Z.V' O₁ (ω (e s)).2 (ω (e 0)).2) {B : Fin m → Window} (hB : Base K13.depth (smp ω e).1 O₁ A B) :
    Facts K13.depth (smp ω e) Z A B (Go ω e Z.V' O₁) where
  base := hB
  slots := fun s n h => by
    have H := slots _ n h.1
    exact ⟨H.pres, ⟨⟨H.all.ok.valid, H.all.ok.disc, H.all.ok.rim, H.all.ok.most, H.all.ok.off⟩, H.all.region, H.all.lay⟩, H.pull⟩
  big := fun s n h i hh => h.2.2.2 (hh.trans (A.le i))
  tst := fun s n s' n' j j' h h' hs => pairs (e s) (e s') Z.V' n n' j j' h.1 h'.1 hs
  srcs := by
    refine ((loc_finite few kn).image fun c => c.2.1).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

variable {Z A}
variable {B : Fin m → Window} {L : List DirectedPortion}

/-- Class and local data. -/
def kk (ω : ℕ → Full) (e : ℕ → ℕ) (Z : Wins (closure (points O)) O₁) (A : Balls (closure (points Z.V')) O₁ Z.δ m) (B : Fin m → Window) (L : List DirectedPortion) (x : ℕ × ℕ) :=
  (key K13.depth (smp ω e) Z A B L x, loc ω e Z.V' x)

/-- The classes which the live callers of the copy t realize. -/
def seen (ω : ℕ → Full) (e : ℕ → ℕ) (Z : Wins (closure (points O)) O₁) (A : Balls (closure (points Z.V')) O₁ Z.δ m) (B : Fin m → Window) (L : List DirectedPortion) (t : ℕ) :=
  kk ω e Z A B L '' {x | x.1 = t ∧ Go ω e Z.V' O₁ x.1 x.2 ∧ Live (ω (e x.1)).2 x.2}

theorem way_of {s n j t p k : ℕ} (H : Facts K13.depth (smp ω e) Z A B (Go ω e Z.V' O₁)) (g : Go ω e Z.V' O₁ s n) (g' : Go ω e Z.V' O₁ t p)
    (h : Same K13.depth (smp ω e) (closure (points O)) s n j t p k)
    (hf : ∀ y ∈ onSphere O, y ≠ targetPoint (smp ω e) s n j ↔ y ≠ targetPoint (smp ω e) t p k) : SameWay O (ω (e s)).2 n j (ω (e t)).2 p k := by
  have hO : onSphere O ⊆ pt '' closure (points O) := image_mono subset_closure
  have r : ∀ {s n j : ℕ}, Go ω e Z.V' O₁ s n → ∀ x y, FanBefore (ω (e s)).2 n j x y ↔
      Le (fanPortion K13.depth (smp ω e) s n (targetPoint (smp ω e) s n j)) x y ∧ y ≠ targetPoint (smp ω e) s n j := fun {s n j} g x y => by
    have hfin := route_finish (H.slots s n g).all.ok j
    constructor
    · rintro ⟨a, b, h0, h1, h2, h3, h4, h5⟩
      exact ⟨⟨a, b, h0, h1, h2, h3, h4⟩, fun hh => h5 (hh.trans hfin.symm)⟩
    · rintro ⟨⟨a, b, h0, h1, h2, h3, h4⟩, h5⟩
      exact ⟨a, b, h0, h1, h2, h3, h4, fun hh => h5 (hh.trans hfin)⟩
  intro x hx y hy
  rw [r g, r g']
  exact and_congr (h x (hO hx) y (hO hy)) (hf y hy)

/-- **Two copies which realize the same classes.** -/
theorem crossing_of (slots : ∀ t n, K13.Met (ω t).2.1 n → Slot K13.depth (K13.alone (ω t).2.1) 0 n)
    (H : Facts K13.depth (smp ω e) Z A B (Go ω e Z.V' O₁)) (N : Marks K13.depth (smp ω e) Z (Go ω e Z.V' O₁) L) {s t : ℕ}
    (hst : seen ω e Z A B L s = seen ω e Z A B L t) : Crossing O O₁ (ω (e s)).2 (ω (e t)).2 := by
  have cO : points O ⊆ points Z.V := subset_closure.trans Z.k0
  have cV : points Z.V ⊆ points Z.V' := Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3))
  have cO' : points O ⊆ points Z.V' := cO.trans cV
  intro n hn hi j hj
  -- the caller crosses
  have hS : Slot K13.depth (smp ω e) s n := by
    have H := slots _ n hn.1
    exact ⟨H.pres, ⟨⟨H.all.ok.valid, H.all.ok.disc, H.all.ok.rim, H.all.ok.most, H.all.ok.off⟩, H.all.region, H.all.lay⟩, H.pull⟩
  obtain ⟨z, hzO, hz⟩ : ∃ z ∈ onSphere O, z ∈ (fanPortion K13.depth (smp ω e) s n (targetPoint (smp ω e) s n j)).trace := by
    rcases hj with h | ⟨z, hz, a, b, h0, h1, h2, h3, -⟩
    · refine ⟨_, h, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      exact route_finish hS.all.ok j
    · exact ⟨z, hz, a, ⟨h0, h1.trans h2⟩, h3⟩
  have hfr : frontier (points (slotCaller K13.depth (smp ω e).1 s n).node.domain) ⊆ (hl (slotCaller K13.depth (smp ω e).1 s n)).trace := by
    obtain ⟨u, hu, -⟩ := hzO
    obtain ⟨i, -⟩ := mem_iUnion.1 (A.cover (subset_closure (cO' hu)))
    exact (H.base.fine i s _ hS.pres.1).1.1
  obtain ⟨c1, c2⟩ := route_crosses hS.all hfr O j hz hzO
  have g : Go ω e Z.V' O₁ s n := ⟨hn.1, c1.mono (inter_subset_inter_right _ cO'), c2.mono (inter_subset_inter_right _ cO'), hi⟩
  -- the partner
  obtain ⟨⟨t', p⟩, ⟨et, g', hp⟩, hk⟩ := hst.subset ⟨(s, n), ⟨rfl, g, hn⟩, rfl⟩
  change t' = t at et
  subst et
  have k1 : key K13.depth (smp ω e) Z A B L (s, n) = key K13.depth (smp ω e) Z A B L (t', p) := (congrArg Prod.fst hk).symm
  have k2 : loc ω e Z.V' (s, n) = loc ω e Z.V' (t', p) := (congrArg Prod.snd hk).symm
  have pic : restrictCaller (K13.caller (ω (e s)).2.1 n) O [] = restrictCaller (K13.caller (ω (e t')).2.1 p) O [] :=
    restrict_smaller (V := Z.V') (V₁ := O) cO' (congrArg Prod.fst k2)
  have lists : ∀ i, P598.localTarget (ω (e s)).2.1 n Z.V' i = P598.localTarget (ω (e t')).2.1 p Z.V' i := fun i => congrFun (congrArg (fun c => c.2.2) k2) i
  by_cases hV : targetPoint (smp ω e) s n j ∈ onSphere Z.V
  · have h1 : Entry (targetPoint (P598.alone (ω (e s)).2.1) 0 n) (onSphere Z.V') _ (targetPoint (smp ω e) s n j) := ⟨j, image_mono cV hV, rfl, rfl⟩
    rw [← localTarget_iff, lists, localTarget_iff] at h1
    obtain ⟨k, -, -, hk⟩ := h1
    have hk' : targetPoint (smp ω e) s n j = targetPoint (smp ω e) t' p k := hk.symm
    refine ⟨p, k, hp, g'.2.2.2, pic, way_of H g g' (same_inner H N g g' k1 hk' hV) fun y _ => by rw [hk'], fun _ => ⟨hk', lists_smaller cO' lists⟩⟩
  · obtain ⟨k, hk, hs⟩ := same_outer H N g g' k1 hV
    have off : ∀ {z : Sph}, z ∉ onSphere Z.V → ∀ y ∈ onSphere O, y ≠ z := fun hz y hy hh => hz (hh ▸ image_mono cO hy)
    exact ⟨p, k, hp, g'.2.2.2, pic, way_of H g g' hs fun y hy => iff_of_true (off hV y hy) (off hk y hy), fun hh => absurd (image_mono cO hh) hV⟩

end one

/-- **One sample**: finitely many classes. -/
theorem crossing_classes {O O₁ : Window} {ω : ℕ → Full} (Z : Wins (closure (points O)) O₁) {m : ℕ} (A : Balls (closure (points Z.V')) O₁ Z.δ m)
    (slots : ∀ t n, K13.Met (ω t).2.1 n → Slot K13.depth (K13.alone (ω t).2.1) 0 n) (pairs : ∀ s t, Matched (ω s).2 (ω t).2)
    (few : ∀ s, Few Z.V' O₁ (ω s).2) (kn : Classes (fun w w' : Full => K13.SameLocal Z.V' O₁ w.2 w'.2) ω) (based : Based A ω) :
    Classes (fun w w' => Crossing O O₁ w.2 w'.2) ω := by
  obtain ⟨M₁, c₁, h₁⟩ := based
  obtain ⟨M₂, c₂, h₂⟩ := kn
  refine refine_classes (M := M₁ * M₂) (fun t => finProdFinEquiv (c₁ t, c₂ t)) fun i => ?_
  let S : Set ℕ := {t | finProdFinEquiv (c₁ t, c₂ t) = i}
  rcases S.eq_empty_or_nonempty with h0 | ⟨s₀, hs₀⟩
  · exact ⟨1, fun _ => 0, fun s _ hs => absurd (show s ∈ S from hs) (by rw [h0]; exact notMem_empty _)⟩
  let e : ℕ → ℕ := fun s => if s ∈ S then s else s₀
  have he : ∀ s, e s ∈ S := fun s => by show (if _ then _ else _) ∈ S; split_ifs with h <;> assumption
  have hid : ∀ s ∈ S, e s = s := fun s hs => ite_eq_left hs
  have hc : ∀ s t, (c₁ (e s), c₂ (e s)) = (c₁ (e t), c₂ (e t)) := fun s t => finProdFinEquiv.injective ((he s).trans (he t).symm)
  obtain ⟨B, hB⟩ := h₁ e fun s t => congrArg Prod.fst (hc s t)
  have kn' : ∀ s, K13.SameLocal Z.V' O₁ (ω (e s)).2 (ω (e 0)).2 := fun s => h₂ _ _ (congrArg Prod.snd (hc s 0))
  have H := facts Z A slots pairs (few (e 0)) kn' hB
  obtain ⟨L, N⟩ := H.marks
  have hfin : (kk ω e Z A B L '' {x | Go ω e Z.V' O₁ x.1 x.2}).Finite := by
    refine ((key_finite H N).prod (loc_finite (few (e 0)) kn')).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  obtain ⟨K, g, hg⟩ := code (seen ω e Z A B L) S (hfin.finite_subsets.subset (by
    rintro _ ⟨t, -, rfl⟩
    exact image_mono fun x hx => hx.2.1))
  refine ⟨K, g, fun s t hs ht hh => ?_⟩
  have := crossing_of slots H N (hg s hs t ht hh)
  rwa [hid s hs, hid t ht] at this

/-- **`P2006.Gap6`.** -/
theorem Gap6_of (hF : CriticalFK.I01.FieldInputMeasurable) : CriticalFK.P2006.Gap6 := by
  intro h2 h3 h4 h5 O O₁ hOO hc Ω _ x T F L hb q hq U hU κ hκ hK
  obtain ⟨p1, p2, p3, -⟩ := hF .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  obtain ⟨Z⟩ := exists_wins hOO.1 hOO.2
  obtain ⟨m, ⟨A⟩⟩ := exists_balls Z.comp Z.c4 Z.pos
  have a1 := onCopies_typical (κ := κ) (U := U) (h2 Ω _ x T F L hb q hq)
  have a2 := h3 Ω _ x T F L hb q hq U hU κ hκ hK
  have a3 := h4 Z.V' O₁ ⟨Z.comp, Z.c4⟩ hc Ω _ x T F L hb q hq U hU κ hκ hK
  have a4 := h5 O₁ _ _ m A Z.comp Z.c4 hc Ω _ x T F L hb q hq U hU κ hκ hK
  intro i5 a₀
  filter_upwards [a1, a2, a3, a4, @hK i5] with l l1 l2 l3 l4 l5
  filter_upwards [l1, l2, l3, l4, l5] with ω b1 b2 b3 b4 b5 hOU
  exact crossing_classes Z A b1 b2 (b3 hOU).1 (b5 Z.V' O₁ ⟨Z.comp, Z.c4⟩ hOU hc) (b4 hOU)

end CriticalFK.P2077
#print axioms CriticalFK.P2077.Gap6_of
