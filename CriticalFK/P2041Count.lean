import CriticalFK.P2041Class

/-! P2041, part 9: **finitely many classes of copies** in which callers which leave O₁ have a partner with the same route to the target 0, the same red-root flag, and the same breaks (`Strong`,
`strong_classes`). The proof repeats `P2077.crossing_classes` with these colours. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open CriticalFK.I01
open S11 P227
open K13 (Data)
open P1552 P1553
open P2006 (Live Meets SameWay Matched Few Based localTarget_iff lists_smaller)
open P2077 (Facts Marks smp loc Go loc_finite kk way_of same_inner same_outer key read_le Le Ord)
open P1991 (rimSet Good1)
open P2072 (Room)

/-- What a partner of a caller shows. -/
structure Akin (P G : Set Sph) (O : Window) (D : Data) (n : ℕ) (E : Data) (m : ℕ) : Prop where
  ways : ∀ j, ∃ k, SameWay O D n j E m k
  zero : SameWay O D n 0 E m 0
  red : n = red D ↔ m = red E
  rest : (∀ i, SameWay O D n i E m i) ∨ ∃ N, Cross P G O N D n E m

/-- Callers which are not inside O₁ have partners. -/
def Strong (P G : Set Sph) (O O₁ : Window) (D E : Data) : Prop :=
  ∀ n, Live D n → ¬InternalCaller (K13.caller D.1 n) (points O₁) → (∃ j, Meets O D n j) →
    ∃ m, Live E m ∧ ¬InternalCaller (K13.caller E.1 m) (points O₁) ∧ restrictCaller (K13.caller D.1 n) O [] = restrictCaller (K13.caller E.1 m) O [] ∧ Akin P G O D n E m

section
variable {d : DepthReader} {w : ComparisonSample} {K : Set ℂ} {U : Window} {Z : Wins K U} {m : ℕ} {A : Balls (closure (points Z.V')) U Z.δ m} {B : Fin m → Window} {G : ℕ → ℕ → Prop}
  {L : List DirectedPortion} {s n s' n' : ℕ}

/-- The code of the route to the target 0. -/
def code0 (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) (L : List DirectedPortion) (x : ℕ × ℕ) : LCode L :=
  lcode L (slotFan (Mk L) d w x.1 x.2).R ((slotFan (Mk L) d w x.1 x.2).chart (targetPoint w x.1 x.2 0)) (onSphere Z.V') ((slotFan (Mk L) d w x.1 x.2).P (targetPoint w x.1 x.2 0))

/-- Ways to the targets 0, if both are outer ones. -/
theorem same_zero (H : Facts d w Z A B G) (N : Marks d w Z G L) (hp : G s n) (hp' : G s' n') (h : key d w Z A B L (s, n) = key d w Z A B L (s', n'))
    (hc : code0 d w Z L (s,n) = code0 d w Z L (s',n')) (hV : targetPoint w s n 0 ∉ onSphere Z.V) (hV' : targetPoint w s' n' 0 ∉ onSphere Z.V) :
    P2077.Same d w K s n 0 s' n' 0 := by
  have H1 := N.ok s n hp
  have H2 := N.ok s' n' hp'
  have hy := slot_test H1 0
  have hy' := slot_test H2 0
  have T := P2077.key_pair H N hp hp' h
  have hVV : onSphere Z.V ⊆ onSphere Z.V' := image_mono (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3)))
  have e := duo_read (whole_duo T hy hy' (T.m _ ⟨0,rfl⟩ _ ⟨0,rfl⟩) (E := False) False.elim) (T.link hy hy') (code_alike hc) (T.start hy hy') (pt '' K) (V := Z.V) hVV
    (Or.inr (by rw [T.l.ok.finish _ hy, T.r.ok.finish _ hy']; exact ⟨hV,hV'⟩))
  rw [slot_path H1 hy, slot_path H2 hy', slot_chart H1 hy, slot_chart H2 hy', slot_region, slot_region] at e
  intro x hx y hy
  rw [read_le N hp 0 hx hy, read_le N hp' 0 hx hy, e]
end

section one
variable {O O₁ P : Window} {G : Set Sph} {ω : ℕ → Full} {e : ℕ → ℕ} {Z : Wins (closure (points O)) O₁} {m : ℕ} {A : Balls (closure (points Z.V')) O₁ Z.δ m}
variable {B : Fin m → Window} {L : List DirectedPortion} {N : ℕ}

/-- The four new colours. -/
def extra (ω : ℕ → Full) (e : ℕ → ℕ) (Z : Wins (closure (points O)) O₁) (L : List DirectedPortion) (N : ℕ) (x : ℕ × ℕ) : LCode L × Prop × Prop × (Fin (N+1) → Fin (N+1) → Prop) :=
  (code0 K13.depth (smp ω e) Z L x, targetPoint (smp ω e) x.1 x.2 0 ∈ onSphere Z.V, x.2 = red (ω (e x.1)).2, fun p q => Splits O (ω (e x.1)).2 x.2 p q)

/-- The classes which the live callers of the copy t realize. -/
def seen (ω : ℕ → Full) (e : ℕ → ℕ) (Z : Wins (closure (points O)) O₁) (A : Balls (closure (points Z.V')) O₁ Z.δ m) (B : Fin m → Window) (L : List DirectedPortion) (N : ℕ) (t : ℕ) :=
  (fun x => (kk ω e Z A B L x, extra ω e Z L N x)) '' {x | x.1 = t ∧ Go ω e Z.V' O₁ x.1 x.2 ∧ Live (ω (e x.1)).2 x.2}

/-- **Two copies which realize the same classes.** -/
theorem strong_of (slots : ∀ t n, K13.Met (ω t).2.1 n → Slot K13.depth (K13.alone (ω t).2.1) 0 n)
    (H : Facts K13.depth (smp ω e) Z A B (Go ω e Z.V' O₁)) (M : Marks K13.depth (smp ω e) Z (Go ω e Z.V' O₁) L)
    (hN : ∀ s n, Go ω e Z.V' O₁ s n → Caught (onSphere P) G (rimSet (ω (e s)).2 n ∩ onSphere O) (P598.localTarget (ω (e s)).2.1 n O) N) {s t : ℕ}
    (hst : seen ω e Z A B L N s = seen ω e Z A B L N t) : Strong (onSphere P) G O O₁ (ω (e s)).2 (ω (e t)).2 := by
  have cO : points O ⊆ points Z.V := subset_closure.trans Z.k0
  have cV : points Z.V ⊆ points Z.V' := Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3))
  have cO' : points O ⊆ points Z.V' := cO.trans cV
  rintro n hn hi ⟨j,hj⟩
  -- the caller crosses
  have hS : Slot K13.depth (smp ω e) s n := by
    have H := slots _ n hn.1
    exact ⟨H.pres, ⟨⟨H.all.ok.valid, H.all.ok.disc, H.all.ok.rim, H.all.ok.most, H.all.ok.off⟩, H.all.region, H.all.lay⟩, H.pull⟩
  obtain ⟨z, hzO, hz⟩ : ∃ z ∈ onSphere O, z ∈ (fanPortion K13.depth (smp ω e) s n (targetPoint (smp ω e) s n j)).trace := by
    rcases hj with h | ⟨z, hz, a, b, h0, h1, h2, h3, -⟩
    · refine ⟨_, h, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      exact P2077.route_finish hS.all.ok j
    · exact ⟨z, hz, a, ⟨h0, h1.trans h2⟩, h3⟩
  have hfr : frontier (points (slotCaller K13.depth (smp ω e).1 s n).node.domain) ⊆ (hl (slotCaller K13.depth (smp ω e).1 s n)).trace := by
    obtain ⟨u, hu, -⟩ := hzO
    obtain ⟨i, -⟩ := mem_iUnion.1 (A.cover (subset_closure (cO' hu)))
    exact (H.base.fine i s _ hS.pres.1).1.1
  obtain ⟨c1, c2⟩ := P2077.route_crosses hS.all hfr O j hz hzO
  have g : Go ω e Z.V' O₁ s n := ⟨hn.1, c1.mono (inter_subset_inter_right _ cO'), c2.mono (inter_subset_inter_right _ cO'), hi⟩
  -- the partner
  obtain ⟨⟨t', p⟩, ⟨et, g', hp⟩, hkx⟩ := hst.subset ⟨(s, n), ⟨rfl, g, hn⟩, rfl⟩
  change t' = t at et
  subst et
  have hk : kk ω e Z A B L (t', p) = kk ω e Z A B L (s, n) := congrArg Prod.fst hkx
  have hx : extra ω e Z L N (t', p) = extra ω e Z L N (s, n) := congrArg Prod.snd hkx
  have x1 : code0 K13.depth (smp ω e) Z L (s, n) = code0 K13.depth (smp ω e) Z L (t', p) := (congrArg Prod.fst hx).symm
  have x2 : targetPoint (smp ω e) s n 0 ∈ onSphere Z.V ↔ targetPoint (smp ω e) t' p 0 ∈ onSphere Z.V := (iff_of_eq (congrArg (fun c => c.2.1) hx)).symm
  have x3 : n = red (ω (e s)).2 ↔ p = red (ω (e t')).2 := (iff_of_eq (congrArg (fun c => c.2.2.1) hx)).symm
  have x4 : ∀ a ≤ N, ∀ b ≤ N, Splits O (ω (e s)).2 n a b ↔ Splits O (ω (e t')).2 p a b := fun a ha b hb =>
    (iff_of_eq (congrFun (congrFun (congrArg (fun c => c.2.2.2) hx) ⟨a,Nat.lt_succ_of_le ha⟩) ⟨b,Nat.lt_succ_of_le hb⟩)).symm
  have k1 : key K13.depth (smp ω e) Z A B L (s, n) = key K13.depth (smp ω e) Z A B L (t', p) := (congrArg Prod.fst hk).symm
  have k2 : loc ω e Z.V' (s, n) = loc ω e Z.V' (t', p) := (congrArg Prod.snd hk).symm
  have pic : restrictCaller (K13.caller (ω (e s)).2.1 n) O [] = restrictCaller (K13.caller (ω (e t')).2.1 p) O [] :=
    P227.restrict_smaller (V := Z.V') (V₁ := O) cO' (congrArg Prod.fst k2)
  have lists : ∀ i, P598.localTarget (ω (e s)).2.1 n Z.V' i = P598.localTarget (ω (e t')).2.1 p Z.V' i := fun i => congrFun (congrArg (fun c => c.2.2) k2) i
  have listO := lists_smaller cO' lists
  have off : ∀ {z : Sph}, z ∉ onSphere Z.V → ∀ y ∈ onSphere O, y ≠ z := fun hz y hy hh => hz (hh ▸ image_mono cO hy)
  -- ways to one target
  have inner : ∀ i k, targetPoint (smp ω e) s n i ∈ onSphere Z.V → targetPoint (smp ω e) s n i = targetPoint (smp ω e) t' p k →
      SameWay O (ω (e s)).2 n i (ω (e t')).2 p k := fun i k hV hh => way_of H g g' (same_inner H M g g' k1 hh hV) fun y _ => by rw [hh]
  refine ⟨p,hp,g'.2.2.2,pic,fun i => ?_,?_,x3,.inr ⟨N,listO,fun i i' hi h => inner i i' (image_mono cO hi) h,hN s n g,hN t' p g',x4⟩⟩
  · by_cases hV : targetPoint (smp ω e) s n i ∈ onSphere Z.V
    · have h1 : P2006.Entry (targetPoint (P598.alone (ω (e s)).2.1) 0 n) (onSphere Z.V') _ (targetPoint (smp ω e) s n i) := ⟨i, image_mono cV hV, rfl, rfl⟩
      rw [← localTarget_iff, lists, localTarget_iff] at h1
      obtain ⟨k, -, -, hk⟩ := h1
      exact ⟨k,inner i k hV hk.symm⟩
    · obtain ⟨k, hk, hs⟩ := same_outer H M g g' k1 hV
      exact ⟨k,way_of H g g' hs fun y hy => iff_of_true (off hV y hy) (off hk y hy)⟩
  · by_cases hV : targetPoint (smp ω e) s n 0 ∈ onSphere Z.V
    · -- both are the first target in V
      have hV' := x2.1 hV
      have h1 := (localTarget_iff (ω (e s)).2 n Z.V' 0 (targetPoint (smp ω e) s n 0)).2 ⟨0,image_mono cV hV,by simp,rfl⟩
      have h2 := (localTarget_iff (ω (e t')).2 p Z.V' 0 (targetPoint (smp ω e) t' p 0)).2 ⟨0,image_mono cV hV',by simp,rfl⟩
      rw [lists, h2] at h1
      exact inner 0 0 hV (Option.some.inj h1).symm
    · have hV' := fun h => hV (x2.2 h)
      exact way_of H g g' (same_zero H M g g' k1 x1 hV hV') fun y hy => iff_of_true (off hV y hy) (off hV' y hy)

end one

/-- **One sample**: finitely many classes. -/
theorem strong_classes {O O₁ P : Window} {G : Set Sph} {ω : ℕ → Full} (Bt : Between P O G) (Z : Wins (closure (points O)) O₁) {m : ℕ} (A : Balls (closure (points Z.V')) O₁ Z.δ m)
    (slots : ∀ t n, K13.Met (ω t).2.1 n → Slot K13.depth (K13.alone (ω t).2.1) 0 n) (pairs : ∀ s t, Matched (ω s).2 (ω t).2)
    (room : ∀ t, Room (tr (ω t))) (good : ∀ t n, K13.Met (ω t).2.1 n → Good1 (tr (ω t)) n)
    (few : ∀ s, Few Z.V' O₁ (ω s).2) (kn : Classes (fun w w' : Full => K13.SameLocal Z.V' O₁ w.2 w'.2) ω) (based : Based A ω) :
    Classes (fun w w' => Strong (onSphere P) G O O₁ w.2 w'.2) ω := by
  obtain ⟨M₁, c₁, h₁⟩ := based
  obtain ⟨M₂, c₂, h₂⟩ := kn
  refine P2077.refine_classes (M := M₁ * M₂) (fun t => finProdFinEquiv (c₁ t, c₂ t)) fun i => ?_
  let S : Set ℕ := {t | finProdFinEquiv (c₁ t, c₂ t) = i}
  rcases S.eq_empty_or_nonempty with h0 | ⟨s₀, hs₀⟩
  · exact ⟨1, fun _ => 0, fun s _ hs => absurd (show s ∈ S from hs) (by rw [h0]; exact notMem_empty _)⟩
  let e : ℕ → ℕ := fun s => if s ∈ S then s else s₀
  have he : ∀ s, e s ∈ S := fun s => by show (if _ then _ else _) ∈ S; split_ifs with h <;> assumption
  have hid : ∀ s ∈ S, e s = s := fun s hs => ite_eq_left hs
  have hc : ∀ s t, (c₁ (e s), c₂ (e s)) = (c₁ (e t), c₂ (e t)) := fun s t => finProdFinEquiv.injective ((he s).trans (he t).symm)
  obtain ⟨B, hB⟩ := h₁ e fun s t => congrArg Prod.fst (hc s t)
  have kn' : ∀ s, K13.SameLocal Z.V' O₁ (ω (e s)).2 (ω (e 0)).2 := fun s => h₂ _ _ (congrArg Prod.snd (hc s 0))
  have H := P2077.facts Z A slots pairs (few (e 0)) kn' hB
  obtain ⟨L, M⟩ := H.marks
  have cO' : points O ⊆ points Z.V' := subset_closure.trans (Z.k0.trans (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3))))
  obtain ⟨N, hN⟩ := exists_bound (e := e) cO' Bt room good (few (e 0)) kn'
  have hfin : ((fun x => (kk ω e Z A B L x, extra ω e Z L N x)) '' {x | Go ω e Z.V' O₁ x.1 x.2}).Finite := by
    refine (((P2077.key_finite H M).prod (loc_finite (few (e 0)) kn')).prod (toFinite (univ : Set (LCode L × Prop × Prop × (Fin (N+1) → Fin (N+1) → Prop))))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩, mem_univ _⟩
  obtain ⟨K, g, hg⟩ := P2077.code (seen ω e Z A B L N) S (hfin.finite_subsets.subset (by
    rintro _ ⟨t, -, rfl⟩
    exact image_mono fun x hx => hx.2.1))
  refine ⟨K, g, fun s t hs ht hh => ?_⟩
  have := strong_of slots H M hN (hg s hs t ht hh)
  rwa [hid s hs, hid t ht] at this

end CriticalFK.P2041
#print axioms CriticalFK.P2041.strong_classes
