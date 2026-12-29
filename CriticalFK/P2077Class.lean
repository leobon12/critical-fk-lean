import CriticalFK.P2077Marks
import CriticalFK.P2077Order

/-! P2077: `P227Big` for the callers of a set G: finitely many classes, and two callers of one class visit the points of K in the same order
on their ways to one common target, or to outer targets which correspond to each other. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P2077
open S11 P227

/-- The source point, if it is in V. -/
def src (w : ComparisonSample) (V : Window) (x : ℕ × ℕ) : Option Sph := if sourcePoint w x.1 x.2 ∈ onSphere V then some (sourcePoint w x.1 x.2) else none

theorem src_eq {w : ComparisonSample} {V : Window} {x x' : ℕ × ℕ} (h : src w V x = src w V x') :
    sourcePoint w x.1 x.2 = sourcePoint w x'.1 x'.2 ∨ (sourcePoint w x.1 x.2 ∉ onSphere V ∧ sourcePoint w x'.1 x'.2 ∉ onSphere V) := by
  unfold src at h
  by_cases h1 : sourcePoint w x.1 x.2 ∈ onSphere V <;> by_cases h2 : sourcePoint w x'.1 x'.2 ∈ onSphere V
  · rw [ite_eq_left h1, ite_eq_left h2] at h; exact Or.inl (Option.some.inj h)
  · rw [ite_eq_left h1, ite_eq_right h2] at h; cases h
  · rw [ite_eq_right h1, ite_eq_left h2] at h; cases h
  · exact Or.inr ⟨h1, h2⟩

variable {K : Set ℂ} {U : Window}

/-- What is used of one sample at the callers of G. -/
structure Facts (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (O : Fin m → Window) (G : ℕ → ℕ → Prop) : Prop where
  base : Base d w.1 U A O
  slots : ∀ s n, G s n → Slot d w s n
  big : ∀ s n, G s n → A.Big (slotCaller d w.1 s n)
  tst : ∀ s n s' n' j j', G s n → G s' n' → Sm d w Z.V' s n s' n' → Mt d w Z.V' s n s' n' (targetPoint w s n j) (targetPoint w s' n' j')
  srcs : (src w Z.V' '' {x | G x.1 x.2}).Finite

variable {d : DepthReader} {w : ComparisonSample} {Z : Wins K U} {m : ℕ} {A : Balls (closure (points Z.V')) U Z.δ m} {O : Fin m → Window} {G : ℕ → ℕ → Prop}

/-- The list of markers with its facts. -/
structure Marks (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) (G : ℕ → ℕ → Prop) (L : List DirectedPortion) : Prop where
  ok : ∀ s n, G s n → SlotOK (Mk L) d w s n
  clean : ∀ s n, G s n → Clean d w L s n
  cross : ∀ s n, G s n → ∀ b ∈ Z.bands, ∀ y ∈ (slotFan (Mk L) d w s n).Y, Cross L b.1 b.2 ((slotFan (Mk L) d w s n).P y)

theorem Facts.marks (H : Facts d w Z A O G) : ∃ L, Marks d w Z G L := by
  obtain ⟨L, -, h2, -, h3⟩ := exists_markers H.base H.slots subset_closure Z.bands Z.bands_ok
  exact ⟨L, h2, fun s n hp => (h3 s n hp (H.big s n hp)).1, fun s n hp => (h3 s n hp (H.big s n hp)).2⟩

variable {L : List DirectedPortion} {s n s' n' : ℕ}

theorem Marks.one (N : Marks d w Z G L) (hp : G s n) : One (slotFan (Mk L) d w s n) (tests w s n) L (onSphere Z.V₂) (onSphere Z.V') := by
  have H := N.ok s n hp
  refine ⟨slot_ok H, tests_sub H, slot_follow H, (N.clean s n hp).clean, fun y hy => ?_⟩
  exact ((N.cross s n hp _ (List.mem_cons_self ..) y hy).sub (image_mono subset_closure) (image_mono Z.s3)).band ((slot_ok H).simple y hy)

/-- The first part of the class. -/
def key₀ (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (O : Fin m → Window) (x : ℕ × ℕ) : Pic m × Option Sph :=
  (A.pic O (slotCaller d w.1 x.1 x.2), src w Z.V' x)

theorem same_pic (H : Facts d w Z A O G) (hp : G s n) (hp' : G s' n') (h : key₀ d w Z A O (s, n) = key₀ d w Z A O (s', n')) : SamePic A O d w s n s' n' :=
  ⟨H.slots s n hp, H.slots s' n' hp', H.big s n hp, H.big s' n' hp', congrArg Prod.fst h⟩

theorem same_two (H : Facts d w Z A O G) (hp : G s n) (hp' : G s' n') (h : key₀ d w Z A O (s, n) = key₀ d w Z A O (s', n')) :
    Two (slotFan (Mk L) d w s n) (slotFan (Mk L) d w s' n') L (onSphere Z.V') :=
  (same_pic H hp hp' h).two H.base subset_closure L (src_eq (x := (s, n)) (x' := (s', n')) (congrArg Prod.snd h))

/-- P6.13 for two paths to sampled targets (the proof of `P227.same_match`). -/
theorem same_match (H : Facts d w Z A O G) (N : Marks d w Z G L) (hp : G s n) (hp' : G s' n') (h : key₀ d w Z A O (s, n) = key₀ d w Z A O (s', n'))
    {y y' : Sph} (hy : y ∈ (slotFan (Mk L) d w s n).Y) (hy' : y' ∈ (slotFan (Mk L) d w s' n').Y) (hm : Sm d w Z.V' s n s' n' → Mt d w Z.V' s n s' n' y y') :
    Matches (slotFan (Mk L) d w s n).R (slotFan (Mk L) d w s' n').R Z.V' ((slotFan (Mk L) d w s n).chart y) ((slotFan (Mk L) d w s' n').chart y')
      ((slotFan (Mk L) d w s n).P y) ((slotFan (Mk L) d w s' n').P y') := by
  have P := same_pic H hp hp' h
  have H1 := N.ok s n hp
  have H2 := N.ok s' n' hp'
  by_cases hne : ((hl (slotCaller d w.1 s n)).trace ∩ closure (points Z.V')).Nonempty
  · have := hm (P.inside H.base subset_closure Z.le' hne 0 0)
    rw [slot_region, slot_region, slot_chart H1 hy, slot_chart H2 hy', slot_path H1 hy, slot_path H2 hy']
    exact this
  · intro a b c e hM
    exfalso
    obtain ⟨h0, h1, h2, -, -, -, ⟨hr, -⟩, -⟩ := hM
    obtain ⟨u, hu, huR⟩ := (slot_ok H1).enters y hy a b h0 h1 h2
    have huI : u ∈ unitInterval := ⟨h0.trans hu.1.le, hu.2.le.trans h2⟩
    obtain ⟨g, hg, hgu⟩ := (slot_ok H1).onE y hy _ (mem_image_of_mem _ huI) huR
    rw [N15_1.trace_part _ h0 h1.le h2] at hr
    have hz : ((slotFan (Mk L) d w s n).P y).run u ∈ (slotFan ∅ d w s n).lay ∩ onSphere Z.V' := ⟨⟨g, hg, hgu⟩, hr (mem_image_of_mem _ (Ioo_subset_Icc_self hu))⟩
    rw [P.l.all.lay] at hz
    obtain ⟨v, hv, -⟩ := hz
    exact hne ⟨v, hv.1, subset_closure hv.2.2⟩

theorem same_all (H : Facts d w Z A O G) (N : Marks d w Z G L) (hp : G s n) (hp' : G s' n') (h : key₀ d w Z A O (s, n) = key₀ d w Z A O (s', n')) :
    AllMatch (slotFan (Mk L) d w s n) (slotFan (Mk L) d w s' n') (tests w s n) (tests w s' n') Z.V' := by
  rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩
  exact same_match H N hp hp' h (slot_test (N.ok s n hp) j) (slot_test (N.ok s' n' hp') j') fun hs => H.tst s n s' n' j j' hp hp' hs

/-- The class of a caller. -/
def key (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (O : Fin m → Window) (L : List DirectedPortion)
    (x : ℕ × ℕ) : (Pic m × Option Sph) × Full L :=
  (key₀ d w Z A O x, slotFull (Mk L) d w x.1 x.2 L (onSphere Z.V') (pt '' closure (points Z.V)) Z.V)

/-- **Finitely many classes** (the proof of `P227.cls_finite`). -/
theorem key_finite (H : Facts d w Z A O G) (N : Marks d w Z G L) : (key d w Z A O L '' {x | G x.1 x.2}).Finite := by
  let I : Set (ℕ × ℕ) := {x | G x.1 x.2}
  have h0 : (key₀ d w Z A O '' I).Finite := by
    refine (H.base.finite.prod H.srcs).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, _, (H.slots _ _ hx).pres.1, rfl⟩, ⟨x, hx, rfl⟩⟩
  have h1 : ∀ c, (key d w Z A O L '' {x | x ∈ I ∧ key₀ d w Z A O x = c}).Finite := fun c => by
    let J := {x : ℕ × ℕ // x ∈ I ∧ key₀ d w Z A O x = c}
    have hL : Looks (fun i : J => slotFan (Mk L) d w i.1.1 i.1.2) (fun i : J => tests w i.1.1 i.1.2) L (onSphere Z.V₂) Z.V' :=
      ⟨fun i => N.one i.2.1, fun i j => same_two H i.2.1 j.2.1 (i.2.2.trans j.2.2.symm),
        image_mono (Z.s2.trans Z.s3), fun i j => same_all H N i.2.1 j.2.1 (i.2.2.trans j.2.2.symm)⟩
    have hf := hL.finite (P223.open_on _) (K₁ := pt '' closure (points Z.V₁)) (W' := onSphere Z.V₁) (K₂ := pt '' closure (points Z.V)) (Z.k1.image OnePoint.continuous_coe)
      (image_mono Z.c1) (P223.open_on _) (image_mono subset_closure) (Z.kV.image OnePoint.continuous_coe) (image_mono Z.c0) (V₀ := Z.V) (image_mono subset_closure)
      fun i : J => anchorRepresentative d w i.1.1 i.1.2
    refine (hf.image fun f => (c, f)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, Prod.ext hx.2.symm rfl⟩
  refine (h0.biUnion fun c _ => h1 c).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_iUnion₂.2 ⟨_, ⟨x, hx, rfl⟩, x, ⟨hx, rfl⟩, rfl⟩

theorem key_pair (H : Facts d w Z A O G) (N : Marks d w Z G L) (hp : G s n) (hp' : G s' n') (h : key d w Z A O L (s, n) = key d w Z A O L (s', n')) :
    SlotPair (Mk L) d w s n s' n' L (onSphere Z.V₂) Z.V' :=
  ⟨N.one hp, N.one hp', same_two H hp hp' (congrArg Prod.fst h), image_mono (Z.s2.trans Z.s3), same_all H N hp hp' (congrArg Prod.fst h), congrArg (fun c => c.2.1.1) h⟩

/-! ### The order of the visits -/

/-- The two routes visit the points of K in the same order. -/
def Same (d : DepthReader) (w : ComparisonSample) (K : Set ℂ) (s n j s' n' k : ℕ) : Prop :=
  ∀ x ∈ pt '' K, ∀ y ∈ pt '' K, Le (fanPortion d w s n (targetPoint w s n j)) x y ↔ Le (fanPortion d w s' n' (targetPoint w s' n' k)) x y

theorem read_le (N : Marks d w Z G L) (hp : G s n) (j : ℕ) {x y : Sph} (hx : x ∈ pt '' K) (hy : y ∈ pt '' K) :
    Le (fanPortion d w s n (targetPoint w s n j)) x y ↔ Ord (anchoredReadout (pt '' K) Z.V (callerRegion w s n) (callerChart w s n (targetPoint w s n j)) L
      (fanPortion d w s n (targetPoint w s n j))) x y := by
  have H := N.ok s n hp
  have ht := slot_test H j
  have hP := (slot_ok H).simple _ ht
  have hc := (N.cross s n hp (pt '' K, onSphere Z.V) (by simp [Wins.bands]) _ ht).band hP
  rw [slot_path H ht] at hP hc
  exact le_iff hP hc _ _ hx hy

variable (H : Facts d w Z A O G) (N : Marks d w Z G L) (hp : G s n) (hp' : G s' n') (h : key d w Z A O L (s, n) = key d w Z A O L (s', n'))
include H N hp hp' h

/-- Ways to one common target. -/
theorem same_inner {j k : ℕ} (e : targetPoint w s n j = targetPoint w s' n' k) (hV : targetPoint w s n j ∈ onSphere Z.V) : Same d w K s n j s' n' k := by
  have h1 := slot_test (N.ok s n hp) j
  have h2 : targetPoint w s n j ∈ (slotFan (Mk L) d w s' n').Y := e ▸ slot_test (N.ok s' n' hp') k
  have hm : YMatch (Mk L) d w s n s' n' Z.V' (targetPoint w s n j) := by
    have := same_all H N hp hp' (congrArg Prod.fst h) (targetPoint w s n j) ⟨j, rfl⟩ (targetPoint w s' n' k) ⟨k, rfl⟩
    rwa [← e] at this
  have T := (same_local (K := pt '' K) (U := U) (N.ok s n hp) (N.ok s' n' hp') (key_pair H N hp hp' h) (image_mono (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3)))) (image_mono (Z.c0.trans Z.s1))
    (image_mono subset_closure) (congrArg Prod.snd h) h1 h2 hm hV).1
  have T' := (ite_eq_left hV).symm.trans (T.trans (ite_eq_left hV))
  intro x hx y hy
  rw [read_le N hp j hx hy, read_le N hp' k hx hy, ← e]
  exact iff_of_eq (congrArg (fun l => Ord l x y) T')

/-- Ways to outer targets. -/
theorem same_outer {j : ℕ} (hV : targetPoint w s n j ∉ onSphere Z.V) : ∃ k, targetPoint w s' n' k ∉ onSphere Z.V ∧ Same d w K s n j s' n' k := by
  have T := same_exterior (K := pt '' K) (U := U) (N.ok s n hp) (N.ok s' n' hp') (key_pair H N hp hp' h) (key_pair H N hp' hp h.symm)
    (image_mono (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3)))) (congrArg Prod.snd h)
  obtain ⟨k, hk, e⟩ := T.subset ⟨j, hV, rfl⟩
  refine ⟨k, hk, fun x hx y hy => ?_⟩
  rw [read_le N hp j hx hy, read_le N hp' k hx hy]
  exact iff_of_eq (congrArg (fun l => Ord l x y) e)

end CriticalFK.P2077
#print axioms CriticalFK.P2077.key_finite
#print axioms CriticalFK.P2077.same_inner
#print axioms CriticalFK.P2077.same_outer
