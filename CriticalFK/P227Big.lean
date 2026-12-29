import CriticalFK.P227World
import CriticalFK.P227Pole

/-! P227: the windows, the marker list and the finite classes of the slots which are not small. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-- A chain of windows: K, the window V of the statement, the margin window V₁, the window V₂ of the bands, and the window V' of the
comparison, all with compact closures. -/
structure Wins (K : Set ℂ) (U : Window) where
  V : Window
  V₁ : Window
  V₂ : Window
  V₃ : Window
  V' : Window
  δ : ℝ
  pos : 0 < δ
  hK : IsCompact K
  k0 : K ⊆ points V
  c0 : closure (points V) ⊆ points V₁
  c1 : closure (points V₁) ⊆ points V₂
  c2 : closure (points V₂) ⊆ points V₃
  c3 : closure (points V₃) ⊆ points V'
  c4 : closure (points V') ⊆ points U
  comp : IsCompact (closure (points V'))
  nearK : ∀ x ∈ K, ∀ y, dist x y < δ → y ∈ points V
  nearV : ∀ x ∈ closure (points V), ∀ y, dist x y < δ → y ∈ points V₁

theorem exists_wins {K : Set ℂ} {U : Window} (hK : IsCompact K) (hU : K ⊆ points U) : Nonempty (Wins K U) := by
  have step : ∀ {C : Set ℂ}, IsCompact C → C ⊆ points U → ∃ V : Window, C ⊆ points V ∧ IsCompact (closure (points V)) ∧ closure (points V) ⊆ points U := fun hC h => by
    obtain ⟨B, hB, h1, h2⟩ := exists_compact_between hC U.isOpen h
    have e : closure (points (win B)) ⊆ B := closure_minimal interior_subset hB.isClosed
    exact ⟨win B, h1, hB.of_isClosed_subset isClosed_closure e, e.trans h2⟩
  obtain ⟨V, a1, a2, a3⟩ := step hK hU
  obtain ⟨V₁, b1, b2, b3⟩ := step a2 a3
  obtain ⟨V₂, c1, c2, c3⟩ := step b2 b3
  obtain ⟨V₃, d1, d2, d3⟩ := step c2 c3
  obtain ⟨V', e1, e2, e3⟩ := step d2 d3
  have near : ∀ {C : Set ℂ} {W : Window}, IsCompact C → C ⊆ points W → ∃ δ > 0, ∀ x ∈ C, ∀ y, dist x y < δ → y ∈ points W := fun {C W} hC h => by
    obtain ⟨δ, h1, h2⟩ := hC.exists_thickening_subset_open (show IsOpen (points W) from W.isOpen) h
    exact ⟨δ, h1, fun x hx y hy => h2 (Metric.mem_thickening_iff.2 ⟨x, hx, by rwa [dist_comm]⟩)⟩
  obtain ⟨δ₁, h1, h2⟩ := near hK a1
  obtain ⟨δ₂, h3, h4⟩ := near a2 b1
  exact ⟨⟨V, V₁, V₂, V₃, V', min δ₁ δ₂, lt_min h1 h3, hK, a1, b1, c1, d1, e1, e3, e2, fun x hx y hy => h2 x hx y (hy.trans_le (min_le_left _ _)),
    fun x hx y hy => h4 x hx y (hy.trans_le (min_le_right _ _))⟩⟩

variable {K : Set ℂ} {U : Window}

theorem closure_on {V : Window} (h : IsCompact (closure (points V))) : closure (onSphere V) = pt '' closure (points V) :=
  Subset.antisymm (closure_minimal (image_mono subset_closure) (h.image OnePoint.continuous_coe).isClosed) (image_closure_subset_closure_image OnePoint.continuous_coe)

namespace Wins
variable (Z : Wins K U)
theorem s0 : points Z.V ⊆ points Z.V₁ := subset_closure.trans Z.c0
theorem s1 : points Z.V₁ ⊆ points Z.V₂ := subset_closure.trans Z.c1
theorem s2 : points Z.V₂ ⊆ points Z.V₃ := subset_closure.trans Z.c2
theorem s3 : points Z.V₃ ⊆ points Z.V' := subset_closure.trans Z.c3
theorem s4 : points Z.V' ⊆ points U := subset_closure.trans Z.c4
theorem k3 : IsCompact (closure (points Z.V₃)) := Z.comp.of_isClosed_subset isClosed_closure (closure_mono Z.s3)
theorem k2 : IsCompact (closure (points Z.V₂)) := Z.k3.of_isClosed_subset isClosed_closure (closure_mono Z.s2)
theorem k1 : IsCompact (closure (points Z.V₁)) := Z.k2.of_isClosed_subset isClosed_closure (closure_mono Z.s1)
theorem kV : IsCompact (closure (points Z.V)) := Z.k1.of_isClosed_subset isClosed_closure (closure_mono Z.s0)
theorem le' : Z.V' ≤ U := Z.s4
/-- The three pairs of buffers. -/
def bands : List (Set Sph × Set Sph) := [(pt '' closure (points Z.V₂), onSphere Z.V₃), (pt '' closure (points Z.V), onSphere Z.V₁), (pt '' K, onSphere Z.V)]

theorem bands_ok : ∀ b ∈ Z.bands, IsClosed b.1 ∧ IsOpen b.2 ∧ b.1 ⊆ b.2 ∧ closure b.2 ⊆ onSphere Z.V' := by
  have cl : ∀ {S : Set ℂ}, IsCompact S → IsClosed (pt '' S) := fun h => (h.image OnePoint.continuous_coe).isClosed
  intro b hb
  simp only [bands, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨cl Z.k2, P223.open_on _, image_mono Z.c2, by rw [closure_on Z.k3]; exact image_mono Z.c3⟩
  · exact ⟨cl Z.kV, P223.open_on _, image_mono Z.c0, by rw [closure_on Z.k1]; exact image_mono (Z.c1.trans (Z.s2.trans Z.s3))⟩
  · exact ⟨cl Z.hK, P223.open_on _, image_mono Z.k0, by rw [closure_on Z.kV]; exact image_mono (Z.c0.trans (Z.s1.trans (Z.s2.trans Z.s3)))⟩
end Wins

/-- All facts of one sample. -/
structure World (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (O : Fin m → Window) : Prop where
  base : Base d w.1 U A O
  slots : ∀ s n, Present d w.1 s n → Slot d w s n
  samp : Sampled d w Z.V'
  sampU : Sampled d w U
  cpl : Cpl d w Z.V' U
  field : ∀ s n r m, Present d w.1 s n → Present d w.1 r m → InternalCaller (slotCaller d w.1 s n) (points U) →
    SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 r m) → P231.SameField (slotCaller d w.1 s n) (slotCaller d w.1 r m)
  len : ∀ s n s' n', Present d w.1 s n → Present d w.1 s' n' → SameDom d w.1 s n s' n' Z.V' → SameLen w.1 s n s' n' Z.V'
  pole : ∀ s n, Present d w.1 s n → ∀ k, pole ∉ ((slotFan ∅ d w s n).P (targetPoint w s n k)).trace
  ext : ∀ s n, Present d w.1 s n → ∀ (U' : Window) (anchors : List DirectedPortion), (∀ a ∈ anchors, markerPoint a ∈ callerRegion w s n) →
    ∀ᵐ y ∂((w.1.quantum s n).disk.2.2 : Measure ℂ).map (w.1.quantum s n).embed, y ∉ onSphere Z.V →
      anchoredReadout (pt '' K) Z.V (callerRegion w s n) (callerChart w s n y) anchors (fanPortion d w s n y) ∈ (targetReadout d w s n (pt '' K) Z.V U' anchors).exteriorPortions

abbrev Mk (L : List DirectedPortion) : Set Sph := {z | ∃ a ∈ L, z = markerPoint a}

variable {d : DepthReader} {w : ComparisonSample} {Z : Wins K U} {m : ℕ} {A : Balls (closure (points Z.V')) U Z.δ m} {O : Fin m → Window}

/-- The list of markers with all its facts. -/
structure Marks (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (L : List DirectedPortion) : Prop where
  arc : ∀ a ∈ L, a.Simple ∧ a.trace ⊆ onSphere Z.V'
  ok : ∀ s n, Present d w.1 s n → SlotOK (Mk L) d w s n
  fin : ∀ s n, Present d w.1 s n → ∀ a ∈ L, ∀ j, a.finish ∈ ((slotFan ∅ d w s n).P (targetPoint w s n j)).trace → a.finish ∈ callerRegion w s n
  clean : ∀ s n, Present d w.1 s n → A.Big (slotCaller d w.1 s n) → Clean d w L s n
  cross : ∀ s n, Present d w.1 s n → A.Big (slotCaller d w.1 s n) → ∀ b ∈ Z.bands, ∀ y ∈ (slotFan (Mk L) d w s n).Y, Cross L b.1 b.2 ((slotFan (Mk L) d w s n).P y)

theorem World.marks (H : World d w Z A O) : ∃ L, Marks d w Z A L := by
  obtain ⟨L, h1, h2, h4, h3⟩ := exists_markers H.base H.slots subset_closure Z.bands Z.bands_ok
  exact ⟨L, h1, h2, h4, fun s n hp hb => (h3 s n hp hb).1, fun s n hp hb => (h3 s n hp hb).2⟩

variable {L : List DirectedPortion} {s n s' n' : ℕ}

theorem Marks.one (N : Marks d w Z A L) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) :
    One (slotFan (Mk L) d w s n) (tests w s n) L (onSphere Z.V₂) (onSphere Z.V') := by
  have H := N.ok s n hp
  refine ⟨slot_ok H, tests_sub H, slot_follow H, (N.clean s n hp hb).clean, fun y hy => ?_⟩
  exact ((N.cross s n hp hb _ (List.mem_cons_self ..) y hy).sub (image_mono subset_closure) (image_mono Z.s3)).band ((slot_ok H).simple y hy)

/-- The first part of the class of a slot. -/
def cls₀ (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (O : Fin m → Window) (x : ℕ × ℕ) : Pic m × Prop :=
  (A.pic O (slotCaller d w.1 x.1 x.2), sourcePoint w x.1 x.2 ∈ onSphere Z.V')

theorem same_pic (H : World d w Z A O) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) (hp' : Present d w.1 s' n') (hb' : A.Big (slotCaller d w.1 s' n'))
    (h : cls₀ d w Z A O (s, n) = cls₀ d w Z A O (s', n')) : SamePic A O d w s n s' n' := ⟨H.slots s n hp, H.slots s' n' hp', hb, hb', congrArg Prod.fst h⟩

theorem same_two (H : World d w Z A O) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) (hp' : Present d w.1 s' n') (hb' : A.Big (slotCaller d w.1 s' n'))
    (h : cls₀ d w Z A O (s, n) = cls₀ d w Z A O (s', n')) : Two (slotFan (Mk L) d w s n) (slotFan (Mk L) d w s' n') L (onSphere Z.V') := by
  have P := same_pic H hp hb hp' hb' h
  have hs : (sourcePoint w s n ∈ onSphere Z.V') = (sourcePoint w s' n' ∈ onSphere Z.V') := congrArg Prod.snd h
  refine P.two H.base subset_closure L ?_
  show sourcePoint w s n = sourcePoint w s' n' ∨ (sourcePoint w s n ∉ onSphere Z.V' ∧ sourcePoint w s' n' ∉ onSphere Z.V')
  by_cases hx : sourcePoint w s n ∈ onSphere Z.V'
  · refine Or.inl (H.cpl.near s n s' n' hp hp' (P.dom H.base subset_closure).1 ?_ hx (hs ▸ hx))
    have hk : (slotCaller d w.1 s n).kind = (slotCaller d w.1 s' n').kind := congrArg (fun x : Pic m => x.2.2.1) P.pic
    rw [hk]
  · exact Or.inr ⟨hx, fun hh => hx (hs ▸ hh)⟩

/-- P6.13 for two paths of slots with one picture. -/
theorem same_match (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) (hp' : Present d w.1 s' n') (hb' : A.Big (slotCaller d w.1 s' n'))
    (h : cls₀ d w Z A O (s, n) = cls₀ d w Z A O (s', n')) {y y' : Sph} (hy : y ∈ (slotFan (Mk L) d w s n).Y) (hy' : y' ∈ (slotFan (Mk L) d w s' n').Y)
    (hm : Sm d w Z.V' s n s' n' → Mt d w Z.V' s n s' n' y y') :
    Matches (slotFan (Mk L) d w s n).R (slotFan (Mk L) d w s' n').R Z.V' ((slotFan (Mk L) d w s n).chart y) ((slotFan (Mk L) d w s' n').chart y')
      ((slotFan (Mk L) d w s n).P y) ((slotFan (Mk L) d w s' n').P y') := by
  have P := same_pic H hp hb hp' hb' h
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

theorem same_all (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) (hp' : Present d w.1 s' n') (hb' : A.Big (slotCaller d w.1 s' n'))
    (h : cls₀ d w Z A O (s, n) = cls₀ d w Z A O (s', n')) : AllMatch (slotFan (Mk L) d w s n) (slotFan (Mk L) d w s' n') (tests w s n) (tests w s' n') Z.V' := by
  rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩
  exact same_match H N hp hb hp' hb' h (slot_test (N.ok s n hp) j) (slot_test (N.ok s' n' hp') j') fun hs => H.samp.tst s n s' n' j j' hp hp' hs

/-- The class of a slot. -/
def cls (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (O : Fin m → Window) (L : List DirectedPortion)
    (x : ℕ × ℕ) : (Pic m × Prop) × Full L :=
  (cls₀ d w Z A O x, slotFull (Mk L) d w x.1 x.2 L (onSphere Z.V') (pt '' closure (points Z.V)) Z.V)

/-- **Finitely many classes.** -/
theorem cls_finite (H : World d w Z A O) (N : Marks d w Z A L) :
    (cls d w Z A O L '' {x | Present d w.1 x.1 x.2 ∧ A.Big (slotCaller d w.1 x.1 x.2)}).Finite := by
  let I : Set (ℕ × ℕ) := {x | Present d w.1 x.1 x.2 ∧ A.Big (slotCaller d w.1 x.1 x.2)}
  have h0 : (cls₀ d w Z A O '' I).Finite := by
    refine (H.base.finite.prod (finite_univ (α := Prop))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, _, hx.1.1, rfl⟩, mem_univ _⟩
  have h1 : ∀ c, (cls d w Z A O L '' {x | x ∈ I ∧ cls₀ d w Z A O x = c}).Finite := fun c => by
    let J := {x : ℕ × ℕ // x ∈ I ∧ cls₀ d w Z A O x = c}
    have hL : Looks (fun i : J => slotFan (Mk L) d w i.1.1 i.1.2) (fun i : J => tests w i.1.1 i.1.2) L (onSphere Z.V₂) Z.V' :=
      ⟨fun i => N.one i.2.1.1 i.2.1.2, fun i j => same_two H i.2.1.1 i.2.1.2 j.2.1.1 j.2.1.2 (i.2.2.trans j.2.2.symm),
        image_mono (Z.s2.trans Z.s3), fun i j => same_all H N i.2.1.1 i.2.1.2 j.2.1.1 j.2.1.2 (i.2.2.trans j.2.2.symm)⟩
    have hf := hL.finite (P223.open_on _) (K₁ := pt '' closure (points Z.V₁)) (W' := onSphere Z.V₁) (K₂ := pt '' closure (points Z.V)) (Z.k1.image OnePoint.continuous_coe)
      (image_mono Z.c1) (P223.open_on _) (image_mono subset_closure) (Z.kV.image OnePoint.continuous_coe) (image_mono Z.c0) (V₀ := Z.V) (image_mono subset_closure)
      fun i : J => anchorRepresentative d w i.1.1 i.1.2
    refine (hf.image fun f => (c, f)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, Prod.ext hx.2.symm rfl⟩
  refine (h0.biUnion fun c _ => h1 c).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_iUnion₂.2 ⟨_, ⟨x, hx, rfl⟩, x, ⟨hx, rfl⟩, rfl⟩

/-- Two slots of one class. -/
theorem cls_pair (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) (hp' : Present d w.1 s' n') (hb' : A.Big (slotCaller d w.1 s' n'))
    (h : cls d w Z A O L (s, n) = cls d w Z A O L (s', n')) : SlotPair (Mk L) d w s n s' n' L (onSphere Z.V₂) Z.V' :=
  ⟨N.one hp hb, N.one hp' hb', same_two H hp hb hp' hb' (congrArg Prod.fst h), image_mono (Z.s2.trans Z.s3), same_all H N hp hb hp' hb' (congrArg Prod.fst h),
    congrArg (fun c => c.2.1.1) h⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.exists_wins
#print axioms CriticalFK.P227.World.marks
#print axioms CriticalFK.P227.cls_finite
#print axioms CriticalFK.P227.cls_pair
