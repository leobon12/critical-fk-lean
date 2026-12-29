import CriticalFK.P227Complete
import CriticalFK.P227Glue

/-! P227: slots of one class agree; the coupling clause; the finite list of interval records. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

variable {K : Set ℂ} {U : Window} {d : DepthReader} {w : ComparisonSample} {Z : Wins K U} {m : ℕ} {A : Balls (closure (points Z.V')) U Z.δ m} {O : Fin m → Window}
  {L : List DirectedPortion} {s n s' n' : ℕ}

/-- A crossing caller is not small. -/
theorem crossing_big (h : crossingRelevant d w s n K Z.V₁) : A.Big (slotCaller d w.1 s n) := by
  by_contra hb
  have T := tiny_of (Z := Z) hb
  obtain ⟨-, -, ⟨x, hx, hxK⟩, h2⟩ := h
  exact h2 fun y hy => Z.s0 (Z.nearK x hxK y (T.near x (subset_closure hx) y hy))

theorem margin : Margin Z.V Z.V₁ U := ⟨Z.c0, Z.c1.trans (Z.s2.trans (Z.s3.trans Z.s4))⟩

theorem locally_coupled (H : World d w Z A O) : LocallyCoupledEndpoints d w K Z.V U := by
  constructor
  · have hf : ((fun x : ℕ × ℕ => sourcePoint w x.1 x.2) '' {x | (Present d w.1 x.1 x.2 ∧ A.Big (slotCaller d w.1 x.1 x.2)) ∧ sourcePoint w x.1 x.2 ∈ onSphere Z.V}).Finite := by
      refine finite_of_key (k := cls₀ d w Z A O) ?_ ?_
      · refine (H.base.finite.prod (finite_univ (α := Prop))).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨⟨x.1, _, hx.1.1.1, rfl⟩, mem_univ _⟩
      · rintro ⟨s, n⟩ ⟨⟨hp, hb⟩, hx⟩ ⟨s', n'⟩ ⟨⟨hp', hb'⟩, hx'⟩ h
        have P := same_pic H hp hb hp' hb' h
        refine H.cpl.near s n s' n' hp hp' (P.dom H.base subset_closure).1 ?_ (image_mono (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3))) hx) (image_mono (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3))) hx')
        have hk : (slotCaller d w.1 s n).kind = (slotCaller d w.1 s' n').kind := congrArg (fun x : Pic m => x.2.2.1) P.pic
        rw [hk]
    exact ⟨Z.V₁, margin, hf.toFinset, fun s n hp hc hx => hf.mem_toFinset.2 ⟨(s, n), ⟨⟨hp, crossing_big ⟨hp, hc⟩⟩, hx⟩, rfl⟩⟩
  · intro s n t m hp hp' hi hs
    obtain ⟨h1, h2⟩ := H.cpl.same s n t m hp hp' hi hs
    exact ⟨h1, congrArg range (funext h2)⟩

theorem twin_of (H : World d w Z A O) (hp : Present d w.1 s n) (hp' : Present d w.1 s' n') (hi : InternalCaller (slotCaller d w.1 s n) (points U))
    (hs : SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 s' n')) : Twin d w U s n s' n' :=
  ⟨H.slots s n hp, H.slots s' n' hp', hi, hs, H.field s n s' n' hp hp' hi hs, (H.cpl.same s n s' n' hp hp' hi hs).1, (H.cpl.same s n s' n' hp hp' hi hs).2⟩

/-- The slots of one class. -/
def ofCls (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (O : Fin m → Window) (L : List DirectedPortion)
    (c : (Pic m × Prop) × Full L) : Set (ℕ × ℕ) := {x | (Present d w.1 x.1 x.2 ∧ A.Big (slotCaller d w.1 x.1 x.2)) ∧ cls d w Z A O L x = c}

abbrev rd (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) (L : List DirectedPortion) (x : ℕ × ℕ) : TargetSystem Sph := targetReadout d w x.1 x.2 (pt '' K) Z.V Z.V₁ L

/-- Almost every target of one slot is good for the other, and P6.13 holds there. -/
theorem ae_match (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) (hp' : Present d w.1 s' n') (hb' : A.Big (slotCaller d w.1 s' n'))
    (h : cls₀ d w Z A O (s, n) = cls₀ d w Z A O (s', n')) :
    ∀ᵐ y ∂localBoundaryMeasure w s n Z.V, y ∈ (slotFan (Mk L) d w s n).Y ∧ y ∈ (slotFan (Mk L) d w s' n').Y ∧ y ∈ onSphere Z.V ∧ YMatch (Mk L) d w s n s' n' Z.V' y := by
  have P := same_pic H hp hb hp' hb' h
  have hD := (P.dom H.base subset_closure).1
  have N1 := N.ok s n hp
  have N2 := N.ok s' n' hp'
  have hVV : onSphere Z.V ⊆ onSphere Z.V' := image_mono (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3)))
  have e1 : ∀ᵐ y ∂((w.1.quantum s n).disk.2.2 : Measure ℂ).map (w.1.quantum s n).embed, y ∈ onSphere Z.V' → y ∈ (slotFan (Mk L) d w s' n').Y := by
    refine ae_map_chart (QuantumChart.continuous_embed _) N1.valid.2.1 (rim_in_disk N1.rim) ?_
    refine len_transfer N2.valid.2.1 N2.rim (H.len s n s' n' hp hp' hD) (R := fun y => y ∈ (slotFan (Mk L) d w s' n').Y) ?_
    exact ae_of_ae_map (QuantumChart.continuous_embed _).measurable.aemeasurable (own N2)
  have e2 : ∀ᵐ y ∂((w.1.quantum s n).disk.2.2 : Measure ℂ).map (w.1.quantum s n).embed, y ∈ onSphere Z.V' → Sm d w Z.V' s n s' n' → Mt d w Z.V' s n s' n' y y := by
    by_cases hs : Sm d w Z.V' s n s' n'
    · filter_upwards [H.samp.ext s n s' n' hp hp' hD hs] with y hy h1 _ using (hy h1).1
    · exact ae_of_all _ fun y _ h => absurd h hs
  unfold localBoundaryMeasure
  filter_upwards [ae_restrict_of_ae (own N1), ae_restrict_of_ae e1, ae_restrict_of_ae e2, ae_restrict_mem (P223.open_on Z.V).measurableSet] with y h1 h2 h3 h4
  exact ⟨h1, h2 (hVV h4), h4, same_match H N hp hb hp' hb' h h1 (h2 (hVV h4)) fun hs => h3 (hVV h4) hs⟩

section pair
variable (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) (hp' : Present d w.1 s' n') (hb' : A.Big (slotCaller d w.1 s' n'))
  (h : cls d w Z A O L (s, n) = cls d w Z A O L (s', n'))
include H N hp hb hp' hb' h

omit H N hp hb hp' hb' in
theorem cls_full : slotFull (Mk L) d w s n L (onSphere Z.V') (pt '' closure (points Z.V)) Z.V = slotFull (Mk L) d w s' n' L (onSphere Z.V') (pt '' closure (points Z.V)) Z.V := congrArg Prod.snd h

theorem three_of {y : Sph} (hy : y ∈ (slotFan (Mk L) d w s n).Y) (hy' : y ∈ (slotFan (Mk L) d w s' n').Y) (hm : YMatch (Mk L) d w s n s' n' Z.V' y) (hV : y ∈ onSphere Z.V) :
    Three (rd d w Z L (s, n)) (rd d w Z L (s', n')) y :=
  same_local (N.ok s n hp) (N.ok s' n' hp') (cls_pair H N hp hb hp' hb' h) (image_mono (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3)))) (image_mono (Z.c0.trans Z.s1)) (image_mono subset_closure)
    (cls_full h) hy hy' hm hV

theorem joint_of {y z : Sph} (hy : y ∈ (slotFan (Mk L) d w s n).Y) (hy' : y ∈ (slotFan (Mk L) d w s' n').Y) (hm : YMatch (Mk L) d w s n s' n' Z.V' y)
    (hz : z ∈ (slotFan (Mk L) d w s n).Y) (hz' : z ∈ (slotFan (Mk L) d w s' n').Y) (hmz : YMatch (Mk L) d w s n s' n' Z.V' z) :
    (rd d w Z L (s, n)).commonPrefix y z = (rd d w Z L (s', n')).commonPrefix y z :=
  same_joint (N.ok s n hp) (N.ok s' n' hp') (cls_pair H N hp hb hp' hb' h) (image_mono (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3)))) (image_mono (Z.k0.trans (Z.s0.trans Z.s1)))
    (image_mono (Z.c0.trans Z.s1)) (image_mono subset_closure) (cls_full h) hy hy' hm hz hz' hmz

theorem order_of {y : Sph} (hy : y ∈ (slotFan (Mk L) d w s n).Y) (hy' : y ∈ (slotFan (Mk L) d w s' n').Y) :
    (jointIntervalRecord d w s n (pt '' K) Z.V U L []).anchorOrder y = (jointIntervalRecord d w s' n' (pt '' K) Z.V U L []).anchorOrder y :=
  same_order (N.ok s n hp) (N.ok s' n' hp') (cls_pair H N hp hb hp' hb' h) (image_mono (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3))))
    (image_mono (Z.c0.trans Z.s1)) (image_mono subset_closure) (cls_full h) hy hy'

theorem prefix_of (V₀ : Window) : (targetReadout d w s n (pt '' K) Z.V V₀ L).anchorPrefix = (targetReadout d w s' n' (pt '' K) Z.V V₀ L).anchorPrefix :=
  same_prefix (N.ok s n hp) (N.ok s' n' hp') (cls_pair H N hp hb hp' hb' h) (image_mono (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3)))) (image_mono (Z.k0.trans (Z.s0.trans Z.s1))) (cls_full h)

theorem exterior_of (V₀ : Window) : (targetReadout d w s n (pt '' K) Z.V V₀ L).exteriorPortions = (targetReadout d w s' n' (pt '' K) Z.V V₀ L).exteriorPortions :=
  same_exterior (N.ok s n hp) (N.ok s' n' hp') (cls_pair H N hp hb hp' hb' h) (cls_pair H N hp' hb' hp hb h.symm) (image_mono (Z.s0.trans (Z.s1.trans (Z.s2.trans Z.s3)))) (cls_full h)

theorem test_match {k k' : ℕ} (e : targetPoint w s n k = targetPoint w s' n' k') : YMatch (Mk L) d w s n s' n' Z.V' (targetPoint w s n k) := by
  have := same_all H N hp hb hp' hb' (congrArg Prod.fst h) (targetPoint w s n k) ⟨k, rfl⟩ (targetPoint w s' n' k') ⟨k', rfl⟩
  rwa [← e] at this
end pair

/-- At a test of both slots the readings agree. -/
theorem agree_test (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) (hp' : Present d w.1 s' n')
    (hb' : A.Big (slotCaller d w.1 s' n')) (h : cls d w Z A O L (s, n) = cls d w Z A O L (s', n')) {k k' : ℕ} (e : targetPoint w s' n' k' = targetPoint w s n k) :
    Three (rd d w Z L (s, n)) (rd d w Z L (s', n')) (targetPoint w s n k) := by
  have h1 := slot_test (N.ok s n hp) k
  have h2 : targetPoint w s n k ∈ (slotFan (Mk L) d w s' n').Y := e ▸ slot_test (N.ok s' n' hp') k'
  by_cases hV : targetPoint w s n k ∈ onSphere Z.V
  · exact three_of H N hp hb hp' hb' h h1 h2 (test_match H N hp hb hp' hb' h e.symm) hV
  rcases H.cpl.apart s n s' n' hp hp' ⟨k, k', e.symm⟩ with hh | ⟨hi, hs⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh; exact ⟨rfl, rfl, rfl⟩
  have T := twin_of H hp hp' hi hs
  have hf := T.tests H.sampU H.pole k
  rw [← T.tgt k] at hf
  have e1 : (rd d w Z L (s, n)).portions (targetPoint w s n k) = (rd d w Z L (s', n')).portions (targetPoint w s n k) :=
    (ite_eq_right hV).trans (ite_eq_right hV).symm
  refine ⟨e1, congrArg (List.map fun _ => 0) e1, ?_⟩
  funext i j
  refine decide_eq_decide.2 (exists_congr fun a => exists_congr fun b => ?_)
  rw [hf]

theorem agree_test2 (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) (hp' : Present d w.1 s' n')
    (hb' : A.Big (slotCaller d w.1 s' n')) (h : cls d w Z A O L (s, n) = cls d w Z A O L (s', n')) {k k' l l' : ℕ} (e : targetPoint w s' n' k' = targetPoint w s n k)
    (e' : targetPoint w s' n' l' = targetPoint w s n l) :
    (rd d w Z L (s, n)).commonPrefix (targetPoint w s n k) (targetPoint w s n l) = (rd d w Z L (s', n')).commonPrefix (targetPoint w s n k) (targetPoint w s n l) := by
  have h2 : targetPoint w s n k ∈ (slotFan (Mk L) d w s' n').Y := e ▸ slot_test (N.ok s' n' hp') k'
  have h3 : targetPoint w s n l ∈ (slotFan (Mk L) d w s' n').Y := e' ▸ slot_test (N.ok s' n' hp') l'
  exact joint_of H N hp hb hp' hb' h (slot_test (N.ok s n hp) k) h2 (test_match H N hp hb hp' hb' h e.symm)
    (slot_test (N.ok s n hp) l) h3 (test_match H N hp hb hp' hb' h e'.symm)

theorem agree_ae (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) :
    ∀ᵐ y ∂localBoundaryMeasure w s n Z.V, ∀ x' : ℕ × ℕ, x' ∈ ofCls d w Z A O L (cls d w Z A O L (s, n)) →
        y ∈ (slotFan (Mk L) d w s n).Y ∧ y ∈ (slotFan (Mk L) d w x'.1 x'.2).Y ∧ y ∈ onSphere Z.V ∧ YMatch (Mk L) d w s n x'.1 x'.2 Z.V' y := by
  refine ae_all_iff.2 fun x' => ?_
  by_cases hx : x' ∈ ofCls d w Z A O L (cls d w Z A O L (s, n))
  · filter_upwards [ae_match H N hp hb hx.1.1 hx.1.2 (congrArg Prod.fst hx.2.symm)] with y hy _ using hy
  · exact ae_of_all _ fun y hh => absurd hh hx

/-- **The readings of one class agree.** -/
theorem cls_agree (H : World d w Z A O) (N : Marks d w Z A L) (c : (Pic m × Prop) × Full L) :
    Agreeing (ofCls d w Z A O L c) (rd d w Z L) (fun x => targetPoint w x.1 x.2) (fun x => localBoundaryMeasure w x.1 x.2 Z.V) := by
  constructor
  · rintro x hx x' hx' _ ⟨k, rfl⟩ ⟨k', e⟩
    exact agree_test H N hx.1.1 hx.1.2 hx'.1.1 hx'.1.2 (hx.2.trans hx'.2.symm) e
  · rintro x hx x' hx' _ _ ⟨k, rfl⟩ ⟨l, rfl⟩ ⟨k', e⟩ ⟨l', e'⟩
    exact agree_test2 H N hx.1.1 hx.1.2 hx'.1.1 hx'.1.2 (hx.2.trans hx'.2.symm) e e'
  · rintro x ⟨hx, rfl⟩
    filter_upwards [agree_ae H N hx.1 hx.2] with y hy x' hx'
    have a := hy x' hx'
    exact three_of H N hx.1 hx.2 hx'.1.1 hx'.1.2 hx'.2.symm a.1 a.2.1 a.2.2.2 a.2.2.1
  · rintro x ⟨hx, rfl⟩
    have key := agree_ae H N hx.1 hx.2
    filter_upwards [key] with y hy
    filter_upwards [key] with z hz x' hx'
    have a := hy x' hx'
    have b := hz x' hx'
    exact joint_of H N hx.1 hx.2 hx'.1.1 hx'.1.2 hx'.2.symm a.1 a.2.1 a.2.2.2 b.1 b.2.1 b.2.2.2
  · intro x hx x' hx'
    exact exterior_of H N hx.1.1 hx.1.2 hx'.1.1 hx'.1.2 (hx.2.trans hx'.2.symm) _
  · intro x hx x' hx'
    exact prefix_of H N hx.1.1 hx.1.2 hx'.1.1 hx'.1.2 (hx.2.trans hx'.2.symm) _

/-- The system of a class. -/
def sysOf (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (O : Fin m → Window) (L : List DirectedPortion)
    (c : (Pic m × Prop) × Full L) : TargetSystem Sph :=
  glue (ofCls d w Z A O L c) (rd d w Z L) (fun x => targetPoint w x.1 x.2) (if h : (ofCls d w Z A O L c).Nonempty then h.choose else (0, 0))

theorem sys_of {c : (Pic m × Prop) × Full L} (H : World d w Z A O) (N : Marks d w Z A L) {x : ℕ × ℕ} (hx : x ∈ ofCls d w Z A O L c) :
    SameTargetSystem (localBoundaryMeasure w x.1 x.2 Z.V) (targetPoint w x.1 x.2) (rd d w Z L x) (sysOf d w Z A O L c) := by
  have hne : (ofCls d w Z A O L c).Nonempty := ⟨_, hx⟩
  have h := glue_same (cls_agree H N c) hne.choose_spec hx
  unfold sysOf
  rw [dite_eq_left hne]
  exact h

theorem sys_same (H : World d w Z A O) (N : Marks d w Z A L) (hp : Present d w.1 s n) (hb : A.Big (slotCaller d w.1 s n)) :
    SameTargetSystem (localBoundaryMeasure w s n Z.V) (targetPoint w s n) (targetReadout d w s n (pt '' K) Z.V Z.V₁ L) (sysOf d w Z A O L (cls d w Z A O L (s, n))) :=
  sys_of (x := (s, n)) H N ⟨⟨hp, hb⟩, rfl⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.locally_coupled
#print axioms CriticalFK.P227.sys_same
