import CriticalFK.P227Codes
import CriticalFK.P227ExteriorAe
import CriticalFK.S11StatementsTargets

/-! P227: the readings of the experiment for one slot, in terms of its fan on the sphere. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {M : Set Sph} {d : DepthReader} {w : ComparisonSample} {s n : ℕ}

theorem dec_true {p : Prop} {i : Decidable p} (h : @decide p i = true) : p := of_decide_eq_true h

/-- The facts of one slot which hold for almost every sample. -/
structure SlotOK (M : Set Sph) (d : DepthReader) (w : ComparisonSample) (s n : ℕ) : Prop where
  valid : ValidQuantumChart d w.1 s n
  disc : SlotDisc (w.2 s n) (field0 d w.1 s n)
  rim : P228.CircleGood (rim (w.1.quantum s n))
  most : ∀ᵐ y ∂P227.rim (w.1.quantum s n), y ∈ GoodT (w.2 s n) (field0 d w.1 s n) ∧ (w.1.quantum s n).sphereMap (pt y) ∉ M
  off : ∀ j, targetPoint w s n j ∉ M

/-- The fan without the targets of M. -/
def SFan.less (S : SFan) (M : Set Sph) : SFan := { S with Y := S.Y \ M }

theorem SFan.Ok.less {S : SFan} (h : S.Ok) (M : Set Sph) : (S.less M).Ok where
  isOpen := h.isOpen
  simple := fun y hy => h.simple y hy.1
  start := fun y hy => h.start y hy.1
  finish := fun y hy => h.finish y hy.1
  inside := fun y hy => h.inside y hy.1
  source := h.source
  target := fun y hy => h.target y hy.1
  enters := fun y hy => h.enters y hy.1
  meet := fun y hy y' hy' => h.meet y hy.1 y' hy'.1
  off := fun y hy y' hy' => h.off y hy.1 y' hy'.1
  pre := fun y hy y' hy' => h.pre y hy.1 y' hy'.1
  cross := h.cross
  onE := fun y hy => h.onE y hy.1
  runs := fun y hy => h.runs y hy.1
  offE := fun y hy => h.offE y hy.1
  conn := h.conn
  acc := fun y hy => h.acc y hy.1
  sign := fun y hy => h.sign y hy.1
  zero := h.zero
  turn := h.turn
  place := h.place
  arcs := h.arcs
  charted := h.charted
  gap := fun y hy τ hτ hu => by
    obtain ⟨l, r, a, b, c, d, e⟩ := h.gap y hy.1 τ hτ hu
    exact ⟨l, r, a, b, c, fun y' hy' => d y' hy'.1, e⟩

def slotFan (M : Set Sph) (d : DepthReader) (w : ComparisonSample) (s n : ℕ) : SFan :=
  (mkFan (w.1.quantum s n).sphereMap (w.2 s n) (field0 d w.1 s n) (w.1.quantum s n).inverse).less M

def tests (w : ComparisonSample) (s n : ℕ) : Set Sph := range (targetPoint w s n)

theorem slot_back (H : SlotOK M d w s n) (y : ℂ) (hy : ‖y‖ = 1) : (w.1.quantum s n).inverse ((w.1.quantum s n).sphereMap (pt y)) = y :=
  inverse_embed H.valid.2.1 hy

theorem slot_ok (H : SlotOK M d w s n) : (slotFan M d w s n).Ok := (fan_ok (callerMap H.valid) H.disc (slot_back H)).less M

theorem slot_region : (slotFan M d w s n).R = callerRegion w s n := (callerRegion_eq w s n).symm

theorem good_ends (H : SlotOK M d w s n) {y : ℂ} (hy : y ∈ GoodT (w.2 s n) (field0 d w.1 s n)) : Ends ((w.2 s n).1, y) := by
  have q := path_facts H.disc hy
  exact ⟨H.disc.dense.1.1, q.2.2.2.2.1, q.2.2.2.2.2.1⟩

theorem slot_path (H : SlotOK M d w s n) {y : Sph} (hy : y ∈ (slotFan M d w s n).Y) : (slotFan M d w s n).P y = fanPortion d w s n y := by
  obtain ⟨⟨z, hz, rfl⟩, -⟩ := hy
  have h1 : (slotFan M d w s n).P ((w.1.quantum s n).sphereMap (pt z)) = (pathTo (w.2 s n) (field0 d w.1 s n) z).map (w.1.quantum s n).sphereMap :=
    fan_path (callerMap H.valid) H.disc (slot_back H) hz
  exact h1.trans (branchForTarget_eq H.valid (good_ends H hz)).symm

theorem slot_chart (H : SlotOK M d w s n) {y : Sph} (hy : y ∈ (slotFan M d w s n).Y) : (slotFan M d w s n).chart y = callerChart w s n y := by
  obtain ⟨⟨z, hz, rfl⟩, -⟩ := hy
  have h1 : (slotFan M d w s n).chart ((w.1.quantum s n).sphereMap (pt z)) = (w.1.quantum s n).sphereMap ∘ discChord (w.2 s n).1 z := by
    exact congrArg (fun u => (w.1.quantum s n).sphereMap ∘ discChord (w.2 s n).1 u) (slot_back H z (good_ends H hz).2.1)
  exact h1.trans (callerChart_to H.valid (good_ends H hz)).symm

theorem slot_test (H : SlotOK M d w s n) (j : ℕ) : targetPoint w s n j ∈ (slotFan M d w s n).Y :=
  ⟨⟨_, test_good _ _ j, rfl⟩, H.off j⟩

theorem tests_sub (H : SlotOK M d w s n) : tests w s n ⊆ (slotFan M d w s n).Y := by
  rintro _ ⟨j, rfl⟩; exact slot_test H j

theorem slot_used (H : SlotOK M d w s n) (a : Curve) :
    Used (slotFan M d w s n) (tests w s n) a ↔ ∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a := by
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, h⟩; exact ⟨j, by rwa [slot_path H (slot_test H j)] at h⟩
  · rintro ⟨j, h⟩; exact ⟨_, ⟨j, rfl⟩, by rwa [slot_path H (slot_test H j)]⟩

theorem slot_picks (H : SlotOK M d w s n) (A : List DirectedPortion) :
    Picks (slotFan M d w s n) (tests w s n) A (anchorRepresentative d w s n) := by
  intro a _ ha
  have h := (slot_used H a).1 ha
  unfold anchorRepresentative
  rw [dite_eq_left h]
  exact ⟨⟨_, rfl⟩, by rw [slot_path H (slot_test H _)]; exact Nat.find_spec h⟩

/-! ### The readings -/

variable {K : Set Sph} {V U : Window} {A : List DirectedPortion}

theorem read_exterior (H : SlotOK M d w s n) :
    (targetReadout d w s n K V U A).exteriorPortions = exteriorSet (slotFan M d w s n) (tests w s n) A K V := by
  ext r
  constructor
  · rintro ⟨j, h1, rfl⟩
    refine ⟨_, ⟨j, rfl⟩, h1, ?_⟩
    rw [slot_path H (slot_test H j), slot_chart H (slot_test H j), slot_region]
  · rintro ⟨_, ⟨j, rfl⟩, h1, rfl⟩
    refine ⟨j, h1, ?_⟩
    rw [slot_path H (slot_test H j), slot_chart H (slot_test H j), slot_region]

theorem read_prefix (H : SlotOK M d w s n) (i j : ℕ) :
    (targetReadout d w s n K V U A).anchorPrefix i j = match A[i]?, A[j]? with
      | some a, some b => if Used (slotFan M d w s n) (tests w s n) a ∧ Used (slotFan M d w s n) (tests w s n) b then
          anchoredReadout K V (slotFan M d w s n).R ((slotFan M d w s n).chart (anchorRepresentative d w s n a)) A
            (commonPrefix (((slotFan M d w s n).P (anchorRepresentative d w s n a)).through {a.finish})
              (((slotFan M d w s n).P (anchorRepresentative d w s n b)).through {b.finish})) else []
      | _, _ => [] := by
  unfold targetReadout
  dsimp only
  cases hi : A[i]? with
  | none => rfl
  | some a =>
    cases hj : A[j]? with
    | none => rfl
    | some b =>
      dsimp only
      have ha := List.mem_of_getElem? hi
      have hb := List.mem_of_getElem? hj
      rw [slot_used H a, slot_used H b]
      by_cases h : (∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a) ∧ ∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) b
      · rw [ite_eq_left h, ite_eq_left h]
        have pa := tests_sub H ((slot_picks H A) a ha ((slot_used H a).2 h.1)).1
        have pb := tests_sub H ((slot_picks H A) b hb ((slot_used H b).2 h.2)).1
        rw [slot_path H pa, slot_path H pb, slot_chart H pa, slot_region]
      · rw [ite_eq_right h, ite_eq_right h]

/-! ### Two slots with the same codes -/

section two
variable {s' n' : ℕ} {W K₂ : Set Sph} {V' : Window}

abbrev SlotPair (M : Set Sph) (d : DepthReader) (w : ComparisonSample) (s n s' n' : ℕ) (A : List DirectedPortion) (W : Set Sph) (V' : Window) : Prop :=
  Pair (slotFan M d w s n) (slotFan M d w s' n') (tests w s n) (tests w s' n') A W V'

abbrev slotFull (M : Set Sph) (d : DepthReader) (w : ComparisonSample) (s n : ℕ) (A : List DirectedPortion) (O K₂ : Set Sph) (V₀ : Window) : Full A :=
  full (slotFan M d w s n) (tests w s n) (anchorRepresentative d w s n) A O K₂ V₀

variable (H : SlotOK M d w s n) (H' : SlotOK M d w s' n') (P : SlotPair M d w s n s' n' A W V') (P' : SlotPair M d w s' n' s n A W V')
  (hV : onSphere V ⊆ onSphere V') (hK : K ⊆ W) (h2 : K₂ ⊆ W) (h0 : onSphere V ⊆ K₂)
  (hc : slotFull M d w s n A (onSphere V') K₂ V = slotFull M d w s' n' A (onSphere V') K₂ V)
include H H' P hV hK hc

omit hK in
include P' in
theorem same_exterior : (targetReadout d w s n K V U A).exteriorPortions = (targetReadout d w s' n' K V U A).exteriorPortions := by
  have e : kap3 _ _ A (onSphere V') V = kap3 _ _ A (onSphere V') V := congrArg (fun c => c.1.2.1) hc
  rw [read_exterior H, read_exterior H']
  exact Subset.antisymm (exterior_sub P hV K e.subset) (exterior_sub P' hV K e.superset)

theorem same_prefix : (targetReadout d w s n K V U A).anchorPrefix = (targetReadout d w s' n' K V U A).anchorPrefix := by
  have e : kap4 _ _ _ A (onSphere V') = kap4 _ _ _ A (onSphere V') := congrArg (fun c => c.1.2.2) hc
  funext i j
  rw [read_prefix H, read_prefix H']
  cases hi : A[i]? with
  | none => rfl
  | some a =>
    cases hj : A[j]? with
    | none => rfl
    | some b =>
      dsimp only
      have ha := List.mem_of_getElem? hi
      have hb := List.mem_of_getElem? hj
      have ua : Used _ _ a ↔ Used _ _ a := iff_of_eq (congrArg Prod.fst (congrFun e ⟨a, ha⟩))
      have ub : Used _ _ b ↔ Used _ _ b := iff_of_eq (congrArg Prod.fst (congrFun e ⟨b, hb⟩))
      by_cases h : Used (slotFan M d w s n) (tests w s n) a ∧ Used (slotFan M d w s n) (tests w s n) b
      · rw [ite_eq_left h, ite_eq_left ⟨ua.1 h.1, ub.1 h.2⟩]
        exact P.anchor hV hK (slot_picks H A) (slot_picks H' A) e ha hb h.1 h.2
      · rw [ite_eq_right h, ite_eq_right fun hh => h ⟨ua.2 hh.1, ub.2 hh.2⟩]

/-- The paths to y in the two slots satisfy P6.13. -/
def YMatch (M : Set Sph) (d : DepthReader) (w : ComparisonSample) (s n s' n' : ℕ) (V' : Window) (y : Sph) : Prop :=
  Matches (slotFan M d w s n).R (slotFan M d w s' n').R V' ((slotFan M d w s n).chart y) ((slotFan M d w s' n').chart y) ((slotFan M d w s n).P y) ((slotFan M d w s' n').P y)

omit hK in
include h2 h0 in
theorem same_local {y : Sph} (hy : y ∈ (slotFan M d w s n).Y) (hy' : y ∈ (slotFan M d w s' n').Y) (hm : YMatch M d w s n s' n' V' y) (hyV : y ∈ onSphere V) :
    (targetReadout d w s n K V U A).portions y = (targetReadout d w s' n' K V U A).portions y ∧
    (targetReadout d w s n K V U A).chartOrder y = (targetReadout d w s' n' K V U A).chartOrder y ∧
    (targetReadout d w s n K V U A).branchGrouping y = (targetReadout d w s' n' K V U A).branchGrouping y := by
  have e : kap2 _ _ A K₂ = kap2 _ _ A K₂ := congrArg (fun c => c.2.1) hc
  have hr := P.read (K := K) (V₀ := V) h2 e hV hy hy' (h0 hyV) hm
  rw [slot_path H hy, slot_path H' hy', slot_chart H hy, slot_chart H' hy', slot_region, slot_region] at hr
  have h1 : (targetReadout d w s n K V U A).portions y = (targetReadout d w s' n' K V U A).portions y := by
    show (if y ∈ onSphere V then _ else _) = if y ∈ onSphere V then _ else _
    rw [ite_eq_left hyV, ite_eq_left hyV]; exact hr
  refine ⟨h1, congrArg (List.map fun _ => 0) h1, ?_⟩
  obtain ⟨o1, o2⟩ := P.order h2 e hy hy' (h0 hyV)
  rw [slot_path H hy, slot_path H' hy'] at o1 o2
  funext i j
  refine decide_eq_decide.2 (exists_congr fun a => exists_congr fun b => ?_)
  constructor
  · rintro ⟨hi, hj, u, v, hp⟩
    have ha := List.mem_of_getElem? hi
    have hb := List.mem_of_getElem? hj
    have u' := (o1 a ha).1 u
    have v' := (o1 b hb).1 v
    exact ⟨hi, hj, u', v', uses_mem u', uses_mem v', (o2 a ha b hb u v).1 hp.2.2⟩
  · rintro ⟨hi, hj, u', v', hp⟩
    have ha := List.mem_of_getElem? hi
    have hb := List.mem_of_getElem? hj
    have u := (o1 a ha).2 u'
    have v := (o1 b hb).2 v'
    exact ⟨hi, hj, u, v, uses_mem u, uses_mem v, (o2 a ha b hb u v).2 hp.2.2⟩

include h2 h0 in
theorem same_joint {y z : Sph} (hy : y ∈ (slotFan M d w s n).Y) (hy' : y ∈ (slotFan M d w s' n').Y) (hm : YMatch M d w s n s' n' V' y)
    (hz : z ∈ (slotFan M d w s n).Y) (hz' : z ∈ (slotFan M d w s' n').Y) (hmz : YMatch M d w s n s' n' V' z) :
    (targetReadout d w s n K V U A).commonPrefix y z = (targetReadout d w s' n' K V U A).commonPrefix y z := by
  show (if y ∈ onSphere V ∧ z ∈ onSphere V then _ else _) = if y ∈ onSphere V ∧ z ∈ onSphere V then _ else _
  by_cases h : y ∈ onSphere V ∧ z ∈ onSphere V
  · rw [ite_eq_left h, ite_eq_left h]
    have e : kap2 _ _ A K₂ = kap2 _ _ A K₂ := congrArg (fun c => c.2.1) hc
    have hr := P.joint (K := K) (V₀ := V) h2 e hV hK hy hy' (h0 h.1) hm hz hz' (h0 h.2) hmz
    rwa [slot_path H hy, slot_path H' hy', slot_path H hz, slot_path H' hz', slot_chart H hy, slot_chart H' hy', slot_region, slot_region] at hr
  · rw [ite_eq_right h, ite_eq_right h]

omit hK in
include h2 h0 in
/-- The order of the markers in the interval record. -/
theorem same_order {cuts cuts' : List ℂ} {y : Sph} (hy : y ∈ (slotFan M d w s n).Y) (hy' : y ∈ (slotFan M d w s' n').Y) :
    (jointIntervalRecord d w s n K V U A cuts).anchorOrder y = (jointIntervalRecord d w s' n' K V U A cuts').anchorOrder y := by
  show (if y ∈ onSphere V then _ else _) = if y ∈ onSphere V then _ else _
  by_cases hyV : y ∈ onSphere V
  · rw [ite_eq_left hyV, ite_eq_left hyV]
    have e : kap2 _ _ A K₂ = kap2 _ _ A K₂ := congrArg (fun c => c.2.1) hc
    obtain ⟨o1, o2⟩ := P.order h2 e hy hy' (h0 hyV)
    rw [slot_path H hy, slot_path H' hy'] at o1 o2
    have hf : ((List.range A.length).filter fun j => decide (∃ a, A[j]? = some a ∧ UsesAnchor (fanPortion d w s n y) a)) =
        (List.range A.length).filter fun j => decide (∃ a, A[j]? = some a ∧ UsesAnchor (fanPortion d w s' n' y) a) := by
      refine congrArg₂ List.filter (funext fun j => decide_eq_decide.2 (exists_congr fun a => ?_)) rfl
      exact and_congr_right fun hj => o1 a (List.mem_of_getElem? hj)
    rw [hf]
    have := List.map_mergeSort (f := id) (l := (List.range A.length).filter fun j => decide (∃ a, A[j]? = some a ∧ UsesAnchor (fanPortion d w s' n' y) a))
      (r := fun i j => decide ((fanPortion d w s n y).firstTime {markerPoint (A[i]?.getD (Curve.const y))} ≤ (fanPortion d w s n y).firstTime {markerPoint (A[j]?.getD (Curve.const y))}))
      (s := fun i j => decide ((fanPortion d w s' n' y).firstTime {markerPoint (A[i]?.getD (Curve.const y))} ≤ (fanPortion d w s' n' y).firstTime {markerPoint (A[j]?.getD (Curve.const y))}))
      (fun i hi j hj => by
        obtain ⟨a, ha, ua⟩ := dec_true (List.mem_filter.1 hi).2
        obtain ⟨b, hb, ub⟩ := dec_true (List.mem_filter.1 hj).2
        simp only [ha, hb, Option.getD_some, id]
        exact decide_eq_decide.2 (o2 a (List.mem_of_getElem? ha) b (List.mem_of_getElem? hb) ((o1 a (List.mem_of_getElem? ha)).2 ua) ((o1 b (List.mem_of_getElem? hb)).2 ub)))
    rwa [List.map_id, List.map_id] at this
  · rw [ite_eq_right hyV, ite_eq_right hyV]

end two

end CriticalFK.P227
#print axioms CriticalFK.P227.same_exterior
#print axioms CriticalFK.P227.same_prefix
#print axioms CriticalFK.P227.same_local
#print axioms CriticalFK.P227.same_joint
#print axioms CriticalFK.P227.same_order
