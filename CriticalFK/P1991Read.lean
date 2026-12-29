import CriticalFK.P1991Caller
import CriticalFK.P1991Mate
import CriticalFK.P1991Rim
import CriticalFK.P1823Read
import CriticalFK.P1587Measurable

/-! P1991: **caller and goal of an address are Borel functions of input and exploration** (`caller_read`, `goal_read`), on all good explorations. The goal is the label whose place is 0;
the caller of a fresh address is the one whose first two targets have the distance which the tree shows; other addresses have the caller of their parent. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open CriticalFK.I01
open K13 (Data Visit Input)
open P1552 (Full Visits Tour Visited)
open P560 (labelAt)
open S04 (lengthTurn boundaryCircle CircleLength)

/-- Input and exploration, without the added field. -/
def bare (w : Full) : Input × Data := (w.1.1,w.2)

theorem bare_measurable : Measurable bare := measurable_fst.fst.prodMk measurable_snd

/-- Different callers have different turns. -/
def Differ (r : Input × Data) : Prop := ∀ k l, k ≠ l → P1853.GoodRim (K13.rim r.2.1 k) → turnAt k r ≠ turnAt l r

theorem least_measurable {X : Type*} [MeasurableSpace X] {P : ℕ → X → Prop} (h : ∀ k, MeasurableSet {x | P k x}) : Measurable fun x => sInf {k | P k x} := by
  refine measurable_of_Iic fun n => ?_
  have e : (fun x => sInf {k | P k x}) ⁻¹' Iic n = (⋃ k ∈ Iic n, {x | P k x}) ∪ ⋂ k, {x | P k x}ᶜ := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_union, mem_iUnion, exists_prop, mem_iInter, mem_compl_iff]
    constructor
    · intro hx
      by_cases hs : ∃ k, P k x
      · exact .inl ⟨_,hx,Nat.sInf_mem (s := {k | P k x}) hs⟩
      · exact .inr fun k hk => hs ⟨k,hk⟩
    · rintro (⟨k,hk,hx⟩ | hx)
      · exact (Nat.sInf_le (s := {k | P k x}) hx).trans hk
      · have : {k | P k x} = ∅ := eq_empty_iff_forall_notMem.2 hx
        rw [this, Nat.sInf_empty]; exact Nat.zero_le _
  rw [e]
  exact (MeasurableSet.biUnion (to_countable _) fun k _ => h k).union (MeasurableSet.iInter fun k => (h k).compl)

/-! ### The readings -/

/-- Distance of the labels 0 and 1. -/
def gapAt (b : S12.Address) (v : Input) : ℝ := Int.fract (labelAt v.1 b 1 - labelAt v.1 b 0)
/-- The first caller with this turn. -/
def freshCaller (b : S12.Address) (r : Input × Data) : ℕ := sInf {k | turnAt k r = gapAt b r.1}

theorem gapAt_measurable (b : S12.Address) : Measurable (gapAt b) :=
  (((P1823.labelAt_measurable b 1).comp measurable_fst).sub ((P1823.labelAt_measurable b 0).comp measurable_fst)).fract

theorem freshCaller_measurable (b : S12.Address) : Measurable (freshCaller b) :=
  least_measurable (P := fun k (r : Input × Data) => turnAt k r = gapAt b r.1) fun k => measurableSet_eq_fun (turnAt_measurable k) ((gapAt_measurable b).comp measurable_fst)

def sourceAt (b : S12.Address) (v : Input) : ℝ := P560.sourceOf (v.1 b)
theorem sourceAt_measurable (b : S12.Address) : Measurable (sourceAt b) :=
  (measurable_const.sumElim P1587.source_measurable).comp ((measurable_pi_apply b).comp measurable_fst)
def perimAt (b : S12.Address) (v : Input) : ℝ := (v.1 b).elim (fun _ => 0) P598.perimOf
theorem perimAt_measurable (b : S12.Address) : Measurable (perimAt b) :=
  (measurable_const.sumElim P1587.perim_measurable).comp ((measurable_pi_apply b).comp measurable_fst)
def leftAt (b : S12.Address) (v : Input) : ℝ := (v.1 b).elim (fun _ => 0) fun p => P598.sideOf p 0 0
theorem leftAt_measurable (b : S12.Address) : Measurable (leftAt b) := by
  have h1 : Measurable fun w : S12.SidePath => w 0 (0 : Fin 2) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable.comp (GMCTilings.CadlagPath.measurable_eval 0)
  have h : Measurable fun p : S12.PrimaryNode => P598.sideOf p 0 0 := h1.comp measurable_snd.snd.snd.snd.snd.snd.fst
  exact (measurable_const.sumElim h).comp ((measurable_pi_apply b).comp measurable_fst)

/-- The label i has the place 0. -/
def AtZero (b : S12.Address) (i : ℕ) (v : Input) : Prop :=
  labelAt v.1 b i < 1 ∧ Int.fract (labelAt v.1 b i - sourceAt b v) * perimAt b v - leftAt b v = 0
def goalAt (b : S12.Address) (r : Input × Data) : ℕ := sInf {i | AtZero b i r.1}

theorem goalAt_measurable (b : S12.Address) : Measurable (goalAt b) := by
  refine least_measurable (P := fun i (r : Input × Data) => AtZero b i r.1) fun i => ?_
  have h1 : Measurable fun v : Input => labelAt v.1 b i := (P1823.labelAt_measurable b i).comp measurable_fst
  have h : MeasurableSet {v : Input | AtZero b i v} := (measurableSet_lt h1 measurable_const).inter
    (measurableSet_eq_fun (((h1.sub (sourceAt_measurable b)).fract.mul (perimAt_measurable b)).sub (leftAt_measurable b)) measurable_const)
  exact measurable_fst h

section One
variable {w : Full} {V : Visits}

theorem node_at {b : S12.Address} {p : S12.PrimaryNode} (h : K13.nodeAt w.1.1 b = some p) : w.1.1.1 b = .inr p := by
  unfold K13.nodeAt at h
  rcases h1 : w.1.1.1 b with u | x
  · rw [h1] at h; cases h
  · rw [h1] at h; obtain rfl := Option.some.inj h; rfl

theorem label_at (F : Fine w V) (b : S12.Address) (i : ℕ) : labelAt w.1.1.1 b i = (V b).label w.2.1 i := by
  obtain ⟨p,hp,hs⟩ := (F.tour.2 b).1
  unfold P560.labelAt
  rw [node_at hp]
  show (p.2.2.2.2.2.2.2.1 i).elim _ _ = _
  rw [hs.labels i]; rfl

/-- **The goal is the label at the place 0.** -/
theorem goal_read (F : Fine w V) (b : S12.Address) : goalAt b (bare w) = (V b).goal := by
  obtain ⟨p,hp,hs⟩ := (F.tour.2 b).1
  have hv : Visited V (V b).caller := ⟨b,rfl⟩
  have N := F.nice _ (F.met hv)
  obtain ⟨s,hs0,H⟩ := N.disk
  have hst := F.finish.starts b
  have ip := inf_pos F hst
  have key : ∀ i, AtZero b i w.1.1 ↔ P598.offset p i = some 0 := fun i => by
    have hl : p.2.2.2.2.2.2.2.1 i = .inr (labelAt w.1.1.1 b i) := by rw [label_at F b i]; exact hs.labels i
    unfold AtZero sourceAt perimAt leftAt P598.offset
    rw [hl, node_at hp]
    show _ ↔ (if labelAt w.1.1.1 b i < 1 then some (Int.fract (labelAt w.1.1.1 b i - P598.sourceOf p) * P598.perimOf p - P598.sideOf p 0 0) else none) = some 0
    by_cases h : labelAt w.1.1.1 b i < 1
    · rw [ite_eq_left h, Option.some_inj]; exact ⟨fun h => h.2,fun h' => ⟨h,h'⟩⟩
    · rw [ite_eq_right h]; exact ⟨fun h' => absurd h'.1 h,fun h' => by cases h'⟩
  have z0 : place w.2 (V b).caller (V b).goal (K13.target w.2.1 (V b).caller (V b).goal) = 0 := P1860.turn_self hs0 H (N.ends.2.2 _).1
  have e : {i | AtZero b i w.1.1} = {(V b).goal} := by
    ext i
    rw [mem_ofPred_eq, key, P1553.offset_eq hs F.finish, mem_singleton_iff]
    constructor
    · intro h
      have l1 : place w.2 (V b).caller (V b).goal (K13.target w.2.1 (V b).caller i) ∈ Ico (0 : ℝ) 1 := P468.coord_mem hs0 H (N.ends.2.2 _).1 _
      rcases spot_val N hs0 H ip h with ⟨-,h2⟩ | ⟨-,h2⟩
      · have h3 := (mul_eq_zero.1 h2.symm).resolve_left hs0.ne'
        exact N.ends.2.1 (P1860.turn_zero hs0 H (N.ends.2.2 _).1 (N.ends.2.2 _).1 h3).symm
      · have h3 := (mul_eq_zero.1 h2.symm).resolve_left hs0.ne'
        linarith [l1.2]
    · rintro rfl
      have hh : P1553.height w.2 (V b).caller (V b).goal .right (V b).goal = 0 := by
        have : P1553.height w.2 (V b).caller (V b).goal .right (V b).goal = s * place w.2 (V b).caller (V b).goal (K13.target w.2.1 (V b).caller (V b).goal) :=
          P1860.arc_turn hs0 H _ _
        rw [this, z0, mul_zero]
      unfold P1553.rimSpot
      rw [hh, ite_eq_left ip]
  show sInf {i | AtZero b i w.1.1} = _
  rw [e, csInf_singleton]

/-- **The caller of a fresh address** is told by its first two labels. -/
theorem fresh_read (F : Fine w V) (hD : Differ (bare w)) {b : S12.Address} (hf : (V b).fresh = true) (h0 : (V b).start = 0) (hc : (V b).touch ∈ boundaryCircle) :
    freshCaller b (bare w) = (V b).caller := by
  have N := F.nice _ (F.met ⟨b,rfl⟩)
  obtain ⟨s,hs,H⟩ := N.disk
  have e1 : turnAt (V b).caller (bare w) = gapAt b w.1.1 := by
    rw [turnAt_eq]
    unfold gapAt
    rw [label_at F, label_at F, P1860.fresh_label N hf h0 hc, P1860.fresh_label N hf h0 hc]
    exact P468.coord_change hs H (a := (V b).touch) hc (N.ends.2.2 0).1 (N.ends.2.2 1).1
  have e : {k | turnAt k (bare w) = gapAt b w.1.1} = {(V b).caller} := by
    ext k
    rw [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro h
      by_contra hk
      exact hD _ k (Ne.symm hk) ⟨s,hs,H⟩ (e1.trans h.symm)
    · rintro rfl; exact e1
  show sInf {k | turnAt k (bare w) = gapAt b w.1.1} = _
  rw [e, csInf_singleton]

theorem source_read (F : Fine w V) (b : S12.Address) : sourceAt b w.1.1 = 0 ↔ (V b).start ≠ 0 := by
  obtain ⟨p,hp,hs⟩ := (F.tour.2 b).1
  have h := F.births.source b p hp
  unfold sourceAt
  rw [node_at hp]; exact h
end One

/-- **The caller of an address** is a Borel function of input and exploration. -/
theorem caller_read : ∀ b : S12.Address, ∃ C : Input × Data → ℕ, Measurable C ∧
    ∀ (w : Full) (V : Visits), Fine w V → Differ (bare w) → C (bare w) = (V b).caller := by
  refine K13.address_cases _ ?_ ?_ fun b i ⟨C,hC,h⟩ => ?_
  · exact ⟨freshCaller [],freshCaller_measurable _,fun w V F hD => fresh_read F hD F.tour.1.blue.fresh F.tour.1.blue.start F.tour.1.blue.circle⟩
  · exact ⟨freshCaller [0],freshCaller_measurable _,fun w V F hD => fresh_read F hD F.tour.1.red.fresh F.tour.1.red.start F.tour.1.red.circle⟩
  · refine ⟨fun r => if sourceAt (K13.kid b i) r.1 = 0 then C r else freshCaller (K13.kid b i) r,
      hC.ite (((sourceAt_measurable _).comp measurable_fst) (measurableSet_singleton 0)) (freshCaller_measurable _),fun w V F hD => ?_⟩
    obtain ⟨j,-,hj⟩ := F.tour.1.children b i
    obtain ⟨-,c1,c2⟩ := P1860.child_met hj (tour_met F.tour.1 b)
    have hs := source_read F (K13.kid b i)
    show (if sourceAt (K13.kid b i) w.1.1 = 0 then _ else _) = _
    cases hf : (V (K13.kid b i)).fresh with
    | true =>
      obtain ⟨h0,hc⟩ := c2 hf
      rw [ite_eq_right fun h' => hs.1 h' h0]
      exact fresh_read F hD hf h0 hc
    | false =>
      have h1 : (V (K13.kid b i)).sourceNumber w.2.1 = 0 := by unfold K13.Visit.sourceNumber; rw [hf]; rfl
      obtain ⟨p,hp,sp⟩ := (F.tour.2 (K13.kid b i)).1
      have h2 : sourceAt (K13.kid b i) w.1.1 = 0 := by unfold sourceAt; rw [node_at hp]; exact sp.source.trans h1
      rw [ite_eq_left h2, h w V F hD, c1 hf]

end CriticalFK.P1991
