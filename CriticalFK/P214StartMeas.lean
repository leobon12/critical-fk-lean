import CriticalFK.P214Start
import CriticalFK.P202Measurable

/-! Joint measurability of the sweep which starts in a random window with a random mean. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

/-- The second clause of `TwoValuedFamilySpec` for the chosen family. -/
def FamMeas : Prop := ∀ V : Window, Measurable (fun x : Window × ℝ × ℝ × ℝ × Fld V =>
    if x.1 ≤ V then twoValuedFamily x.1 x.2.1 x.2.2.1 x.2.2.2.1 (restrictField x.1 x.2.2.2.2)
    else emptyLayer)

variable {Ω : Type*} [MeasurableSpace Ω] {U : Window}

theorem meas_layer (hs : FamMeas) {V : Ω → Window} {d : Ω → ℝ} {h : Ω → Fld U} (hV : Measurable V)
    (hd : Measurable d) (hh : Measurable h) (hle : ∀ ω, V ω ≤ U) :
    Measurable fun ω => halfLayer (V ω) (d ω) (restrictField (V ω) (h ω)) := by
  have hp : Measurable fun ω => (V ω, d ω * heightGap, heightGap, heightGap, h ω) :=
    hV.prodMk ((hd.mul_const heightGap).prodMk (measurable_const.prodMk (measurable_const.prodMk hh)))
  have hm := (hs U).comp hp
  have e : ((fun x : Window × ℝ × ℝ × ℝ × Fld U =>
      if x.1 ≤ U then twoValuedFamily x.1 x.2.1 x.2.2.1 x.2.2.2.1 (restrictField x.1 x.2.2.2.2)
      else emptyLayer) ∘ fun ω => (V ω, d ω * heightGap, heightGap, heightGap, h ω)) =
      fun ω => halfLayer (V ω) (d ω) (restrictField (V ω) (h ω)) := by
    funext ω
    exact ite_eq_left (hle ω)
  rwa [e] at hm

attribute [local irreducible] cell CellIndex halfLayer

/-- Domain, mean, presence and activity of the node `a`, as functions of the sample. -/
structure Data (N : Ω → HalfNode) : Prop where
  dom : Measurable fun ω => (N ω).domain
  mean : Measurable fun ω => (N ω).mean
  pres : MeasurableSet {ω | (N ω).present = true}
  acti : MeasurableSet {ω | (N ω).active = true}

theorem data_next {N : Ω → HalfNode} (H : Data N) (c : ℝ) (i : ℕ) {L : Ω → Layer} (hL : Measurable L)
    (hLe : ∀ ω, L ω = halfLayer (N ω).domain (N ω).mean (N ω).field) :
    Data fun ω => nextHalf c (N ω) i := by
  have hpair : Measurable fun ω => ((N ω).domain, L ω) := H.dom.prodMk hL
  have hlab : Measurable fun ω => (L ω).label i := (P202.measurable_label_apply i).comp hL
  have hm : Measurable fun ω => (L ω).label i / heightGap := hlab.div_const _
  have hI : MeasurableSet {ω | CellIndex (N ω).domain (L ω) i} := hpair (P202.measurableSet_cellIndex i)
  have hP : MeasurableSet {ω | (N ω).present = true ∧ (N ω).active = true ∧ CellIndex (N ω).domain (L ω) i} :=
    H.pres.inter (H.acti.inter hI)
  have hn : ∀ x : ℝ, MeasurableSet {ω | (L ω).label i / heightGap ≠ x} := fun x =>
    (hm (measurableSet_singleton x)).compl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (fun ω => (nextHalf c (N ω) i).domain) = fun ω => cell (N ω).domain (L ω) i := by
      funext ω; rw [hLe]; rfl
    rw [e]; exact (P202.measurable_cell i).comp hpair
  · have e : (fun ω => (nextHalf c (N ω) i).mean) = fun ω => (L ω).label i / heightGap := by
      funext ω; rw [hLe]; rfl
    rw [e]; exact hm
  · have e : {ω | (nextHalf c (N ω) i).present = true} =
        {ω | (N ω).present = true ∧ (N ω).active = true ∧ CellIndex (N ω).domain (L ω) i} := by
      ext ω
      simp only [mem_ofPred_eq, hLe]
      exact decide_eq_true_iff
    rw [e]; exact hP
  · have e : {ω | (nextHalf c (N ω) i).active = true} =
        {ω | (N ω).present = true ∧ (N ω).active = true ∧ CellIndex (N ω).domain (L ω) i} ∩
          ({ω | (L ω).label i / heightGap ≠ c - 2} ∩ {ω | (L ω).label i / heightGap ≠ c + 2}) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, hLe]
      exact decide_eq_true_iff
    rw [e]; exact hP.inter ((hn _).inter (hn _))

theorem data_from (hs : FamMeas) (c : ℝ) {V : Ω → Window} {d : Ω → ℝ} {h : Ω → Fld U} (hV : Measurable V)
    (hd : Measurable d) (hh : Measurable h) (hle : ∀ ω, V ω ≤ U) (a : List ℕ) :
    Data fun ω => from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨hV, hd, by simp [from_nil], by simp [from_nil]⟩
  | append_singleton a i ih =>
    simp only [from_snoc]
    have hD : ∀ ω, (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain ≤ V ω := fun ω => from_domain_le _ _ _ _ _
    refine data_next ih c i (meas_layer hs ih.dom ih.mean hh fun ω => (hD ω).trans (hle ω)) fun ω => ?_
    have e : (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).field =
        restrictField (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain (h ω) :=
      (from_field c _ _ _ a).trans (MoT.S03S2.rest_rest (hD ω) (hle ω) (h ω))
    exact congrArg (halfLayer (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain
      (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).mean) e.symm

/-- The live windows of a sweep in a random window, as a jointly measurable set. -/
theorem measurableSet_act (hs : FamMeas) (c : ℝ) {V : Ω → Window} {d : Ω → ℝ} {h : Ω → Fld U} {z : Ω → ℂ}
    (hV : Measurable V) (hd : Measurable d) (hh : Measurable h) (hz : Measurable z) (hle : ∀ ω, V ω ≤ U) (n : ℕ) :
    MeasurableSet {ω | z ω ∈ act c (V ω) (d ω) (restrictField (V ω) (h ω)) n} := by
  have e : {ω | z ω ∈ act c (V ω) (d ω) (restrictField (V ω) (h ω)) n} = ⋃ a : List ℕ, {ω | a.length = n ∧
      ((from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).present = true ∧
        (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).active = true) ∧
      z ω ∈ points (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain} := by
    ext ω; simp only [mem_iUnion]; rfl
  rw [e]
  refine MeasurableSet.iUnion fun a => ?_
  have H := data_from hs c hV hd hh hle a
  exact (MeasurableSet.const _).inter ((H.pres.inter H.acti).inter ((H.dom.prodMk hz) MoT.S05M2.meas_mem))

end CriticalFK.P214
