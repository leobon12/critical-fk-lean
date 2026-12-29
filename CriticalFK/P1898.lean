import CriticalFK.P1898Callers

/-! P1898: **`P1868.Gap6`**, names of the callers at every level of a spot (`P1898Names`, `P1898Callers`). Here: the names are measurable, because the callers are almost
surely those of the Borel model `P223.rd`; and the assembly. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1898
open S11 P1759 I01 S15 P557 P701 P1602
open P1896 (Typ baseOf)

/-! ### Measurability -/

theorem baseOf_meas : Measurable baseOf :=
  K13.alone_measurable.comp (measurable_id.prodMk measurable_const |>.prodMk measurable_const : Measurable fun b : Base => ((idle b,pole) : K13.Data))

/-- Presence and item of the caller number m in the Borel model. -/
def modelIn (L : P223.LiftFamily) (b : Base) (m : ℕ) : Prop := P223.Prs P598.depth L (baseOf b) (0,m)
def modelItem (L : P223.LiftFamily) (a : Spot) (k : ℕ) (b : Base) (m : ℕ) : Item := itemOf a k (P223.rd P598.depth L (baseOf b) (0,m))
def modelName (L : P223.LiftFamily) (a : Spot) (k : ℕ) (b : Base) (n : ℕ) : ℕ :=
  if modelIn L b n then nameOf {y | ∃ m, modelIn L b m ∧ Cut (base a k) (modelItem L a k b m).1 ∧ y = modelItem L a k b m} (modelItem L a k b n) else 0

section
variable {L : P223.LiftFamily} (hs : P214.CallerFamilyMeasurable) (hh : S10.U6_1h) (hL : ∀ n, Measurable (L n))
include hs hh hL

theorem modelIn_meas (m : ℕ) : Measurable fun b => modelIn L b m :=
  measurableSet_setOfPred.1 (baseOf_meas (P223.meas_prs (d := P598.depth) hs hh hL (0,m)))

theorem modelItem_meas (a : Spot) (k m i : ℕ) : Measurable fun b => i ∈ (modelItem L a k b m).1 := by
  have h : MeasurableSet {O : Window | place a '' cb i ⊆ points O} := P201.meas_closed (((cb_compact i).image (place a).continuous).isClosed)
  have h1 : Measurable fun b => (P223.rd P598.depth L (baseOf b) (0,m)).node.domain := (P223.meas_dom hs hh hL (0,m)).comp baseOf_meas
  have h2 : Measurable fun b => place a '' cb i ⊆ points (P223.rd P598.depth L (baseOf b) (0,m)).node.domain := measurableSet_setOfPred.1 (h1 h)
  exact (measurable_const (a := cb i ⊆ (base a k : Set ℂ))).and h2

omit hs hh hL in
theorem modelKind_meas (a : Spot) (k m : ℕ) (κ : Fin 3) : Measurable fun b => (modelItem L a k b m).2 = κ := by
  have e : ∀ b, (modelItem L a k b m).2 = P223.kd (0,m) := fun b => P223.rd_kind (d := P598.depth) (L := L) (baseOf b) (0,m)
  simp only [e]; exact measurable_const

theorem modelName_meas (a : Spot) (k n : ℕ) : Measurable fun b => modelName L a k b n := by
  refine name_meas (p := modelIn L) (t := modelItem L a k) (q := Cut (base a k)) (modelIn_meas hs hh hL) (fun m => ?_)
    (modelItem_meas hs hh hL a k) (modelKind_meas a k) n
  exact Measurable.exists fun i => measurable_const.and ((modelItem_meas hs hh hL a k m i).not.and
    (Measurable.exists fun j => (modelItem_meas hs hh hL a k m j).and measurable_const))

end

theorem present_model {L : P223.LiftFamily} {b : Base} (hb : P223.GoodB L (baseOf b)) (m : ℕ) : isPresent b m ↔ modelIn L b m := by
  have h := P223.present_iff (d := P598.depth) hb (0,m)
  dsimp only at h
  exact h

theorem item_model {L : P223.LiftFamily} {b : Base} (hb : P223.GoodB L (baseOf b)) (a : Spot) (k : ℕ) {m : ℕ} (hm : modelIn L b m) :
    item a k b m = modelItem L a k b m := by
  have hc : P223.Cn P598.depth L (baseOf b) (0,m) := And.left hm
  have h := P223.slot_eq (d := P598.depth) (i := (0,m)) hb hc
  dsimp only at h
  unfold modelItem
  rw [← h]
  rfl

theorem fam_model {L : P223.LiftFamily} {b : Base} (hb : P223.GoodB L (baseOf b)) (a : Spot) (k : ℕ) :
    fam a k b = {y | ∃ m, modelIn L b m ∧ Cut (base a k) (modelItem L a k b m).1 ∧ y = modelItem L a k b m} := by
  ext y
  constructor
  · rintro ⟨m,h1,h2,h3⟩
    have hm := (present_model hb m).1 h1
    rw [item_model hb a k hm] at h2 h3
    exact ⟨m,hm,h2,h3⟩
  · rintro ⟨m,hm,h2,h3⟩
    rw [← item_model hb a k hm] at h2 h3
    exact ⟨m,(present_model hb m).2 hm,h2,h3⟩

/-- The names are those of the model. -/
theorem name_model {L : P223.LiftFamily} {b : Base} (hb : P223.GoodB L (baseOf b)) (a : Spot) (k n : ℕ) : N a k b n = modelName L a k b n := by
  unfold N modelName
  by_cases hn : modelIn L b n
  · rw [ite_eq_left ((present_model hb n).2 hn), ite_eq_left hn, fam_model hb a k, item_model hb a k hn]
  · rw [ite_eq_right fun h => hn ((present_model hb n).1 h), ite_eq_right hn]

/-! ### The lemma -/

/-- **`P1868.Gap6`** from the named earlier steps (three of the four of `P1896.Gap4_of`). -/
theorem Gap6_of (h0 : CriticalFK.S02.CLE4SphereLaw) (h1 : CriticalFK.S10.P6_1) (hm : CriticalFK.S10.L6_8) : CriticalFK.P1868.Gap6 := by
  have hF : I01.FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of h0 h1.1)
  intro Ω _ x hx q hq ht hP hS
  obtain ⟨L,hL,hLg⟩ := P223.exists_liftFamily h1.1 h1.2.1 (P1628.U6_1f_measurability_of h1.1)
  obtain ⟨i0,h2⟩ := P1896.frames_ae h0 h1 hm hF hx hq ht ((P223.ae_goodJ P201.U6_1a_new h1.1 h1.2.1).and hLg)
  refine ⟨N,?_,fun a k => ?_,fun a ha P _ _ κ _ hκ => ?_,?_⟩
  · refine fun a k n => ⟨_,modelName_meas P201.U6_1a_new.1.2 h1.2.1 hL a k n,P192.ae_map_push measurable_snd ?_⟩
    filter_upwards [h2] with u hu
    exact name_model ⟨fun _ => hu.2.1,fun _ => hu.2.2⟩ a k n
  · filter_upwards [h2,hP.1] with u hu hu' n m hn hm' hnm rn rm
    exact names_apart hu.1 (hu'.1 _ (level_bounded a k)) hn hm' hnm rn rm
  · have h3 := hP.2 a.win ha P κ hκ
    intro _
    filter_upwards [h3] with l l1
    filter_upwards [l1] with ω m1 K
    obtain ⟨M,c,hc⟩ := m1 (level a K) (level_inside ha K)
    exact ⟨M,c,fun s t e => agree_names (hc s t e) (hc t s e.symm)⟩
  · obtain ⟨G,r,g1,g2,g3⟩ := hS
    exact ⟨G,r,g1,g2,fun c i hc hi u hu u' hu' hA => match_names (g3 c i hc hi u hu u' hu' hA)⟩

end CriticalFK.P1898
#print axioms CriticalFK.P1898.Gap6_of
