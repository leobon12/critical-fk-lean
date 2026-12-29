import CriticalFK.P434Coupled
import CriticalFK.P289Line
import IGBlueprint.Lib.N36_2FinSyn
import IGBlueprint.Lib.N15_1Grow
import IGBlueprint.Lib.N48_4FinFrn
import IGBlueprint.Lib.N48_4FinSel
import IGBlueprint.Lib.N79_1PrefixLine
import MoT.S12GA
import MoT.S31B3C
import MoT.S28C3A

/-! P434, part 12: two curves which agree until both have left a ball, in constant-speed time; a bounded pocket of the one, whose closure
is in the ball, is a pocket of the other, with the same chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace CriticalFK.P434

open IGBlueprint IGBlueprint.Lib MoT

local notation "I" => unitInterval

/-- The curves agree, up to a change of time, until both have left the ball of radius `r` for ever. -/
def Agree (r : ℝ) (c d : Curve) : Prop :=
  ∃ (φ : I ≃o I) (T : I), (∀ s : I, s ≤ T → d.run (φ s) = c.run s) ∧
    ∀ s : I, T ≤ s → c.run s ∉ pt '' ball 0 r ∧ d.run (φ s) ∉ pt '' ball 0 r

theorem clock_of {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hl : a.life = ⊤) :
    ∃ e : I ≃o I, ∀ t : I, a.path.run (e t) = a.fromTime t := by
  refine N36_2Fin.run_iso (N4_3Start.fromTime_continuousOn hg) fun α hα β hβ hab => ?_
  by_contra hcon
  push Not at hcon
  have h1 : (α + β) / 2 < 1 := by linarith [hβ.2]
  refine N15_1.fromTime_grows hg hW hW0 hα.1 (show α < (α + β) / 2 by linarith) h1 (by rw [hl]; exact ENNReal.coe_lt_top) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact Or.inl ⟨α, ⟨hα.1, le_rfl⟩, (hcon t ⟨ht.1, by linarith [ht.2]⟩).symm⟩

theorem notMem_ball {r : ℝ} {z : ℂ} (h : r ≤ ‖z‖) : pt z ∉ pt '' ball (0 : ℂ) r := by
  rintro ⟨w, hw, e⟩
  rw [OnePoint.coe_injective e] at hw
  exact absurd (mem_ball_zero_iff.1 hw) (not_lt.2 h)

theorem pole_notMem_ball {r : ℝ} : pole ∉ pt '' ball (0 : ℂ) r := by
  rintro ⟨w, -, e⟩
  exact OnePoint.coe_ne_infty w e

theorem agree_of_close {r : ℝ} {a : Stage} {d : Curve} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hl : a.life = ⊤)
    (h : Close r a d) : Agree r a.path d := by
  obtain ⟨b, rfl, bg, bW, b0, bl, t, h1, h2⟩ := h
  obtain ⟨ea, ha⟩ := clock_of hg hW hW0 hl
  obtain ⟨eb, hb⟩ := clock_of bg bW b0 bl
  have ht : (0 : ℝ) ≤ t := t.2
  have hp : (0 : ℝ) < 1 + t := by linarith
  let T : I := ⟨(t : ℝ) / (1 + t), div_nonneg ht hp.le, (div_le_one hp).2 (by linarith)⟩
  have hT : (T : ℝ) < 1 := (div_lt_one hp).2 (by linarith)
  have key : ∀ s : I, (s : ℝ) < 1 → (s ≤ T ↔ ((s : ℝ) / (1 - s)).toNNReal ≤ t) := fun s hs => by
    have h3 : (0 : ℝ) < 1 - s := by linarith
    rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ h3]
    show (s : ℝ) ≤ (t : ℝ) / (1 + t) ↔ _
    rw [le_div_iff₀ hp]
    constructor <;> intro h <;> nlinarith
  refine ⟨ea.symm.trans eb, ea T, fun s hs => ?_, fun s hs => ?_⟩
  · have hs' : ea.symm s ≤ T := by rw [← ea.symm_apply_apply T]; exact ea.symm.monotone hs
    have hs1 : ((ea.symm s : I) : ℝ) < 1 := lt_of_le_of_lt hs' hT
    have e1 := ha (ea.symm s)
    rw [ea.apply_symm_apply] at e1
    show b.path.run (eb (ea.symm s)) = a.path.run s
    rw [hb, e1, N6_2.fromTime_of_lt hs1, N6_2.fromTime_of_lt hs1, h1 _ ((key _ hs1).1 hs')]
  · have hs' : T ≤ ea.symm s := by rw [← ea.symm_apply_apply T]; exact ea.symm.monotone hs
    have e1 := ha (ea.symm s)
    rw [ea.apply_symm_apply] at e1
    show a.path.run s ∉ _ ∧ b.path.run (eb (ea.symm s)) ∉ _
    rw [hb, e1]
    by_cases hs1 : ((ea.symm s : I) : ℝ) < 1
    · rw [N6_2.fromTime_of_lt hs1, N6_2.fromTime_of_lt hs1]
      have h3 : t ≤ (((ea.symm s : I) : ℝ) / (1 - ((ea.symm s : I) : ℝ))).toNNReal := by
        rcases hs'.eq_or_lt with h4 | h4
        · have h5 : (0 : ℝ) < 1 - ((ea.symm s : I) : ℝ) := by linarith
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg (ea.symm s).2.1 h5.le), le_div_iff₀ h5, ← h4]
          show (t : ℝ) * (1 - (t : ℝ) / (1 + t)) ≤ (t : ℝ) / (1 + t)
          rw [le_div_iff₀ hp]
          have : (t : ℝ) / (1 + t) * (1 + t) = t := div_mul_cancel₀ _ hp.ne'
          nlinarith
        · exact (not_le.1 fun h5 => absurd ((key _ hs1).2 h5) (not_le.2 h4)).le
      exact ⟨notMem_ball (h2 _ h3).2, notMem_ball (h2 _ h3).1⟩
    · have h3 : ((ea.symm s : I) : ℝ) = 1 := le_antisymm (ea.symm s).2.2 (not_lt.1 hs1)
      rw [h3, N6_2.fromTime_one, N6_2.fromTime_one, Stage.endPoint, Stage.endPoint, ite_eq_left hl, ite_eq_left bl]
      exact ⟨pole_notMem_ball, pole_notMem_ball⟩

variable {r : ℝ} {c d : Curve}

/-- In the ball the traces are the same. -/
theorem Agree.trace_iff (h : Agree r c d) {x : Sph} (hx : x ∈ pt '' ball (0 : ℂ) r) : x ∈ c.trace ↔ x ∈ d.trace := by
  obtain ⟨φ, T, h1, h2⟩ := h
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases le_total (⟨s, hs⟩ : I) T with h3 | h3
    · exact ⟨φ ⟨s, hs⟩, (φ ⟨s, hs⟩).2, h1 _ h3⟩
    · exact absurd hx (h2 _ h3).1
  · rintro ⟨s, hs, rfl⟩
    have e : φ (φ.symm ⟨s, hs⟩) = ⟨s, hs⟩ := φ.apply_symm_apply _
    rcases le_total (φ.symm ⟨s, hs⟩) T with h3 | h3
    · have h4 := h1 _ h3
      rw [e] at h4
      rw [show d.run s = c.run (φ.symm ⟨s, hs⟩ : I) from h4]
      exact ⟨_, (φ.symm ⟨s, hs⟩).2, rfl⟩
    · have h4 := (h2 _ h3).2
      rw [e] at h4
      exact absurd hx h4

/-- A pocket with its chart normalized at the point `z`. -/
def Marked (c : Curve) (z : ℂ) (q : Pocket) : Prop := q.ofChord c ∧ ∃ w ∈ H, ‖w‖ = 1 ∧ q.chart (pt w) = pt z

theorem Marked.at {z : ℂ} {q : Pocket} (hc : N5_3Fin.Good c) (h : Marked c z q) : S41.MarkedAt c z q.side q.chart := by
  obtain ⟨p, hp, -, hF⟩ := P289.piece_of_pocket hc h.1
  exact ⟨p, hp, hF, h.2⟩

theorem dom_mem {q : Pocket} (hq : q.ofChord c) {w : ℂ} (hw : w ∈ H) : q.chart (pt w) ∈ onSphere q.dom :=
  hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hw)

theorem exists_marked {z : ℂ} (hc : N5_3Fin.Good c) (hz : z ∈ H) (hn : pt z ∉ c.trace) : ∃ q, Marked c z q := by
  have hz' : pt z ∈ half \ c.trace := ⟨mem_image_of_mem pt hz, hn⟩
  obtain ⟨q, hq, e⟩ := S28C3.comp_pocket hc ⟨pt z, hz', rfl⟩
  have h1 : pt z ∈ onSphere q.dom := e ▸ mem_connectedComponentIn hz'
  obtain ⟨_, ⟨w, hw, rfl⟩, hwz⟩ := hq.2.2.2.2.1.1.1.1.2.2.1.surjOn h1
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by rw [h] at hw; exact lt_irrefl (0 : ℝ) hw
  obtain ⟨p, hp, -, -, he⟩ := N5_3Fin.exists_dil hq hw0
  have hv : ((‖w‖⁻¹ : ℝ) : ℂ) * w ∈ H := by
    show 0 < (((‖w‖⁻¹ : ℝ) : ℂ) * w).im
    rw [Complex.im_ofReal_mul]; exact mul_pos (inv_pos.2 hw0) hw
  refine ⟨p, hp, _, hv, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hw0.le), inv_mul_cancel₀ hw0.ne']
  · rw [he (subset_closure (mem_image_of_mem pt hv)), Function.comp_apply, ← hwz]
    congr 1
    show pt ((‖w‖ : ℂ) * (((‖w‖⁻¹ : ℝ) : ℂ) * w)) = pt w
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ (by exact_mod_cast hw0.ne')]

theorem frontier_dom {q : Pocket} (hq : q.ofChord c) : frontier (points q.dom) ⊆ Hᶜ ∪ c.finiteTrace := by
  have h1 : IsClosed (Hᶜ ∪ c.finiteTrace) :=
    (QuantumZipper.isOpen_H.isClosed_compl).union ((N9_8.isClosed_trace c).preimage OnePoint.continuous_coe)
  refine N48_4Fin.frontier_comp h1 ?_
  rw [compl_union, compl_compl, ← sdiff_eq]
  exact hq.2.2.2.1

/-- **A bounded pocket is kept.** -/
theorem Agree.pocket (h : Agree r c d) (hc : N5_3Fin.Good c) (hd : N5_3Fin.Good d) {q : Pocket} (hq : q.ofChord c)
    (hb : Bornology.IsBounded (points q.dom)) (hr : closure (points q.dom) ⊆ ball 0 r) :
    ∃ p : Pocket, p.ofChord d ∧ p.side = q.side ∧ p.chart = q.chart := by
  have htr := fun x hx => h.trace_iff (x := x) hx
  obtain ⟨φ, T, h1, h2⟩ := h
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := id hq
  have hcl : closure (onSphere q.dom) = pt '' closure (points q.dom) := S31B3.shut_no_pole hb
  let a : I := ⟨q.first, q0, q1.le.trans q2⟩
  let b : I := ⟨q.last, q0.trans q1.le, q2⟩
  have hab : a < b := q1
  have hrun : ∀ u : I, a ≤ u → u ≤ b → d.run (φ u) = c.run u := fun u hu hu' => by
    refine h1 u (le_of_lt (not_le.1 fun h3 => (h2 u h3).1 ?_))
    have h4 := ((S12G.pocket_shape hc hq).times u u.2).2 ⟨hu, hu'⟩
    rw [hcl] at h4
    exact image_mono hr h4
  have hφ : φ a < φ b := φ.strictMono hab
  have harc : (d.part (φ a) (φ b)).openTrace = (c.part q.first q.last).openTrace := by
    rw [N15_1.openTrace_part' hd.1 (φ a).2.1 hφ (φ b).2.2, N15_1.openTrace_part' hc.1 q0 q1 q2]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs1 : s ∈ I := ⟨(φ a).2.1.trans hs.1.le, hs.2.le.trans (φ b).2.2⟩
      have e : φ (φ.symm ⟨s, hs1⟩) = ⟨s, hs1⟩ := φ.apply_symm_apply _
      have l1 : a < φ.symm ⟨s, hs1⟩ := by rw [← φ.lt_iff_lt, e]; exact hs.1
      have l2 : φ.symm ⟨s, hs1⟩ < b := by rw [← φ.lt_iff_lt, e]; exact hs.2
      have := hrun _ l1.le l2.le
      rw [e] at this
      exact ⟨_, ⟨l1, l2⟩, this.symm⟩
    · rintro ⟨s, hs, rfl⟩
      have hs1 : s ∈ I := ⟨q0.trans hs.1.le, hs.2.le.trans q2⟩
      exact ⟨φ ⟨s, hs1⟩, ⟨φ.strictMono (show a < ⟨s, hs1⟩ from hs.1), φ.strictMono (show (⟨s, hs1⟩ : I) < b from hs.2)⟩,
        hrun ⟨s, hs1⟩ hs.1.le hs.2.le⟩
  have hsub : points q.dom ⊆ H \ c.finiteTrace := by
    obtain ⟨z, -, e⟩ := q3
    rw [e]; exact connectedComponentIn_subset _ _
  have hin : ∀ z ∈ closure (points q.dom), (z ∈ c.finiteTrace ↔ z ∈ d.finiteTrace) := fun z hz => htr _ (mem_image_of_mem pt (hr hz))
  have hcomp : IsComp (H \ d.finiteTrace) (points q.dom) := by
    refine N48_4Fin.isComp_of q.dom.2 ?_ (fun z hz => ⟨(hsub hz).1, fun h3 => (hsub hz).2 ((hin z (subset_closure hz)).2 h3)⟩) ?_
    · obtain ⟨z, hz, e⟩ := q3
      rw [e]; exact isConnected_connectedComponentIn_iff.2 hz
    · refine disjoint_left.2 fun z hz hz' => ?_
      rcases frontier_dom hq hz with h3 | h3
      · exact h3 hz'.1
      · exact hz'.2 ((hin z hz.1).1 h3)
  have ea : d.run (φ a) = c.run q.first := hrun a le_rfl hab.le
  have eb : d.run (φ b) = c.run q.last := hrun b hab.le le_rfl
  refine ⟨⟨q.side, φ a, φ b, q.dom, q.chart, q.arg⟩, ⟨(φ a).2.1, hφ, (φ b).2.2, hcomp, ?_, q5, ?_, q7.trans harc.symm,
    N79_1PrefixLine.simple_part hd.1 (φ a).2 (φ b).2 hφ, q9⟩, rfl, rfl⟩
  · show StripChart q.chart (onSphere q.dom) (d.run (φ a)) (d.run (φ b))
    rw [ea, eb]; exact q4
  · refine disjoint_left.2 fun x hx hx' => disjoint_left.1 q6 hx ((htr x ?_).2 hx')
    have : x ∈ closure (onSphere q.dom) := N6_6Region.base_closure hq hx
    rw [hcl] at this
    exact image_mono hr this

end CriticalFK.P434
