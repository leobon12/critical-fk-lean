import CriticalFK.P470LinkB
import CriticalFK.P114Born
import CriticalFK.P104Arc

/-! P470, part 21: the side of a region which is cut off, by a marked point on its boundary. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S05 S07 S11 S44
open P112 (Cht Marks)
open P100 (Fine2 Cuts)
open P114 (Ma Hu Off tl)
open MoT.Sk26 (rootAt)
open P106 (Gen drv dom)
open P91 (turn_circleFrom circleFrom_turn)
open S04 (turn circleFrom)
open QuantumZipper (fwdMap)

local notation "ℍₒ" => QuantumZipper.H

/-- Near a boundary point which the trace has not met, a component is the whole disk. -/
theorem near_comp {d : MarkedD} {g : Geometry} (hg : P103.Tame g) {s : ℝ≥0} {U : Set ℂ} (hU : IsComp (complementAt d g s) U) {q : ℂ}
    (hy : q ∈ closure U) (hoff : ∀ t ≤ s, parentTrace d g t ≠ q) : ∃ ε > 0, Metric.ball q ε ∩ Metric.ball 0 1 ⊆ U := by
  have hK : IsCompact (parentTrace d g '' Icc 0 s) := isCompact_Icc.image (P103.parentTrace_continuous d hg)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl q (by rintro ⟨t, ht, e⟩; exact hoff t ht.2 e)
  refine ⟨ε, hε, ?_⟩
  have hSs : Metric.ball q ε ∩ Metric.ball 0 1 ⊆ complementAt d g s := fun z hz => ⟨hz.2, hb hz.1⟩
  obtain ⟨z, hz, hzU⟩ := mem_closure_iff.1 hy _ Metric.isOpen_ball (Metric.mem_ball_self hε)
  exact P112.comp_max hU ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hSs (z := z) ⟨hz, (P112.comp_sub hU hzU).1⟩ hzU

/-- The place on the line in the two coordinates. -/
theorem root_ma {d : MarkedD} (hd : Marks d) (p : ℝ) :
    rootAt d.2 (Ma d p) = (((p + (P101.mid d.1.2 d.2).re) / (P101.mid d.1.2 d.2).im : ℝ) : ℂ) := by
  have h1 := P101.mid_norm d.1.2 d.2
  have h2 := P101.mid_im hd.1 hd.2.1 hd.2.2
  have h3 := P101.mid_sq hd.1 hd.2.1
  unfold Ma P110.Mo rootAt
  set x := d.1.2
  set m := P101.mid x d.2
  rw [← h3]
  have hx : x ≠ 0 := P91.circle_ne hd.1
  have hm : m ≠ 0 := fun h => by rw [h] at h2; exact lt_irrefl _ h2
  have hpm : (p : ℂ) + m ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at this; exact h2.ne' this
  have hq : m.re ^ 2 + m.im ^ 2 = 1 := by
    have := Complex.sq_norm m; rw [h1, Complex.normSq_apply] at this; linarith
  have hi : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
  have hq' : (m.re : ℂ) ^ 2 + (m.im : ℂ) ^ 2 = 1 := by exact_mod_cast hq
  have e : m = m.re + m.im * Complex.I := (Complex.re_add_im m).symm
  have hms : m ^ 2 - 1 = 2 * Complex.I * m.im * m := by
    have hI := Complex.I_sq
    generalize (m.re : ℂ) = a at *
    generalize (m.im : ℂ) = b at *
    rw [e]; linear_combination hq' - b ^ 2 * hI
  have hmp : m ^ 2 + 1 = 2 * m.re * m := by
    have hI := Complex.I_sq
    generalize (m.re : ℂ) = a at *
    generalize (m.im : ℂ) = b at *
    rw [e]; linear_combination hq' * (-1) + b ^ 2 * hI
  have e1 : x * m ^ 2 + x * m * (m * p + 1) / (p + m) = 2 * x * m ^ 2 * (p + m.re) / (p + m) := by
    field_simp; linear_combination hmp
  have e2 : x * m ^ 2 - x * m * (m * p + 1) / (p + m) = 2 * Complex.I * m.im * x * m ^ 2 / (p + m) := by
    field_simp; linear_combination hms
  rw [e1, e2]
  push_cast
  field_simp

theorem root_inj {y z w : ℂ} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : z ≠ y) (h' : w ≠ y) (e : rootAt y z = rootAt y w) : z = w := by
  have : turn y z = turn y w := le_antisymm ((P104.root_le hy hz hw h h').2 (by rw [e])) ((P104.root_le hy hw hz h' h).2 (by rw [e]))
  rw [← circleFrom_turn (x := y) (z := z) hy hz, this, circleFrom_turn (x := y) (z := w) hy hw]

/-- Every other point of the circle is on the line, and the positive half-line is the arc from the source to the target. -/
theorem mark_line {d : MarkedD} (hd : Marks d) {q : ℂ} (hq : ‖q‖ = 1) (hy : q ≠ d.2) (hx : q ≠ d.1.2) :
    ∃ p : ℝ, p ≠ 0 ∧ Ma d p = q ∧ (0 < p ↔ turn d.1.2 q < turn d.1.2 d.2) := by
  have h2 := P101.mid_im hd.1 hd.2.1 hd.2.2
  have hn2 : ‖d.2‖ = 1 := hd.2.1
  have hn1 : ‖d.1.2‖ = 1 := hd.1
  have hne : ∀ p : ℝ, Ma d p ≠ d.2 := fun p => by
    have := P110.mo_ne hd.1 (P101.mid_norm d.1.2 d.2) h2 (z := p) (by simp)
    rwa [P101.mid_sq hd.1 hd.2.1] at this
  set m := P101.mid d.1.2 d.2 with hm
  obtain ⟨p, hp⟩ : ∃ p : ℝ, (p + m.re) / m.im = (rootAt d.2 q).re := ⟨(rootAt d.2 q).re * m.im - m.re, by field_simp; ring⟩
  have e : Ma d p = q := by
    refine root_inj hn2 (P114.ma_real hd p) hq (hne p) hy ?_
    rw [root_ma hd, ← hm, hp, P104.root_real hn2 hq hy, Complex.ofReal_re]
  have e0 : Ma d (0 : ℝ) = d.1.2 := by
    have : m ≠ 0 := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    unfold Ma P110.Mo; rw [← hm]; simp only [Complex.ofReal_zero, mul_zero, zero_add, mul_one]; field_simp
  have hp0 : p ≠ 0 := fun h => hx (by rw [← e, h, e0])
  refine ⟨p, hp0, e, ?_⟩
  rw [P104.arc_seen hn1 hn2 hd.2.2 hq hy, P104.root_le hn2 hn1 hq hd.2.2 hy, ← hp]
  have := root_ma hd 0
  rw [e0, ← hm] at this
  rw [this, Complex.ofReal_re, div_le_div_iff_of_pos_right h2, add_le_add_iff_right]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hp0.symm⟩

/-- **The side of a cut with a marked point on its boundary.** -/
theorem side_mark {d : MarkedD} {g : Geometry} (hd : Marks d) (hg : Gen g) {q₀ q : ℂ} (k : Off d g q₀) (hq : ‖q‖ = 1)
    (hc : q ∈ closure (bornRegion d g q₀)) (hx : q ≠ d.1.2) (hy : q ≠ d.2)
    (hoff : ∀ t ≤ (birthTime d g q₀).toNNReal, parentTrace d g t ≠ q)
    (hf : ¬ ∃ n a, g.excursion n = some (a, (birthTime d g q₀).toNNReal)) :
    birthSide d g q₀ = true ↔ ¬ turn d.1.2 q < turn d.1.2 d.2 := by
  obtain ⟨p, hp0, e, hp⟩ := mark_line hd hq hy hx
  obtain ⟨ε, hε, hb⟩ := near_comp hg.tame (P149.bornRegion_component k.mem) hc hoff
  obtain ⟨w, hw, -, hwv⟩ := k.probe hd
  have hs := P100.side_free (d := d) (g := g) (q := q₀) hf
  rw [hwv] at hs
  have hpos : (0 : ℝ) < (birthTime d g q₀).toNNReal := by exact_mod_cast k.pos hd hg
  have hfree : ∃ ε > 0, Metric.ball (p : ℂ) ε ∩ ℍₒ ⊆ fwdMap (drv g) 0 '' Hu d (bornRegion d g q₀) := by
    have hcont : ContinuousAt (Ma d) p := (P114.ma_diff hd (z := p) (by simp)).continuousAt
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 hcont ε hε
    refine ⟨δ, hδ, fun z hz => ⟨z, ⟨hz.2, hb ⟨?_, (P114.ma_bij hd).mapsTo hz.2⟩⟩, ?_⟩⟩
    · have := h1 hz.1; rwa [e] at this
    · exact InteractingSLE.Exist.StagedLaw.fwdMap_zero_time hg.drv_zero z
  have hfs := P114.free_sign (P114.tl_trace hg) hg.drv_cont hg.drv_zero (k.cutOff hd hg) le_rfl hpos hp0 hfree hw
  have hne : (𝓝[<] (((birthTime d g q₀).toNNReal : ℝ≥0) : ℝ)).NeBot := inferInstance
  rw [hs, ← hp]
  constructor
  · intro h h0
    obtain ⟨u, h3, h4⟩ := (h.and (hfs.2 h0)).exists
    exact absurd h3 (not_lt.2 h4.le)
  · exact fun h => hfs.1 (lt_of_le_of_ne (not_lt.1 h) hp0)

end CriticalFK.P470
