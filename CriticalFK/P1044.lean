import CriticalFK.P1044Fine
import CriticalFK.P1044Time
import CriticalFK.P1030
import CriticalFK.P983Plan

/-! P1044: `P983.Gap3`, both remaining disks after a fork have their intrinsic boundary measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1044
open S05 S07 P933
open MoT.Anc6 (ofStrip)
open P100 (state Fine2)
open P470 (Fine Par)

/-- A remaining disk is the disk of its field. -/
theorem state_intr {d : MarkedD} {g : Geometry} {r : ℝ≥0} (H : Fine (ofStrip 2 (state 2 d g r).1.1.1)) :
    P231.Intr (state 2 d g r).1.1 := fine_intr H

/-- **Fineness passes to the linked exploration.** -/
theorem par_fine {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}
    (P : Par f φ d d' g g' x₀ X X') {r : ℝ≥0} (hr : x₀ ≤ r) (hr' : (r : ℝ≥0∞) < X)
    (H : Fine (ofStrip 2 (state 2 d g r).1.1.1)) : Fine (ofStrip 2 (state 2 d' g' (φ r)).1.1.1) := by
  have hF := P100.target_chart P.marks P.fin.gen r
  have hF' := P100.target_chart P.marks' P.fin'.gen (φ r)
  have hU := P100.target_sub d g P.marks P.fin.fair r
  have hU' := P100.target_sub d' g' P.marks' P.fin'.fair (φ r)
  obtain ⟨θ, hθ⟩ := P470.chart_comp P.cht hF hF' hU' (P.dom r hr hr').symm
  exact (P470.fine_corr (θ := θ) H
    (P470.field_comp P.cht (P100.target_sub d g P.marks P.fin.fair x₀) hF hU hF' hU' P.field hθ)).1

/-- One sample. -/
theorem intr_of {z : Split} {c : ℝ} {a : S07.Side} {u : ℝ} {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (K : ForkClocks D) (hd : P112.Marks w.1) (hg : Fine2 (inputGeometry c w))
    (he : P112.Marks (redirectDisk z a u w)) (hh : Fine2 (redirectGeometry z c a u w))
    (hk : Fine2 (childGeometry c a u w t D.ch))
    (hR : FineRest (redirectDisk z a u w) (redirectGeometry z c a u w)) :
    ∀ᵐ s : ℝ, 0 < s → (s.toNNReal : ℝ≥0∞) < duration 2 (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) →
      P231.Intr (P983.parentState D s.toNNReal).1.1 ∧ P231.Intr (P983.childState D s.toNNReal).1.1 := by
  have P := P1030.fork_par D hd hg he hh hk
  have hT := (measurePreserving_add_left (volume : Measure ℝ) (t : ℝ)).quasiMeasurePreserving.ae hR
  filter_upwards [hT] with s h1 hs hl
  have e : ((t : ℝ) + s).toNNReal = t + s.toNNReal := by
    rw [Real.toNNReal_add t.coe_nonneg hs.le, Real.toNNReal_coe]
  rw [e, P983.complete_tail D K (Real.toNNReal_pos.2 hs) hl, P983.duration_tail D K, ENNReal.coe_add] at h1
  have h2 := h1 ((ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).2 hl)
  refine ⟨state_intr h2, ?_⟩
  have h3 := par_fine P (le_add_of_nonneg_right zero_le) ENNReal.coe_lt_top h2
  rw [add_tsub_cancel_left, mul_div_cancel₀ _ D.rate_pos.ne'] at h3
  exact state_intr h3

/-- The only hypothesis is the named statement `S44.Q13_fresh`, used for the regularity of the child (`P1030.ae_child`). -/
theorem Gap3_of (hf : CriticalFK.S44.Q13_fresh) : CriticalFK.P983.Gap3 := by
  intro H h z hz c a u hu huz
  filter_upwards [P1030.ae_parent H h hz c, P1030.ae_redirect H h hz c a u hu huz, P1030.ae_child H hf h hz c a u,
    redirect_rest H h hz c a u hu huz] with w h1 h2 h3 h5
  intro t _ D K
  have hm := P1030.child_marks D h1.1 h1.2.1 h2.1 h2.2.1
  have hneg : D.raw.positive = false := by
    have := D.negative
    rw [D.pinched] at this; exact this
  have h4 := h3 D.index D.raw D.raw_eq hneg
  dsimp only at h4
  rw [← D.pinched, D.time_eq] at h4
  exact intr_of D K h1.1 h1.2.1 h2.1 h2.2.1 (h4 hm).1 h5

end CriticalFK.P1044
