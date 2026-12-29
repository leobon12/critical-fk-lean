import CriticalFK.S49Statements1
import CriticalFK.S49Statements3
import CriticalFK.S01StatementsLimit
import CriticalFK.S01StatementsLocalLaws
import CriticalFK.P612CutUnique
import CriticalFK.P617Flip
import CriticalFK.P601

/-! P617: proof interfaces for inversion, area, and the perimeter mixture. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P617
open S49 ST3

def FlipReadout (J : Measure (Rec deletedPlane))
    (T : Rec deletedPlane → Rec deletedPlane) : Prop :=
  Measurable T ∧ ∀ᵐ r ∂J,
    Flipped r (T r) ∧
    (T r).1.1.2 = flipLoops r.1.1.2 ∧
    (T r).1.2 = r.1.2.map Lib.SphereTopology.invertHomeo ∧
    LoopHole deletedPlane pole (T r).1.1.1 (T r).1.1.2 (T r).1.2
      (T r).2.1 (T r).rim (T r).core

def cutWeight (r : Rec deletedPlane) : ℝ≥0∞ :=
  (gauge r.rim.core.1 / gaugeMass (perim 2 r.rim.core.1).toReal) *
  (gauge r.core.1 / gaugeMass (perim 2 r.core.1).toReal)

def perimeterMix (J : Measure (Rec deletedPlane)) : Measure ℝ :=
  (J.withDensity cutWeight).map (fun r => (perim 2 r.core.1).toReal)

def PositiveLocallyFinite (κ : Measure ℝ) : Prop :=
  κ ≠ 0 ∧ κ (Iic 0) = 0 ∧ ∀ a b : ℝ, 0 < a → κ (Icc a b) < ⊤

/-- Validate the explicit measurable inverse cut in P617Flip.lean.
Use P613.ringChart_inv and P613.inverse_edge_sphere for the charts,
P617.sphere_side_masses for outer finiteness, and chg composition.
Transport reversed labels and CircleLength as well. -/
def Gap1 : Prop := S49.E1_twoEnded → ∀ J, SphereCut J →
  ∀ᵐ r ∂J, LoopHole deletedPlane pole (flipRecord r).1.1.1
    (flipRecord r).1.1.2 (flipRecord r).1.2 (flipRecord r).2.1
    (flipRecord r).rim (flipRecord r).core

/-- Transport counting and uniform roots through a supplied flip readout.
Use ST3.mapCollection_spec for occurrences and the opposite labels in
LoopHole.match_len; use P612.root_integral_eq for chart choices. Use
WholePlaneMobius and LoopNames to exclude loops through the poles
before transporting the counted measure. -/
def Gap2 : Prop := S49.E1_twoEnded → S43.WholePlaneMobius →
  S49.LoopNames → ∀ J, SphereCut J →
  ∀ T, FlipReadout J T →
    CutLaw deletedPlane pole (twoEnded.map (chg 2 deletedPlane inv))
      (S49.whole.map flipLoops) around (J.map T)

/-- Transfer deterministic Lebesgue-null sets to independent counted loops.
Use S01.U2_5_NullSets on compact exhaustions and S01.L2_5 for finite
total area; pull the result through CutLaw.base. The trace must be shown
Lebesgue-null under the selected loop law. -/
def Gap3 : Prop := S01.L2_5 → S01.U2_5_NullSets →
  ∀ J, SphereCut J → ∀ᵐ r ∂J,
    S41.area 2 r.1.1.1 (flat r.1.2.trace) = 0 ∧ mass 2 r.1.1.1 < ⊤

/-- Add the two chart measures for one deterministic valid cut.
P613.inverse_edge_sphere gives rim radius zero. Use the area pushforwards
in LoopHole and P53.criticalChaos_localMeasure, then the Jordan partition
P615.flat_interior/P615.flat_outer. -/
def Gap4 : Prop := ∀ (r : Rec deletedPlane),
  LoopHole deletedPlane pole r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core →
  S41.area 2 r.1.1.1 (flat r.1.2.trace) = 0 →
  mass 2 r.1.1.1 = mass 2 r.rim.core.1 + mass 2 r.core.1

theorem Gap4_of : Gap4 := area_of_null_seam

/-- Refresh both coordinates after weighting by gauge/gaugeMass.
InsideFree and inversion first give rectangle identities. On compact
perimeter windows the weighted measure is finite, so the monotone-class
extension is justified; remove the positive gauges afterwards.
Use Measure.ext_prod (Mathlib/MeasureTheory/Measure/Prod.lean). -/
def Gap5 : Prop := S49.E3_inversion → S49.E3_area → S49.E1_marks →
  S49.E1_gauge → ∀ J, SphereCut J → InsideFree J →
  PositiveLocallyFinite (perimeterMix J) →
  ∀ G : Core × Core → ℝ≥0∞, Measurable G →
    ∫⁻ r, G (r.rim.core, r.core) ∂J =
      ∫⁻ l, (∫⁻ y, G y ∂(coreLaw l).prod (coreLaw l)) ∂perimeterMix J

/-- Prove compact-window finiteness and nonzero mass of the double gauge.
Use E4_count/E4_bound with a small positive moment, and sum shifted
area windows using E1_twoEnded. E3_area bounds the product of gauges by
1/(1+total area); E1_gauge bounds its denominator on compact lengths.
Positivity uses a nonempty counted loop family. -/
def Gap6 : Prop := S49.E3_area → S49.E1_marks → S49.E1_gauge →
  S49.E1_twoEnded → S49.E4_count → S49.E4_bound →
  ∀ J, SphereCut J → InsideFree J → PositiveLocallyFinite (perimeterMix J)

/-- Shift fields and use uniqueness of the cut law to preserve J.
E1_marks scales each free disk by s^2. Applying the two refresh identities
to the shifted gauges cancels their normalizers and leaves s^4 for the
pushforward of the perimeter measure. -/
def Gap7 : Prop := S49.E3_inversion → S49.E3_area → S49.E1_marks →
  S49.E1_gauge → S49.E1_twoEnded →
  ∀ J, SphereCut J → InsideFree J → ∀ s : ℝ, 0 < s →
    (perimeterMix J).map (fun l => s * l) =
      ENNReal.ofReal (s ^ 4) • perimeterMix J

/-- Classify a locally finite homogeneous measure on positive reals.
Weight by l^4, transport by log, and apply uniqueness of additive Haar
measure on R. Undo exp/log with the change-of-variables formula; nonzero
mass makes the constant positive. Use Measure.isAddLeftInvariant_eq_smul
(Mathlib/MeasureTheory/Measure/Haar/Unique.lean). -/
def Gap8 : Prop := ∀ κ : Measure ℝ, PositiveLocallyFinite κ →
  (∀ s : ℝ, 0 < s → κ.map (fun l => s * l) = ENNReal.ofReal (s ^ 4) • κ) →
  ∃ C : ℝ, 0 < C ∧ κ = (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun l => ENNReal.ofReal (C * l ^ (-5 : ℝ)))

theorem whole_inversion (hM : S43.WholePlaneMobius) (hN : S49.LoopNames) :
    S49.whole.map flipLoops = S49.whole := by
  have he := hM wholeP hN.2.1 0 1 1 0 (by norm_num)
    Lib.SphereTopology.invertHomeo (by
      intro w hw
      have hw' : w ≠ 0 := by simpa using hw
      change invert (pt w) = pt ((0 * w + 1) / (1 * w + 0))
      simpa using Lib.SphereTopology.invert_pt_of_ne hw')
  exact congrArg (fun P : ProbabilityMeasure LoopCollection =>
    (P : Measure LoopCollection)) he

theorem E3_inversion_plan (h1 : Gap1) (h2 : Gap2)
    (hE : S49.E1_twoEnded) (hM : S43.WholePlaneMobius)
    (hN : S49.LoopNames) : S49.E3_inversion := by
  intro J H G hG
  let T := flipRecord
  have hT : FlipReadout J T := ⟨measurable_flipRecord,
    (h1 hE J H).mono fun r hr => ⟨flipped_flipRecord r, rfl, rfl, hr⟩⟩
  have H' := h2 hE hM hN J H T hT
  rw [hE.2.2.2.2.2.2, whole_inversion hM hN] at H'
  have he : J.map T = J := P612.Cut_unique_of deletedPlane pole (Or.inr ⟨rfl, rfl⟩)
    twoEnded S49.whole around (J.map T) J hE.2.1 inferInstance H' H
  have hp : Measurable (fun r : Rec deletedPlane => (r.rim.core, r.core)) := by
    fun_prop [Rec.rim, Rec.core, Rim.core]
  calc
    ∫⁻ r, G (r.rim.core, r.core) ∂J =
        ∫⁻ r, G ((T r).rim.core, (T r).core) ∂J := by
      simpa only [he, Function.comp_apply] using
        (lintegral_map (μ := J) (hG.comp hp) hT.1)
    _ = ∫⁻ r, G (r.core, r.rim.core) ∂J := by
      apply lintegral_congr_ae
      filter_upwards [hT.2] with r hr
      rw [hr.1.sides.1, hr.1.sides.2]

theorem E3_area_plan (h3 : Gap3)
    (hL : S01.L2_5) (hU : S01.U2_5_NullSets) : S49.E3_area := by
  intro J H
  filter_upwards [H.valid, h3 hL hU J H] with r hr hm
  exact ⟨Gap4_of r hr hm.1, hm.2⟩

theorem E3_product_plan (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
    (hI : S49.E3_inversion) (hA : S49.E3_area) (hE : S49.E1_twoEnded)
    (hC : S49.E4_count) (hB : S49.E4_bound) : S49.E3_product := by
  have hM := P601.E1_marks_of
  have hG := P601.E1_gauge_of
  intro J H hF
  have hk := h6 hA hM hG hE hC hB J H hF
  obtain ⟨C, hCpos, hκ⟩ := h8 (perimeterMix J) hk (h7 hI hA hM hG hE J H hF)
  refine ⟨C, hCpos, ?_⟩
  intro G hGmeas
  rw [h5 hI hA hM hG J H hF hk G hGmeas, hκ]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _

#print axioms E3_inversion_plan
#print axioms E3_area_plan
#print axioms E3_product_plan
end CriticalFK.P617
