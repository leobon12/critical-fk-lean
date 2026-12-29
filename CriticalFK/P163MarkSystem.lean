import CriticalFK.P166Family
import CriticalFK.P165Corner
import CriticalFK.S08StatementsPeeling

/-! The countable path and jump tests for a single fresh route. Outside the
positive quadrant a harmless point mass makes the auxiliary kernel total. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

def positiveCorner (z : ℝ × ℝ) : Measure S07.CornerPath :=
  if z ∈ F04.positiveQuadrant then S07.cornerLaw z else Measure.dirac emptyCorner

lemma positiveCorner_eq {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    positiveCorner z = S07.cornerLaw z := by simp only [positiveCorner, if_pos hz]

lemma positiveCorner_prob (h : S07.L5_1) (z : ℝ × ℝ) :
    IsProbabilityMeasure (positiveCorner z) := by
  unfold positiveCorner
  split_ifs with hz
  · exact (h.2 z hz).1.1
  · infer_instance

lemma measurable_positiveCorner (h : S07.L5_1) : Measurable positiveCorner :=
  Measurable.ite F04.measurableSet_positiveQuadrant (P165.measurable_cornerLaw h) measurable_const

def singleCell (τ : ℕ) (v : S07.CornerPath) : ℕ :=
  P166.famCell (J := Unit) τ (fun _ => v)

def singleRel (τ : ℕ) (P : ℝ) (b : SideLengths) (w : PeelingSequence) (i : ℕ) : Prop :=
  P166.famRel (J := Unit) τ P (fun _ => b) (fun _ => w) i

lemma measurable_singleCell (τ : ℕ) : Measurable (singleCell τ) :=
  (P166.measurable_famCell τ).comp (Measurable.of_eval fun _ : Unit => measurable_id)

lemma measurableSet_singleRel (τ : ℕ) (P : ℝ) (b : SideLengths) (i : ℕ) :
    MeasurableSet {w | singleRel τ P b w i} :=
  (P166.measurableSet_famRel τ P (fun _ : Unit => b) i).preimage
    (Measurable.of_eval fun _ : Unit => measurable_id)

lemma singleRel_iff {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) {b : ℕ → SideLengths}
    {w : ℕ → PeelingSequence} {v : S07.CornerPath} :
    (∀ τ, ∀ᶠ n in atTop, singleRel τ (P n) (b n) (w n) (singleCell τ v)) ↔
      MarkedPreterminal P b w v := by
  have H := P166.famRel_iff (J := Unit) hP (b := fun n _ => b n)
    (w := fun n _ => w n) (v := fun _ => v)
  simpa only [singleRel, singleCell, forall_const] using H

def routeSys (h1 : S07.L5_1) (h2 : S08.L5_10b) :
    P166.Sys PeelingSequence S07.CornerPath SideLengths (ℝ × ℝ) where
  κ := peelingSequenceLaw
  κ' := positiveCorner
  prob := fun b => (h2.2.2.1 b).1
  prob' := positiveCorner_prob h1
  meas' := measurable_positiveCorner h1
  cell := singleCell
  cell_meas := measurable_singleCell
  rel := singleRel
  rel_meas := measurableSet_singleRel
  Conv := ConvergingStarts
  sub := fun hι h => ⟨fun _ => h.1 _, h.2.1.comp hι.tendsto_atTop, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1.comp hι.tendsto_atTop, h.2.2.2.2.2.comp hι.tendsto_atTop⟩

lemma routeSys_marked (h1 : S07.L5_1) (h2 : S08.L5_10b)
    {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) {b : ℕ → SideLengths}
    {w : ℕ → PeelingSequence} {v : S07.CornerPath} :
    (routeSys h1 h2).Marked P b w v ↔ MarkedPreterminal P b w v := singleRel_iff hP

theorem measurableSet_marked (h1 : S07.L5_1) (h2 : S08.L5_10b)
    {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) (b : ℕ → SideLengths) :
    MeasurableSet {x : (ℕ → PeelingSequence) × S07.CornerPath |
      MarkedPreterminal P b x.1 x.2} := by
  simpa only [routeSys_marked h1 h2 hP] using (routeSys h1 h2).measurableSet_marked P b

theorem routeSys_approx (h1 : S07.L5_1) (h2 : S08.L5_10b)
    (H : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) :
    (routeSys h1 h2).Approx := by
  apply P166.Sys.approx_of_coupling
  intro P b z hs
  obtain ⟨ι, hι, μ, hμ, hw, hv, hc⟩ := H P b z hs
  refine ⟨ι, hι, μ, hμ, hw, ?_, ?_⟩
  · change μ.map Prod.snd = positiveCorner z
    rw [positiveCorner_eq ⟨hs.2.2.1, hs.2.2.2.1⟩]
    exact hv
  · exact hc.mono fun x hx => (routeSys_marked h1 h2 (fun n => hs.1 (ι n))).2 hx

#print axioms measurableSet_marked
#print axioms routeSys_approx
end CriticalFK.P163
