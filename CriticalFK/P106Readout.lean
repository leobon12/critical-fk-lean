import CriticalFK.P106Atoms
import CriticalFK.P100ProductLaw
import CriticalFK.S05Statements5

/-! P106: the marked output is measurable, and `TailReadout`. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P106
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)

/-- The explicit tail chart, for every branch. -/
def tn (q : Geometry × ℝ≥0) (u : ℂ) : ℂ := Complex.log (fwdMapInv (Wr q.1) q.2 (Complex.exp u))

theorem tn_eq {g : Geometry} (hg : Gen g) (s : ℝ≥0) : tn (g, s) = tc g s := by
  unfold tn tc; rw [Wr_eq hg.ok]

theorem tn_conf (q : Geometry × ℝ≥0) : Conf (tn q) quantumStrip quantumStrip := by
  have h := conf q.1 q.2
  have h1 : Conf (fwdMapInv (Wr q.1) q.2) hWin hWin := by
    have e : points hWin = H := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; exact h.1
    · rw [e]; exact h.2.injOn
    · rw [e]; exact fun z hz => (h.2.mapsTo hz).1
  exact S06P9.conf_log.comp (h1.comp S06P9.conf_exp)

theorem tn_meas {u : ℂ} (hu : u ∈ points quantumStrip) : Measurable fun q => tn q u :=
  Complex.measurable_log.comp
    (minv_meas (Ω := Geometry × ℝ≥0) measurable_fst measurable_snd measurable_const fun _ => exp_mem hu)

theorem remaining_eq {g : Geometry} (hg : Gen g) (γ : ℝ) (h : S04.StripField) (t : ℝ≥0) :
    remainingStrip γ h g t = chg γ quantumStrip (tn (g, CA γ t (h, g))) h := by
  unfold remainingStrip
  refine S03S2.chg_congr' γ ?_ h
  rw [tn_eq hg, ← CA_eq hg]
  exact tailChart_eq γ h hg t

theorem remaining_ae {P : Measure S04.StripField} {β : Measure Geometry} [SFinite P] [IsFiniteMeasure β]
    (hF : ∀ᵐ g ∂β, Fine g) (γ : ℝ) (t : ℝ≥0) :
    AEMeasurable (fun p : S04.StripField × Geometry => remainingStrip γ p.1 p.2 t) (P.prod β) := by
  have h1 : Measurable fun q : S04.StripField × (Geometry × ℝ≥0) => chg γ quantumStrip (tn q.2) q.1 :=
    MoT.S05M6.measurable_chg_family γ (U := quantumStrip) (V := quantumStrip) (F := tn) tn_conf fun z hz => tn_meas hz
  have h2 : AEMeasurable (fun p : S04.StripField × Geometry => (p.1, (p.2, CA γ t p))) (P.prod β) :=
    measurable_fst.aemeasurable.prodMk (measurable_snd.aemeasurable.prodMk
      (CA_meas γ t (fun n => positive_meas (ct_meas _)) _))
  refine (h1.comp_aemeasurable h2).congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P) (ν := β)).ae hF] with p hp
  exact (remaining_eq hp.1 γ p.1 t).symm

theorem output_ae {P : Measure Lift} {β : Measure Geometry} [SFinite P] [IsFiniteMeasure β]
    (hF : ∀ᵐ g ∂β, Fine g) (γ : ℝ) (t : ℝ≥0) : AEMeasurable (stripOutput γ t) (P.prod β) := by
  have h : AEMeasurable (fieldOutput γ t) ((P.map liftField).prod β) :=
    (observed_ae hF γ t).prodMk (remaining_ae hF γ t)
  have e : (P.map liftField).prod β = (P.prod β).map (Prod.map liftField id) := by
    have := Measure.map_prod_map P β P105.meas_liftField measurable_id
    rwa [Measure.map_id] at this
  rw [e] at h
  exact h.comp_measurable (P105.meas_liftField.prodMap measurable_id)

/-- **The marked output is measurable, and the tail chart exists and leads the tip to the left end.** -/
theorem TailReadout_of (h1 : CriticalFK.S05.U4_4_exploration) : CriticalFK.S05.TailReadout := by
  intro γ hγ t
  have hF := ae_fine h1 hγ
  have hP : IsProbabilityMeasure (branchLaw (kappa γ)) := (h1.2.2 γ hγ).2.1
  refine ⟨output_ae hF γ t, ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := sigmaD γ) (ν := branchLaw (kappa γ))).ae hF] with p hp _
  exact tailChart_spec γ (liftField p.1) hp.1 t

end CriticalFK.P106
#print axioms CriticalFK.P106.TailReadout_of
