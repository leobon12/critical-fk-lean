import CriticalFK.P928Plan
import CriticalFK.P474AuxFields
import CriticalFK.P474TameGeometry
import CriticalFK.P474MixtureInputs
import CriticalFK.P463Transport

/-! The seed of a post launch at a random time. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P976
open S05 S07 P474

/-- Fallback seed, parent seed, time, fresh label. -/
abbrev PostInput := BranchSeed × BranchSeed × ℝ≥0 × ℝ

/-- The seed of the launch into one remaining component. -/
def launchSeed (p : BranchSeed) (c : Component S05.D) (u : ℝ) : BranchSeed :=
  (freshMarked c.disk u, p.2.1, pullAdd dWin c.chart (fun _ => 0) p.2.2)

def geoOf (p : BranchSeed) : Geometry := S44.geo p.2.1 p.1.1.2 p.1.2 p.2.2

def postSeed (w : PostInput) : BranchSeed :=
  if (w.2.2.1 : ℝ≥0∞) < duration 2 w.2.1.1 (geoOf w.2.1) then
    launchSeed w.2.1 (stateAt 2 w.2.1.1 (geoOf w.2.1)
      (completeAt 2 w.2.1.1 (geoOf w.2.1) w.2.2.1)) w.2.2.2
  else w.1

theorem seed_postStep (b : BranchSeed) {s : LaunchState} (hs : Shaped s) (t : ℝ≥0) (u : ℝ) :
    stateSeed (P928.postStep b s t u) = postSeed (b, stateSeed s, t, u) := by
  have hr : s.branch.exploration.remaining t =
      if (t : ℝ≥0∞) < duration 2 (stateSeed s).1 (geoOf (stateSeed s)) then
        some (stateAt 2 (stateSeed s).1 (geoOf (stateSeed s))
          (completeAt 2 (stateSeed s).1 (geoOf (stateSeed s)) t)) else none := by
    rw [shaped_seed hs]
    rfl
  unfold P928.postStep postSeed
  rw [hr]
  dsimp only
  split_ifs <;> rfl

def good : Set PostInput := {w | P112.Marks w.2.1.1}

theorem measurableSet_good : MeasurableSet good :=
  P474.measurableSet_marks.preimage measurable_snd.fst.fst

def samples : TameSamples good where
  disk w := w.val.2.1.1
  geo w := geoOf w.val.2.1
  disk_meas := measurable_subtype_coe.snd.fst.fst
  geo_meas := (P474.measurable_geo P463.Q13_transport_of).comp
    (measurable_subtype_coe.snd.fst.snd.fst.prodMk
      (measurable_subtype_coe.snd.fst.fst.fst.snd.prodMk
        (measurable_subtype_coe.snd.fst.fst.snd.prodMk
          measurable_subtype_coe.snd.fst.snd.snd)))
  marks w := w.property
  tame w := by
    change P103.Tame (S44.signedExploration _ _ _ _).geometry
    rw [S44.geometry_eq _ _ _ _ w.property]
    exact ⟨(S44.steady_crit _).1, S44.half_crit _⟩

/-- At a measurable capacity time every coordinate of the seed is measurable. -/
theorem launchSeed_meas {T : good → ℝ≥0} (hT : Measurable T) :
    Measurable fun w : good => launchSeed w.val.2.1
      (stateAt 2 w.val.2.1.1 (geoOf w.val.2.1) (T w)) w.val.2.2.2 := by
  have hd := samples.postDisk_meas 2 hT
  have hs := samples.tipPrime_meas
    (fun w => (S44.steady_signed _ _ _ _).2.2.1) hT
  have hJ := (samples.targetRegion hT).pullAux_meas
    (J := fun w => w.val.2.1.2.2) measurable_subtype_coe.snd.fst.snd.snd
  simp only [samples.targetRegion_eq hT] at hJ
  exact (P474.measurable_fresh.comp
    ((hd.prodMk hs).prodMk measurable_subtype_coe.snd.snd.snd)).prodMk
    (measurable_subtype_coe.snd.fst.snd.fst.prodMk hJ)

theorem good_aemeasurable (μ : Measure good) [IsFiniteMeasure μ] :
    AEMeasurable (fun w : good => postSeed w.val) μ := by
  have ht : Measurable fun w : good => w.val.2.2.1 := measurable_subtype_coe.snd.snd.fst
  have hC := samples.complete_aemeasurable 2 μ ht
  have hζ := samples.duration_aemeasurable 2 μ
  have hm : Measurable fun w : good =>
      if (w.val.2.2.1 : ℝ≥0∞) < hζ.mk _ w then
        launchSeed w.val.2.1 (stateAt 2 w.val.2.1.1 (geoOf w.val.2.1) (hC.mk _ w)) w.val.2.2.2
      else w.val.1 :=
    Measurable.ite (measurableSet_lt ht.coe_nnreal_ennreal hζ.measurable_mk)
      (launchSeed_meas hC.measurable_mk) measurable_subtype_coe.fst
  apply hm.aemeasurable.congr
  filter_upwards [hC.ae_eq_mk, hζ.ae_eq_mk] with w hw hz
  rw [← hw, ← hz]
  rfl

/-- Bad marks: the geometry is empty, its lifetime is zero, and the fallback is returned. -/
theorem postSeed_bad {w : PostInput} (hw : w ∉ good) : postSeed w = w.1 := by
  have h' : ¬ S44.GoodMarks w.2.1.1.1.2 w.2.1.1.2 := hw
  have hg : geoOf w.2.1 = emptyGeometry := by
    simp [geoOf, S44.geo, S44.signedExploration, S44.signedExplorationFamily, h']
  have hd := P474.no_tours_duration 2 w.2.1.1 (g := emptyGeometry) (fun _ => rfl)
  rw [postSeed, hg, hd, ite_eq_right not_lt_zero]

theorem postSeed_aemeasurable (μ : Measure PostInput) [IsFiniteMeasure μ] :
    AEMeasurable postSeed μ := by
  have hg : AEMeasurable postSeed (μ.restrict good) :=
    (aemeasurable_restrict_iff_comap_subtype measurableSet_good).2 (good_aemeasurable _)
  have hb : AEMeasurable postSeed (μ.restrict goodᶜ) := by
    refine measurable_fst.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_good.compl] with w hw
    exact (postSeed_bad hw).symm
  have h := aemeasurable_union_iff.2 ⟨hg, hb⟩
  simpa only [union_compl_self, Measure.restrict_univ] using h

theorem Gap2_of : CriticalFK.P928.Gap2 := by
  intro _ X _ μ hμ b s t u hb hS hs ht hu
  have hp : AEMeasurable (fun x => ((b x, stateSeed (s x), t x, u x) : PostInput)) μ :=
    hb.prodMk (hs.prodMk (ht.prodMk hu))
  have h := (postSeed_aemeasurable (μ.map _)).comp_aemeasurable hp
  convert h using 1
  funext x
  exact seed_postStep (b x) (hS x) (t x) (u x)

end CriticalFK.P976
