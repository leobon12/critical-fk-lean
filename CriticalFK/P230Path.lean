import CriticalFK.P230Good
import CriticalFK.S44Bridge
import CriticalFK.P228Geometry
import CriticalFK.P229ClockMain
import CriticalFK.S07StatementsContinuations
import CriticalFK.S11StatementsClocks

/-! P230, path clause: almost every critical cut is good; hence the branch in the common field
is rescaled by a constant shift of the Liouville field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S05 S07 S11

/-- A sample whose run may be rescaled. -/
structure Good (d : MarkedD) (g : Geometry) : Prop where
  marks : P112.Marks d
  fair : P100.Fair g
  key : Key d g

theorem Good.run {a : ℝ} {d d' : MarkedD} {g : Geometry} (hd : Good d g) (h : Shifted a d d') :
    RunScaled (fac a) (cutReadout 2 (d, g)) (cutReadout 2 (d', g)) :=
  h.run hd.marks hd.fair hd.key

theorem Good.shift {a : ℝ} {d d' : MarkedD} {g : Geometry} (hd : Good d g) (h : Shifted a d d') :
    Good d' g := ⟨h.marks hd.marks, hd.fair, h.key' hd.marks hd.fair hd.key⟩

theorem kappa_two : kappa 2 = 4 := by norm_num [kappa]

theorem ae_fair (h : S44.CritMap_exists) : ∀ᵐ g ∂S44.critLaw, P100.Fair g :=
  S44.critLaw_fair h

theorem branchLaw_sfinite : SFinite S44.critLaw := by
  have := S44.critLaw_prob
  infer_instance

/-- What P5.3 and the clock readout say about one critical cut. -/
structure Read (d : MarkedD) (g : Geometry) : Prop where
  matched : MatchedJumps (cutReadout 2 (d, g))
  uniform : ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 d g →
    UniformClock (branchPath (cutReadout 2 (d, g))) T
  late : Late d g

theorem ae_read (h1 : S07.P5_3) (h2 : S04.L4_4_limit) (h3 : S44.CritMap_exists) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ p ∂cutLaw z, P112.Marks p.1 ∧ P100.Fair p.2 ∧ Read p.1 p.2 := by
  have hs : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have h := h1 (z.1 + z.2) (z.1 / (z.1 + z.2)) hs (div_pos hz.1 hs)
    ((div_lt_one hs).2 (by linarith [hz.2]))
  have ez : ((z.1 + z.2) * (z.1 / (z.1 + z.2)), (z.1 + z.2) * (1 - z.1 / (z.1 + z.2))) = z := by
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp
    ring
  simp only [ez] at h
  obtain ⟨hread, hlaw, hev⟩ := h
  have hbp : AEMeasurable (fun p => branchPath (cutReadout 2 p)) (cutLaw z) :=
    hread.2.1.comp_aemeasurable hread.1
  have c1 : ∀ᵐ v ∂cornerLaw z, (0 < v.1 ∧ v.1 < ⊤) ∧
      ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → UniformClock v T := by
    filter_upwards [(P229.cornerLaw_spec hz).2.2.1, P229.U6_clockReadout_of z hz] with v a b
    exact ⟨⟨a.2.1, a.2.2.1⟩, b.1⟩
  rw [← hlaw.2.1] at c1
  have c2 := ae_of_ae_map hbp c1
  have := branchLaw_sfinite
  have c3 : ∀ᵐ p ∂cutLaw z, P100.Fair p.2 := by
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun g => P100.Fair g) ?_
    exact ae_fair h3
  have c4 : ∀ᵐ p ∂cutLaw z, P112.Marks p.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((P228.ae_parent h2 hz).mono fun d hd => hd.marks)
  filter_upwards [hev, c2, c3, c4] with p a1 a2 a3 a4
  exact ⟨a4, a3, a1.2.2.2.2.1, a2.2,
    late_of a4 a3 a1.2.2.2.2.1 a2.2 a2.1.1 a2.1.2 a1.2.2.1⟩

theorem Read.good {d : MarkedD} {g : Geometry} (h : Read d g) (hd : P112.Marks d)
    (hg : P100.Fair g) : Good d g := ⟨hd, hg, key_of h.matched h.uniform h.late⟩

/-- **U6.weylLength, path.** From P5.3 (measurable readout, path law, matched jumps, simple
trunk), P5.7 (the first conjunct: the branch in the field has the law of the cut), L4.4 (the
disk has its perimeter), L5.6a (the branch is measurable); the clock readout is `P229.U6_clockReadout_of`. -/
theorem U6_weylLength_path_of (h1 : CriticalFK.S07.P5_3) (h2 : CriticalFK.S07.P5_7)
    (h3 : CriticalFK.S04.L4_4_limit) (h4 : CriticalFK.S44.CritMap_exists) : CriticalFK.S11.U6_weylLength_path := by
  intro z hz c a
  have h := ae_read h1 h3 h4 hz
  have hc := h2.1 z hz c
  rw [← hc.2.2.2.1] at h
  filter_upwards [ae_of_ae_map hc.2.2.1 h] with w hw
  have hg : Good w.1 (signedExploration c w.1.1.2 w.1.2 w.2).geometry := hw.2.2.good hw.1 hw.2.1
  have hr := hg.run (Shifted.of a w.1 (S04.diskState 2 (IGBlueprint.shift w.1.1.1.1 a)) rfl)
  dsimp only
  rw [fac_mk]
  exact ⟨hr.path.1, fun t _ => ⟨hr.path.2 t, hr.trunk t⟩⟩

end CriticalFK.P230
