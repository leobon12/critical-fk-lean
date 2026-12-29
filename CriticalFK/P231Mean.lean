import CriticalFK.P88Mark
import IGBlueprint.Lib.N63_1FinRea
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N27_1Q3
import IGBlueprint.Lib.N9_5FinField

/-! P231: the boundary mean of a disk field is seen from every chart of the disk at once.
`Tr h`: in almost every chart the field `h` has the boundary value 0 on the positive ray.
It holds for almost every Gaussian field with mean 0, it does not see automorphisms, and it
holds for at most one of the fields `h + c`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal Classical
namespace CriticalFK.P231
open S04 (DiskAut autMap autField automorphismLaw uncayley)
open P88
open SupercriticalConformalCovariance (IsConformalBijection)

theorem bv_zero : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), boundaryValue k (Ioi 0) 0 := by
  have hv := N27_1Q3.flat_valid 0
  have e : (N27_1Q3.flat 0).law = gffLaw hWin (fun _ => 0) := by
    refine N15_6.gffLaw_congr fun z hz => ?_
    have h : InteractingSLE.IsBoundedHarmonicExtension (fun _ : ℝ => (0 : ℝ)) (∅ : Set ℝ) fun _ => 0 :=
      ⟨fun _ _ => InnerProductSpace.harmonicAt_const _, ⟨|0|, fun _ _ => le_rfl⟩, fun _ _ => tendsto_const_nhds⟩
    exact N5_3Fin.ext_unique (Finset.finite_toSet _) finite_empty (N25_6Fin.mean_spec hv) h
      (Finset.finite_toSet (N27_1Q3.flat 0).changes) (fun x _ => rfl) hz
  rw [← e]
  filter_upwards [N63_1Fin.bv_ae hv] with k hk
  exact hk _ _ (by simp [N27_1Q3.flat]) fun _ _ => rfl

/-- The disk field on the half-plane. -/
def half (h : Fld dWin) : HField := chg 0 hWin S04.cayley h

theorem half_aut (A : DiskAut) (h : Fld dWin) : half (autField 0 A h) = moved 0 A (half h) := by
  unfold half autField moved
  rw [MoT.chg_comp 0 (conf_aut A) conf_cayley, MoT.chg_comp 0 conf_cayley (conf_act A)]
  exact MoT.S03S2.chg_congr' 0 (fun z hz => (cayley_act hz).symm) h

theorem half_shift (h : Fld dWin) (c : ℝ) : half (shift h c) = shift (half h) c :=
  MoT.S03S2.chg_add 0 conf_cayley h continuousOn_const

theorem moved_shift (A : DiskAut) (k : HField) (c : ℝ) :
    moved 0 A (shift k c) = shift (moved 0 A k) c :=
  MoT.S03S2.chg_add 0 (conf_act A) k continuousOn_const

theorem corr_zero (f : ℂ → ℂ) : corr 0 f = fun _ => 0 := by
  funext z; unfold corr; rw [show Q 0 = 0 by unfold Q QuantumZipper.Qc; simp, zero_mul]

theorem measurable_half : Measurable half := by
  have h := MoT.S05M6.measurable_chg_family (Ω := Unit) 0 (U := dWin) (V := hWin)
    (F := fun _ => S04.cayley) (fun _ => conf_cayley) fun z _ => measurable_const
  exact h.comp (measurable_id.prodMk (measurable_const (a := ())))

/-- The bad fields on the half-plane. -/
def badSet : Set HField :=
  toMeasurable (gffLaw hWin (fun _ => 0)) {k | ¬ boundaryValue k (Ioi 0) 0}

theorem bad_null : gffLaw hWin (fun _ => 0) badSet = 0 := by
  unfold badSet; rw [measure_toMeasurable]; exact ae_iff.1 bv_zero

theorem of_not_bad {k : HField} (h : k ∉ badSet) : boundaryValue k (Ioi 0) 0 := by
  by_contra hn; exact h (subset_toMeasurable _ _ hn)

def Tr (h : Fld dWin) : Prop := half h ∉ seen 0 badSet

theorem measurableSet_tr : MeasurableSet {h | Tr h} :=
  measurable_half (measurable_seen (measurableSet_toMeasurable _ _)).compl

theorem tr_aut (A : DiskAut) {h : Fld dWin} : Tr (autField 0 A h) ↔ Tr h := by
  unfold Tr; rw [half_aut, seen_moved]

theorem Tr.ae {h : Fld dWin} (H : Tr h) :
    ∀ᵐ g ∂automorphismLaw, boundaryValue (moved 0 g (half h)) (Ioi 0) 0 := by
  have h1 : automorphismLaw {g | moved 0 g (half h) ∈ badSet} = 0 := not_not.1 H
  exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun g hg => of_not_bad hg

/-- **The mean is seen from all charts.** -/
theorem shift_zero_of_tr {h h' : Fld dWin} (H : Tr h) (H' : Tr h') {A : DiskAut} {c : ℝ}
    (e : h' = shift (autField 0 A h) c) : c = 0 := by
  have h1 := (tr_aut A).2 H
  have h2 := H'.ae
  rw [e, half_shift] at h2
  have h3 : ∀ᵐ _g ∂automorphismLaw, c = 0 := by
    filter_upwards [h1.ae, h2] with g g1 g2
    rw [moved_shift] at g2
    have g3 := N62_8Fin.bv_shift (c := c) g1
    have := N59_2Fin.boundaryValue_unique isOpen_Ioi ⟨1, mem_Ioi.2 one_pos⟩ g3 g2
    linarith
  exact h3.exists.choose_spec

theorem adm_disk : LQGMetric.ZBAdmissible dWin :=
  LQGMetric.zbAdmissible_of_isBounded (show Bornology.IsBounded (points dWin) from
    IGBlueprint.Lib.N21_1Pair.points_diskWin ▸ Metric.isBounded_ball)

theorem conf_cayley_bij : IsConformalBijection S04.cayley (points hWin) (points dWin) :=
  ⟨conf_cayley.diff, conf_cayley.maps, conf_cayley.inj, fun z hz =>
    ⟨uncayley z, conf_uncayley.maps hz, cayley_uncayley (ne_one_of (mem_disk.1 hz))⟩⟩

theorem act_bij (g : DiskAut) : IsConformalBijection (act g) (points hWin) (points hWin) := by
  refine ⟨(conf_act g).diff, (conf_act g).maps, (conf_act g).inj, fun z hz =>
    ⟨act (autI g) z, (conf_act (autI g)).maps hz, ?_⟩⟩
  unfold act
  rw [cayley_uncayley (ne_one_of (autMap_lt _ (cayley_lt hz))), autMap_autI g (cayley_lt hz).le,
    uncayley_cayley (le_of_lt hz)]

theorem half_law : (gffLaw dWin (fun _ => 0)).map half = gffLaw hWin (fun _ => 0) := by
  have h := N9_5Fin.pull_law (m := fun _ => 0) (g := fun _ => 0) (f := S04.cayley) (U := dWin) (V := hWin)
    adm_disk N7_1F.hWin_adm
    conf_cayley_bij continuousOn_const continuousOn_const
  simp only [add_zero] at h
  rw [← h]; congr 1; funext k; unfold half chg; rw [corr_zero]

theorem moved_law (g : DiskAut) :
    (gffLaw hWin (fun _ => 0)).map (moved 0 g) = gffLaw hWin (fun _ => 0) := by
  have h := N9_5Fin.pull_law (m := fun _ => 0) (g := fun _ => 0) (f := act g) (U := hWin) (V := hWin)
    N7_1F.hWin_adm N7_1F.hWin_adm (act_bij g) continuousOn_const continuousOn_const
  simp only [add_zero] at h
  rw [← h]; congr 1; funext k; unfold moved chg; rw [corr_zero]

theorem ae_tr : ∀ᵐ h ∂gffLaw dWin (fun _ => 0), Tr h := by
  have h1 : ∀ᵐ k ∂gffLaw hWin (fun _ => 0), k ∉ seen 0 badSet := by
    have hS : MeasurableSet {p : DiskAut × HField | moved 0 p.1 p.2 ∈ badSet} :=
      measurable_moved 0 (measurableSet_toMeasurable _ _)
    have h2 : ∀ᵐ g ∂automorphismLaw, ∀ᵐ k ∂gffLaw hWin (fun _ => 0), ¬ moved 0 g k ∈ badSet := by
      refine ae_of_all _ fun g => ?_
      have h3 := measure_eq_zero_iff_ae_notMem.1 bad_null
      rw [← moved_law g] at h3
      exact ae_of_ae_map ((measurable_moved 0).comp measurable_prodMk_left).aemeasurable h3
    have : IsProbabilityMeasure (gffLaw hWin (fun _ => 0)) :=
      (N25_2.gff_gffLaw N7_1F.hWin_adm (continuousOn_const.locallyIntegrableOn hWin.isOpen.measurableSet)).1
    have h4 := (Measure.ae_ae_comm (p := fun g k => ¬ moved 0 g k ∈ badSet) hS.compl).1 h2
    filter_upwards [h4] with k hk
    exact not_not.2 (measure_eq_zero_iff_ae_notMem.2 hk)
  rw [← half_law] at h1
  exact ae_of_ae_map measurable_half.aemeasurable h1

end CriticalFK.P231
