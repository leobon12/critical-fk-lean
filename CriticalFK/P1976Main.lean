import CriticalFK.P1976Pieces
import CriticalFK.P1976Law
import CriticalFK.P1976Reads
import CriticalFK.P1944Plan
import CriticalFK.P1943Ray

/-! P1976: **`P1944.Gap3`** (rays and sweep in one disk): the context of a fresh disk with the constant 0 (`P1862.fresh_ctx`), the readings of the full layer
(`full_reads`) and the constants of the pieces (`P475.always_kd`) hold for almost every sample; then `pieces_of`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1976
open S10 hiding rationalPoint
open P1854 (markLaw Mark unif birthDisk germLaw Germ)
open S44 (levelLaw)

/-- Disk, field, marks: the marked disk with the field. -/
theorem to_fresh : MeasurePreserving (fun x : Germ × Mark => (marksOf (x.1.1, x.2), x.1.2)) (germLaw.prod markLaw) (freshLaw.prod (levelLaw 0)) := by
  have pK := K_prob
  have p1 : MeasurePreserving (fun x : Germ × Mark => ((x.1.1, x.2), x.1.2)) (germLaw.prod markLaw) (((S05.K 2 1).prod markLaw).prod (levelLaw 0)) := by
    have a : MeasurePreserving (MeasurableEquiv.prodAssoc : (S05.D × Fld dWin) × Mark → _) (((S05.K 2 1).prod (levelLaw 0)).prod markLaw) _ :=
      measurePreserving_prodAssoc _ _ _
    have b : MeasurePreserving (Prod.map id Prod.swap : S05.D × (Fld dWin × Mark) → S05.D × (Mark × Fld dWin)) ((S05.K 2 1).prod ((levelLaw 0).prod markLaw))
      ((S05.K 2 1).prod (markLaw.prod (levelLaw 0))) := (MeasurePreserving.id _).prod Measure.measurePreserving_swap
    have c : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : S05.D × (Mark × Fld dWin) → _) _ _ := (measurePreserving_prodAssoc (S05.K 2 1) markLaw (levelLaw 0)).symm
    exact c.comp (b.comp a)
  have p2 : MeasurePreserving marksOf ((S05.K 2 1).prod markLaw) freshLaw := ⟨marksOf_meas, rfl⟩
  exact (p2.prod (MeasurePreserving.id (levelLaw 0))).comp p1

/-- Disk, field, marks: the disk at the source with the target j, and the field. -/
theorem to_ray (j : ℕ) : MeasurePreserving (fun x : Germ × Mark => (birthDisk x.1.1 (x.2 0), (x.2 (j + 1), x.1.2))) (germLaw.prod markLaw)
    ((S05.K 2 1).prod (P475.un.prod (levelLaw 0))) := by
  have pK := K_prob
  have p1 : MeasurePreserving (fun x : Germ × Mark => ((x.1.1, x.2), x.1.2)) (germLaw.prod markLaw) (((S05.K 2 1).prod markLaw).prod (levelLaw 0)) := by
    have a : MeasurePreserving (MeasurableEquiv.prodAssoc : (S05.D × Fld dWin) × Mark → _) (((S05.K 2 1).prod (levelLaw 0)).prod markLaw) _ :=
      measurePreserving_prodAssoc _ _ _
    have b : MeasurePreserving (Prod.map id Prod.swap : S05.D × (Fld dWin × Mark) → S05.D × (Mark × Fld dWin)) ((S05.K 2 1).prod ((levelLaw 0).prod markLaw))
      ((S05.K 2 1).prod (markLaw.prod (levelLaw 0))) := (MeasurePreserving.id _).prod Measure.measurePreserving_swap
    have c : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : S05.D × (Mark × Fld dWin) → _) _ _ := (measurePreserving_prodAssoc (S05.K 2 1) markLaw (levelLaw 0)).symm
    exact c.comp (b.comp a)
  have e : unif = P475.un := P1854.unif_open
  have p2 := ray_law j
  rw [e] at p2
  exact (measurePreserving_prodAssoc _ _ _).comp ((p2.prod (MeasurePreserving.id (levelLaw 0))).comp p1)

/-- **`P1944.Gap3`: rays and sweep in one disk.** -/
theorem Gap3_of (h4 : CriticalFK.S10.P5_7_line) (h6 : CriticalFK.S07.P5_7a) (h5 : CriticalFK.S44.P5_3) (hf : CriticalFK.S44.Q13_fresh)
    (hr : CriticalFK.S44.Q17_return) (hg : CriticalFK.S44.Q13_grid) : CriticalFK.P1944.Gap3 := by
  have pK := K_prob
  have I : P475.Inp := ⟨P201.U6_1a_new, P460.Q13_trunk_of, P1719.critMap, P1943.tour_unique, P463.Q13_transport_of, P460.Q13_loops_of P201.U6_1a_new, hf, h5, hr⟩
  have a1 := P1862.fresh_ctx P472.limit4 P201.U6_1a_new P201.U6_2a_full P221.L6_5_closed h4 P1719.critMap h6 freshLaw marks_fresh 0
  have a2 := full_reads 0
  rw [zero_mul] at a1 a2
  have b1 := to_fresh.quasiMeasurePreserving.ae a1
  have b2 := to_fresh.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae a2)
  have b3 := ae_all_iff.2 fun j => (to_ray j).quasiMeasurePreserving.ae
    (P475.always_kd I hg (Measure.dirac 1) P650.one_ae (S05.K 2 1) (P475.near_K one_pos) 0)
  filter_upwards [b1, b2, b3] with x X R K
  have e : ∀ j, fullFanBranch x.1.1.1 0 (birthDisk x.1.1 (x.2 0)).2 (S04.boundaryLabel x.1.1.1.2.2 (birthDisk x.1.1 (x.2 0)).2 (x.2 (j + 1))) x.1.2 =
      P1854.ray (birthDisk x.1.1 (x.2 0)) x.1.2 (x.2 (j + 1)) := fun j => by
    unfold fullFanBranch P1854.ray
    rw [zero_mul]; rfl
  obtain ⟨c1, c2⟩ := pieces_of X.1 R fun j => by
    show P475.Kd 0 (fullFanBranch x.1.1.1 0 (birthDisk x.1.1 (x.2 0)).2 (S04.boundaryLabel x.1.1.1.2.2 (birthDisk x.1.1 (x.2 0)).2 (x.2 (j + 1))) x.1.2) x.1.2
    rw [e j]; exact (K j).2
  refine ⟨fun j k c hc hn => c1 j k c ?_ hn, fun s hs hp => ?_⟩
  · show (fullFanBranch x.1.1.1 0 (birthDisk x.1.1 (x.2 0)).2 (S04.boundaryLabel x.1.1.1.2.2 (birthDisk x.1.1 (x.2 0)).2 (x.2 (j + 1))) x.1.2).exploration.offspring k = _
    rw [e j]; exact hc
  · obtain ⟨j, k, b, hb, h1⟩ := c2 s hs hp
    refine ⟨j, k, b, ?_, h1⟩
    rw [← e j]; exact hb

end CriticalFK.P1976
#print axioms CriticalFK.P1976.Gap3_of
