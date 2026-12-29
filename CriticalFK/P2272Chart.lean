import CriticalFK.P2272Disk
import CriticalFK.P223Random
import CriticalFK.P1862Transfer

/-! P2272, part 2: **a fixed point p of the sphere is off the full layer of every caller** (`off_layers`). Given the chart the field in the disk is fresh (clause `charts` of `K13.IsExploration`),
and the place of p in the disk is a Borel function of the chart (`P223.inv'`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2272
open I01 P704 K13 P1832 S11
open P1862 (height filling)
open S10 (heightGap fullLayer)

theorem off_layers {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data} (hq : IsExploration q Λ) (p : Sph) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → ∀ k : ℤ, height r n = k → ∀ z ∈ IGBlueprint.D, (quantum r.2.1 n).embed z = p →
      z ∉ (fullLayer dWin (height r n) (filling r n)).trace := by
  have := hq.markov
  refine ae_all_iff.2 fun n => ?_
  suffices H : ∀ k : ℤ, ∀ᵐ r ∂(Λ ⊗ₘ q), Met r.2.1 n → height r n = k → ∀ z ∈ IGBlueprint.D, (quantum r.2.1 n).embed z = p →
      z ∉ (fullLayer dWin (height r n) (filling r n)).trace by
    filter_upwards [ae_all_iff.2 H] with r hr h k using hr k h
  intro k
  set P : Measure ComparisonBase := (Λ.bind q).map fun D => (alone D.1).1 with hP
  have hPp : IsFiniteMeasure P := by
    have : IsFiniteMeasure (Λ.bind q) := by rw [← Measure.snd_compProd]; infer_instance
    rw [hP]; infer_instance
  obtain ⟨hm, hu, -, h2⟩ := hq.charts n
  set S := {b : ComparisonBase | Present depth b 0 n ∧ (slotCaller depth b 0 n).kind ≠ 1} with hS
  set M := P.restrict S with hM
  have hgp : ∀ c : ℝ, IsProbabilityMeasure (gffLaw dWin fun _ => c) := P231.gff_prob
  have hq' := P227.measurable_quantum 0 n
  let w : QuantumChart → ℂ := fun χ => P223.inv' (χ, p)
  have mw : Measurable w := P223.measurable_inv'.comp (measurable_id.prodMk measurable_const)
  let G : Set ((CallerMetadata × QuantumChart) × Fld dWin) :=
    {y | y.1.1.2 = (k : ℝ) * heightGap ∧ w y.1.2 ∈ IGBlueprint.D ∧ w y.1.2 ∈ (fullLayer dWin (k : ℝ) y.2).trace}
  have hG : MeasurableSet G := (measurable_fst.fst.snd (measurableSet_singleton _)).inter
    (((mw.comp measurable_fst.snd) Metric.isOpen_ball.measurableSet).inter
      (((mw.comp measurable_fst.snd).prodMk ((full_map (k : ℝ)).1.comp measurable_snd)) on_layer_measurable))
  have w3 : M.map (fun b => ((callerMetadata depth b 0 n, b.quantum 0 n), unitScalar depth b 0 n)) G = 0 := by
    have mb : Measurable fun x : CallerMetadata × QuantumChart => (gffLaw dWin fun _ => x.1.2).map fun z => (x,z) :=
      P231.measurable_pair (P231.measurable_gff.comp measurable_fst.snd) fun x => hgp _
    refine h2 (P231.bind_null mb hG (ae_of_all _ fun y => ?_))
    rw [Measure.map_apply measurable_prodMk_left hG]
    by_cases hy : y.1.2 = (k : ℝ) * heightGap ∧ w y.2 ∈ IGBlueprint.D
    · rw [hy.1]
      exact measure_mono_null (fun z hz => hz.2.2) (measure_eq_zero_iff_ae_notMem.2 ((full_off (k : ℝ) hy.2).mono fun z hz => hz))
    · exact measure_mono_null (fun z hz => absurd ⟨hz.1, hz.2.1⟩ hy) measure_empty
  have w4 : ∀ᵐ b ∂P, b ∈ S → ((callerMetadata depth b 0 n, b.quantum 0 n), unitScalar depth b 0 n) ∉ G :=
    ae_imp_of_ae_restrict (ae_of_ae_map ((hm.prodMk hq'.aemeasurable).prodMk hu) (measure_eq_zero_iff_ae_notMem.1 w3))
  have w5 : ∀ᵐ r ∂(Λ ⊗ₘ q), (alone r.2.1).1 ∈ S →
      ((callerMetadata depth (alone r.2.1).1 0 n, (alone r.2.1).1.quantum 0 n), unitScalar depth (alone r.2.1).1 0 n) ∉ G := by
    rw [hP, ← Measure.snd_compProd, Measure.snd, Measure.map_map alone_measurable measurable_snd] at w4
    exact ae_of_ae_map (alone_measurable.comp measurable_snd).aemeasurable w4
  filter_upwards [w5, hq.shown] with r a b hn hk z hz hp hl
  have hw : w ((alone r.2.1).1.quantum 0 n) = z := by
    show P223.inv' (_, p) = z
    rw [← hp]; exact P223.inv'_embed (b.charts n hn).2.1 (subset_closure hz)
  refine a hn ⟨?_, ?_, ?_⟩
  · show height r n * heightGap = _; rw [hk]
  · show w ((alone r.2.1).1.quantum 0 n) ∈ _; rw [hw]; exact hz
  · show w ((alone r.2.1).1.quantum 0 n) ∈ _; rw [hw, ← hk]; exact hl

end CriticalFK.P2272
#print axioms CriticalFK.P2272.off_layers
