import CriticalFK.P801Defs
import CriticalFK.P201Dir
import InteractingSLE.Spec.Sec6.CondMeanStop
import IGBlueprint.Lib.N29_8PlaneGreen

/-! Admissibility witnesses retain genuine disk field/tree marginals.
The second theorem checks the permitted empty-overlap edge case. A useful
nonempty-overlap application must still prove its joint Markov premise. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P801
open S10

/-- Revealing the whole field is a valid full record, including every
test crossing the removed set. This is the permitted fat failure branch. -/
theorem fullRecord_reveal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (h : Ω → Fld U) (hm : Measurable h) :
    FullRecord inferInstance P U h h (fun _ => ⊥) := by
  refine ⟨le_rfl, hm, hm, measurable_const, ae_of_all _ (fun _ => bot_le), ?_⟩
  intro E hE φ
  apply setIntegral_congr_fun hE
  intro ω _
  change cis (h ω φ) = charGaussian (h ω φ) (greenCov ∅ φ φ)
  rw [Lib.N29_8Plane.greenCov_empty]
  simp [cis, charGaussian, mul_comm]

/-- The same full reveal retains an arbitrary measurable success flag. -/
theorem fullRecordOn_reveal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (h : Ω → Fld U) (hm : Measurable h)
    (G : Set Ω) (hG : MeasurableSet G) :
    FullRecordOn inferInstance P U G h h (fun _ => ⊥) := by
  have hf := fullRecord_reveal P U h hm
  exact ⟨hf.le, hf.hm, hf.gm, hf.om, hG,
    hf.sub.mono (fun _ h _ => h), fun E hE _ φ => hf.cond E hE φ⟩

def aligned_refl {U O : Window} (hO : O ≤ U) (h : Fld U) :
    AlignedRealLift U U O h h where
  left_le := hO
  right_le := hO
  shift := 0
  eq := by
    apply Lib.N25_2.fld_ext
    intro φ
    rw [P38.fieldHeightEquiv_apply]
    simp

theorem diagonal_admissible (hF : S43.U6_1a) {U O : Window}
    (hU : S43.BoundedDisk U) (hO : O ≤ U) (c : ℝ)
    (hm : InteriorMarkov ⊥ (gffLaw U (fun _ => c)) U U O id id univ) :
    @AdmissiblePair (Fld U) inferInstance inferInstance ⊥ inferInstance
      (gffLaw U (fun _ => c)) U U O c c id id
      (diskHierarchy U c) (diskHierarchy U c) univ := by
  letI := P201.gff_prob hU.2 c
  have hf : HasFullGibbsLaw (gffLaw U (fun _ => c)) U c id (diskHierarchy U c) :=
    ⟨measurable_id, measurable_diskHierarchy hF U c, rfl⟩
  have he : MeasurableSpace.comap (fun h : Fld U => (h, h)) inferInstance =
      (inferInstance : MeasurableSpace (Fld U)) := by
    apply le_antisymm (measurable_id.prodMk measurable_id).comap_le
    calc
      (inferInstance : MeasurableSpace (Fld U)) =
          MeasurableSpace.comap id inferInstance := (MeasurableSpace.comap_id).symm
      _ = MeasurableSpace.comap (fun h : Fld U => (h, h))
          (MeasurableSpace.comap Prod.fst inferInstance) := by
        rw [MeasurableSpace.comap_comp]; rfl
      _ ≤ _ := MeasurableSpace.comap_mono measurable_fst.comap_le
  refine ⟨inferInstance, hf, hf, measurable_diskHierarchy hF U c,
    measurable_diskHierarchy hF U c, le_rfl, le_rfl, bot_le,
    MeasurableSet.univ, ae_of_all _ (fun h _ => ⟨aligned_refl hO h⟩), ?_, hm⟩
  change LQGMetric.CondIndepEv
    (MeasurableSpace.comap (fun h : Fld U => (h, h)) inferInstance) _ _ _
  rw [he]
  exact InteractingSLE.Sec6.condIndepEv_of_le_aeSigma le_rfl le_rfl
    (InteractingSLE.LocalSets.le_aeSigma _ _)

theorem empty_overlap_admissible (hF : S43.U6_1a) {U : Window}
    (hU : S43.BoundedDisk U) (c : ℝ) :
    @AdmissiblePair (Fld U) inferInstance inferInstance ⊥ inferInstance
      (gffLaw U (fun _ => c)) U U ⊥ c c id id
      (diskHierarchy U c) (diskHierarchy U c) univ := by
  apply diagonal_admissible hF hU bot_le c
  intro D _ hsub
  have hD : points D = ∅ := subset_empty_iff.1 (subset_closure.trans hsub)
  have h0 : ∀ φ : Test D, ∀ z, φ z = 0 := fun φ z => by
    by_contra hz
    have := φ.tsupport_subset (subset_tsupport _ (Function.mem_support.2 hz))
    rw [show (D : Set ℂ) = ∅ from hD] at this
    exact this
  have h1 : ∀ φ : Test D, φ = 0 := fun φ => DFunLike.ext _ _ (h0 φ)
  refine ⟨fun _ => 0, ⟨?_, ?_, measurable_const,
    measurable_const, MeasurableSet.univ, ae_of_all _ fun _ _ => le_rfl, ?_⟩,
    ae_of_all _ fun _ _ => ⟨0, by simp [Harmonic, InnerProductSpace.HarmonicOnNhd, hD],
      fun φ => by simp⟩⟩
  · refine sup_le (sup_le bot_le ?_) ?_ <;>
    · refine iSup_le fun φ => ?_
      split_ifs
      · exact (LQGMetric.measurable_distOn_apply φ).comap_le
      · exact bot_le
  · exact Lib.N2_3R.measurable_restrictField fun z hz => (hsub (subset_closure hz)).elim
  · intro E _ _ φ
    rw [h1 φ]
    have hg : greenCov (points D) (0 : ℂ → ℝ) 0 = 0 := by
      have : QuantumZipper.testMeasNeg 0 = QuantumZipper.testMeasPos 0 := by
        simp [QuantumZipper.testMeasNeg, QuantumZipper.testMeasPos]
      rw [greenCov, QuantumZipper.zeroGFFTestCov, this]; ring
    simp [cis, charGaussian, hg]

end CriticalFK.P801
