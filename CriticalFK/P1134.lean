import CriticalFK.P1097Plan
import CriticalFK.P1072Mean
import CriticalFK.P1134Chars
import CriticalFK.P1134Read

/-! P1134: the field on all discarded components is revealed; the selected
component keeps the full Gaussian characters and the old harmonic mean. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1134
open P201 (gv)
open P801

/-- A component of an open set splits off. -/
theorem split_component {O W : Window} (h : ∃ z ∈ points O, points W = connectedComponentIn (points O) z) :
    Split O W := by
  obtain ⟨z, -, hW⟩ := h
  have hR : IsOpen (points O \ points W) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    refine mem_of_superset (O.isOpen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy.1))
      fun x hx => ⟨connectedComponentIn_subset _ _ hx, fun hxW => hy.2 ?_⟩
    rw [hW] at hxW ⊢
    have hxy : x ∈ connectedComponentIn (points O) y := hx
    rw [connectedComponentIn_eq hxW, ← connectedComponentIn_eq hxy]
    exact mem_connectedComponentIn hy.1
  have hWO : points W ⊆ points O := hW ▸ connectedComponentIn_subset _ _
  exact ⟨⟨_, hR⟩, (union_sdiff_cancel hWO).symm, disjoint_sdiff_right⟩

/-- **Revealing the discarded part of a full record.** -/
theorem reveal {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Window} {G : Set Ω} {h g : Ω → Fld U} {O W : Ω → Window}
    (S : Setup 𝒢 P U G h g O W) (hint : ∀ φ : Test U, Integrable (fun ω => h ω φ) P) :
    ∃ (ℋ : MeasurableSpace Ω) (k : Ω → Fld U), 𝒢 ≤ ℋ ∧ FullRecordOn (mΩ := mΩ) ℋ P U G h k W ∧
      ∀ᵐ ω ∂P, ω ∈ G → ∀ φ : Test U, tsupport φ ⊆ points (W ω) → k ω φ = g ω φ := by
  have hℋ : (newRec 𝒢 G h O W) ≤ mΩ := S.newRec_le
  have hGH : 𝒢 ≤ (newRec 𝒢 G h O W) := le_newRec
  have hG : MeasurableSet[(newRec 𝒢 G h O W)] G := hGH _ S.full.success
  have hsub : ∀ᵐ ω ∂P, ω ∈ G → W ω ≤ U := S.incl.mono fun ω h1 h2 => (h1 h2).2.1
  have hc : P1072.ScalarCharacters (newRec 𝒢 G h O W) P U G h W := fun φ => by
    refine (ae_restrict_iff' (hℋ _ hG)).2 ?_
    filter_upwards [S.scalar hint φ] with ω h1 h2
    exact (h1 h2).2
  obtain ⟨k, hk, hkm⟩ := P1072.meanVersion_of_scalar S.bdd hℋ S.full.hm
    ((ae_restrict_iff' (hℋ _ hG)).2 hsub) hc
  refine ⟨(newRec 𝒢 G h O W), k, hGH, ⟨hℋ, S.full.hm, hk, S.mW.mono hGH le_rfl, hG, hsub, ?_⟩, agree_all fun φ => ?_⟩
  · intro E hE hEG φ
    have hi : Integrable (fun ω => cis (h ω φ)) P := by
      simpa only [one_mul] using cis_int (P := P) (pairM S.full.hm φ) 1
    rw [← setIntegral_condExp hℋ hi hE]
    refine integral_congr_ae ?_
    have hle : P.restrict E ≤ P.restrict G := Measure.restrict_mono hEG le_rfl
    filter_upwards [ae_mono hle (hc φ), ae_mono hle (hkm φ)] with ω h1 h2
    rw [h1, h2]
  · filter_upwards [(ae_restrict_iff' (hℋ _ hG)).1 (hkm φ), S.mean_eq hint φ] with ω h1 h2 h3 h4
    exact (h1 h3).trans (h2 h3 h4)

/-- The point reading of a measurable random distribution is jointly measurable. -/
theorem rdJ_joint {Ω : Type} [MeasurableSpace Ω] {U : Window} {k : Ω → Fld U} (hk : Measurable k) :
    Measurable fun p : Ω × ℂ => rdJ (k p.1) p.2 := by
  have h1 : Measurable fun p : Ω × ℂ => (k p.1, p.2) := (hk.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable ((fun q : Fld U × ℂ => rdJ q.1 q.2) ∘ fun p : Ω × ℂ => (k p.1, p.2)) :=
    rdJ_measurable.comp h1
  exact h2

/-- The readings of the fresh field are integrable. -/
theorem field_int (D : P1020.DiskSample) (φ : Test D.U) : Integrable (fun ω => D.h ω φ) D.P := by
  have hU : LQGMetric.ZBAdmissible D.U := P201.adm D.bounded.2
  have hg := Lib.N25_2.gff_gffLaw hU (m := fun _ => D.c)
    (continuous_const.locallyIntegrable.locallyIntegrableOn _)
  have h1 : Integrable (fun T : Fld D.U => T φ) (gffLaw D.U fun _ => D.c) :=
    Lib.N26_1Fin.gff_integrable hg φ
  rw [← D.law_h] at h1
  exact (integrable_map_measure (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable
    D.measurable_h.aemeasurable).1 h1

theorem Gap3_of : CriticalFK.P1097.Gap3 := by
  intro D M C
  have hf := M.full
  have S : Setup M.record D.P D.U C.G D.h M.g (fun ω => D.U ⊓ M.E ω) C.W :=
    { bdd := D.bounded.2
      full := ⟨hf.le, hf.hm, hf.gm, hf.om, C.measurable_G,
        hf.sub.mono fun ω h1 h2 => h1 (C.sub_G h2),
        fun E hE hEG φ => hf.cond E hE (hEG.trans C.sub_G) φ⟩
      mW := C.measurable_W
      split := C.good.mono fun ω h1 h2 => split_component (h1 h2).2.1 }
  obtain ⟨ℋ, k, hle, hfull, hag⟩ := reveal S (field_int D)
  -- on the success event the new mean is represented by the old harmonic function
  have key : ∀ᵐ ω ∂D.P, ω ∈ C.G → C.W ω ≤ D.U ∧ Harmonic (points (C.W ω)) (M.v ω) ∧
      ∀ φ : Test D.U, tsupport φ ⊆ points (C.W ω) → k ω φ = ∫ z, M.v ω z * φ z := by
    filter_upwards [hag, C.good, M.mean] with ω h1 h2 h3 hG
    have hs : C.W ω ≤ D.U ⊓ M.E ω := (h2 hG).sub
    obtain ⟨h4, h5⟩ := h3 (C.sub_G hG)
    exact ⟨hs.trans inf_le_left, fun z hz => h4 z (hs hz),
      fun φ hφ => (h1 hG φ hφ).trans (h5 φ (hφ.trans hs))⟩
  have agr : ∀ᵐ ω ∂D.P, ω ∈ C.G → ∀ z ∈ points (C.W ω), rdJ (k ω) z = M.v ω z :=
    key.mono fun ω h1 hG z hz => rdJ_eq (h1 hG).1 (h1 hG).2.1 (h1 hG).2.2 hz
  refine ⟨{
    record := ℋ
    le := hle
    g := k
    v := fun ω z => rdJ (k ω) z
    measurable_v := ?_
    full := hfull
    mean := ?_
    agrees := agr }⟩
  · exact @rdJ_joint D.Ω ℋ D.U k (FullRecordOn.gm (mΩ := D.mΩ) hfull)
  · filter_upwards [key, agr] with ω h1 h2 hG
    obtain ⟨-, h4, h5⟩ := h1 hG
    refine ⟨fun z hz => ?_, fun φ hφ => (h5 φ hφ).trans ?_⟩
    · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h4 z hz)
      filter_upwards [(C.W ω).isOpen.mem_nhds hz] with y hy using h2 hG y hy
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ tsupport φ
      · show M.v ω z * φ z = rdJ (k ω) z * φ z
        rw [h2 hG z (hφ hz)]
      · show M.v ω z * φ z = rdJ (k ω) z * φ z
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

#print axioms Gap3_of
end CriticalFK.P1134
