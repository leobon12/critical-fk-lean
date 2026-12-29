import CriticalFK.P1222Main

/-! P1222: the joint-exterior Markov property of the resampled pair. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open LQGMetric InteractingSLE.GFF
open scoped Classical ENNReal
namespace CriticalFK.P1222
open P201 (gv adm)
open P801 (StableWindow exteriorRecord HarmonicMean FullRecordOn InteriorMarkov)
open P1022 (DiskPair)
open P203 P1092 Lib.N25_2

theorem lim_meas {Ω : Type} [MeasurableSpace Ω] {s : ℕ → Ω → ℝ} (h : ∀ k, Measurable (s k)) :
    Measurable fun ω => limUnder atTop fun k => s k ω :=
  (StronglyMeasurable.limUnder fun k => (h k).stronglyMeasurable).measurable

/-- The first old field, centred. -/
def ctr (c : ℝ) (R T : ℕ) (q : DiskPair R T) : Fld (fieldBall R) :=
  q.1 - regular (fieldBall R) fun _ => c

theorem ctr_zb {p e f : Bool} {R T : ℕ} {P : Measure (DiskPair R T)}
    (hP : FieldPair p e f R T P) :
    IsZeroBoundaryGFF (fieldBall R) (ctr (diskBoundary p e) R T) P := by
  have h0 := isZeroBoundaryGFF_gffLaw (fieldBall_admissible R) (m := fun _ => diskBoundary p e)
    ((continuous_const.locallyIntegrable).locallyIntegrableOn _)
  refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq h0
    ((measurable_sub_fld _).comp measurable_fst) ?_
  rw [← hP.2.1, Measure.map_map (measurable_sub_fld _) measurable_fst]
  rfl

section
variable {p e f : Bool} {n R T : ℕ} (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)
  {P : Measure (DiskPair R T)} (hP : FieldPair p e f R T P)
  {D : Window} (hs : StableWindow D) (hD : closure (points D) ⊆ points (fieldBall n))
  {X : Fld (fieldBall (max R T)) → Fld (fieldBall (max R T))}
  (hX : IsMarkovDecomposition D (fieldBall (max R T)) id X
    (gffLaw (fieldBall (max R T)) fun _ => 0))
include hP hs hD hX

/-- The conditional mean of one test, read from the first exterior record. -/
theorem mean_read (φ : Test D) : ∃ Y : DiskPair R T → ℝ,
    Measurable[exteriorRecord (fieldBall R) D Prod.fst] Y ∧
    ∀ᵐ x ∂P.prod (gffLaw (fieldBall (max R T)) fun _ => 0), Y (rd p e f n R T hR hT x) =
      (rd p e f n R T hR hT x).1 (testIncl D (fieldBall R) φ) -
        X x.2 (testIncl D (fieldBall (max R T)) φ) := by
  have : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure (gffLaw (fieldBall (max R T)) fun _ => 0) :=
    isProbabilityMeasure_gffLaw (fieldBall_admissible _) locallyIntegrableOn_zero
  have hZ := isZeroBoundaryGFF_gffLaw_zero (fieldBall_admissible (max R T))
  have hDn : D ≤ fieldBall n := subset_closure.trans hD
  have hDR : D ≤ fieldBall R := hDn.trans (fieldBall_mono (by omega))
  obtain ⟨ψ, h1, h2⟩ := mean_seq (fieldBall_boundedDisk (max R T)).2
    (fieldBall_mono (le_max_left R T)) (fieldBall_nonempty R) (ctr_zb hP)
    (interiorProjection_markov hR (ctr_zb hP)) hZ
    (interiorProjection_markov (hR.trans (le_max_left R T)) hZ) hX
    (hDn.trans (fieldBall_mono (Nat.le_succ n))) (fieldBall_mono hR) hs
    (hD.trans (fieldBall_mono (by omega : n ≤ R))) (testIncl D (fieldBall R) φ)
  let s : ℕ → DiskPair R T → ℝ := fun k q =>
    q.1 (ψ k) + regular (fieldBall R) (fun _ => diskBoundary p e) (testIncl D (fieldBall R) φ - ψ k)
  refine ⟨fun q => limUnder atTop fun k => s k q, ?_, ?_⟩
  · refine @lim_meas _ (exteriorRecord (fieldBall R) D Prod.fst) s fun k => ?_
    exact (P1150.exterior_read (fieldBall R) D Prod.fst (ψ k) (h1 k)).add_const _
  · filter_upwards [h2] with x hx
    refine Tendsto.limUnder_eq ?_
    have h3 := hx.const_sub ((rd p e f n R T hR hT x).1 (testIncl D (fieldBall R) φ))
    rw [incl_incl hDR (fieldBall_mono (le_max_left R T))] at h3
    refine h3.congr fun k => ?_
    have e1 : ∀ ζ : Test (fieldBall R), ctr (diskBoundary p e) R T x.1 ζ -
        interiorProjection n R hR (ctr (diskBoundary p e) R T x.1) ζ =
        erasedField (diskBoundary p e) n R hR x.1.1 ζ -
          regular (fieldBall R) (fun _ => diskBoundary p e) ζ := fun ζ => by
      show x.1.1 ζ - regular (fieldBall R) (fun _ => diskBoundary p e) ζ - _ =
        x.1.1 ζ - _ - _
      exact sub_right_comm _ _ _
    have e2 := rd_fst p e f n R T hR hT x (testIncl D (fieldBall R) φ - ψ k)
    rw [map_sub] at e2
    simp only [s]
    rw [e1]
    show _ - (_ + interiorProjection n (max R T) (hR.trans (le_max_left R T)) x.2 _) = _
    linarith

omit hs in
/-- The mean is harmonic in `D`. -/
theorem mean_harm : ∀ᵐ x ∂P.prod (gffLaw (fieldBall (max R T)) fun _ => 0), ∀ j,
    (rd p e f n R T hR hT x).1 (testIncl D (fieldBall R) (lapj D j)) -
        X x.2 (testIncl D (fieldBall (max R T)) (lapj D j)) = 0 := by
  have : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure (gffLaw (fieldBall (max R T)) fun _ => 0) :=
    isProbabilityMeasure_gffLaw (fieldBall_admissible _) locallyIntegrableOn_zero
  have hZ := isZeroBoundaryGFF_gffLaw_zero (fieldBall_admissible (max R T))
  have hDn : D ≤ fieldBall n := subset_closure.trans hD
  have hDA : D ≤ fieldBall (n + 1) := hDn.trans (fieldBall_mono (Nat.le_succ n))
  have hDR : D ≤ fieldBall R := hDn.trans (fieldBall_mono (by omega))
  have hRM : fieldBall R ≤ fieldBall (max R T) := fieldBall_mono (le_max_left R T)
  have hAM : fieldBall (n + 1) ≤ fieldBall (max R T) :=
    fieldBall_mono (hR.trans (le_max_left R T))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (interiorProjection_markov hR (ctr_zb hP)).ae_harmonic,
    Measure.quasiMeasurePreserving_snd.ae
      (interiorProjection_markov (hR.trans (le_max_left R T)) hZ).ae_harmonic,
    Measure.quasiMeasurePreserving_snd.ae hX.ae_harmonic] with x a1 a2 a3 j
  have b1 := harm_kill hDA (fieldBall_mono hR) a1 j
  have b2 := harm_kill hDA hAM a2 j
  have b3 := harm_kill le_rfl (hDn.trans (fieldBall_mono (by omega))) a3 j
  have b4 : regular (fieldBall R) (fun _ => diskBoundary p e)
      (testIncl D (fieldBall R) (lapj D j)) = 0 := by
    rw [const_apply, coe_testIncl hDR]
    exact HarmLoc.integral_mul_cmTest_of_harmonic D.isOpen
      (fun z _ => InnerProductSpace.harmonicAt_const _) _ (MarkovAsm.toZs (distGen D j)).2.2.2
  rw [rd_fst, incl_incl hDR hRM]
  change x.1.1 _ - regular (fieldBall R) (fun _ => diskBoundary p e) _ -
    interiorProjection n R hR (x.1.1 - regular (fieldBall R) fun _ => diskBoundary p e) _ = 0 at b1
  change x.2 _ - interiorProjection n (max R T) (hR.trans (le_max_left R T)) x.2 _ = 0 at b2
  change x.2 _ - X x.2 _ = 0 at b3
  show x.1.1 _ - interiorProjection n R hR
    (x.1.1 - regular (fieldBall R) fun _ => diskBoundary p e) _ + _ - _ = 0
  linarith

end

theorem Gap3_of : CriticalFK.P1092.Gap3 := by
  intro p e f n R T hR hT P hP D hs hD
  have : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure (gffLaw (fieldBall (max R T)) fun _ => 0) :=
    isProbabilityMeasure_gffLaw (fieldBall_admissible _) locallyIntegrableOn_zero
  have hZ := isZeroBoundaryGFF_gffLaw_zero (fieldBall_admissible (max R T))
  have hnM : fieldBall n ≤ fieldBall (max R T) :=
    fieldBall_mono ((Nat.le_succ n).trans (hR.trans (le_max_left R T)))
  have hDn : D ≤ fieldBall n := subset_closure.trans hD
  have hDR : D ≤ fieldBall R := hDn.trans (fieldBall_mono (by omega))
  obtain ⟨X, hXm, hX0⟩ := exists_markovMap.{0} (hDn.trans hnM) (fieldBall_admissible (max R T))
  have hX := hX0 hZ
  change IsMarkovDecomposition D (fieldBall (max R T)) id X _ at hX
  have hF := rd_meas p e f n R T hR hT
  have hle := rec3_le n R T hR hT D
  obtain ⟨t, d, hd, hdt⟩ := P1150.exists_decoder D
  choose Y hY1 hY2 using fun i => mean_read hR hT hP hs hD hX (t i)
  have hYr : ∀ i, Measurable[rec3 n R T D] (Y i) := fun i =>
    (hY1 i).mono (le_sup_right.trans le_sup_left) le_rfl
  let g : DiskPair R T → Fld D := fun q => d fun i => Y i q
  have hg : Measurable[rec3 n R T D] g :=
    hd.comp ((@measurable_pi_iff _ _ _ (rec3 n R T D) _ _).2 hYr)
  have hgv : ∀ᵐ x ∂P.prod (gffLaw (fieldBall (max R T)) fun _ => 0),
      g (rd p e f n R T hR hT x) = restrictDist D (rd p e f n R T hR hT x).1 -
        restrictDist D (X x.2) := by
    filter_upwards [ae_all_iff.2 hY2] with x hx
    rw [← hdt (restrictDist D (rd p e f n R T hR hT x).1 - restrictDist D (X x.2))]
    exact congrArg d (funext hx)
  refine ⟨g, ⟨hle, (measurable_restrictField hDR).comp measurable_fst, hg, measurable_const,
    ?_, ae_of_all _ fun _ _ => le_rfl, fun E hE _ φ => ?_⟩, ?_⟩
  · exact (le_sup_left.trans le_sup_left :
      agreementFlags n R T ≤ rec3 n R T D) _ (agreementFlags_success n R T)
  · have hEm := hle _ hE
    have hgm : Measurable fun q => g q φ := (measurable_distOn_apply φ).comp (hg.mono hle le_rfl)
    have hc : Measurable cis := P1150.continuous_cis'.measurable
    have hcm : Measurable fun q : DiskPair R T => cis (restrictField D q.1 φ) :=
      hc.comp ((measurable_distOn_apply φ).comp
        ((measurable_restrictField hDR).comp measurable_fst))
    have hcg : Measurable fun q => cis (g q φ) *
        (Real.exp (-greenCov (points D) φ φ / 2) : ℂ) := (hc.comp hgm).mul_const _
    simp only [P1150.char_eq]
    rw [law_eq, setIntegral_map hEm hcm.aestronglyMeasurable hF.aemeasurable,
      setIntegral_map hEm hcg.aestronglyMeasurable hF.aemeasurable]
    have hEF := hF hEm
    have hK : seenS n R T hR D ≤ Prod.instMeasurableSpace := (seen_meas n R T hR D).comap_le
    have hrs := rec3_seen p e f n R T hR hT D
    have hEK : MeasurableSet[seenS n R T hR D] (rd p e f n R T hR hT ⁻¹' E) := hrs _ ⟨E, hE, rfl⟩
    have hgK : Measurable[seenS n R T hR D] fun x => g (rd p e f n R T hR hT x) φ := by
      have h1 : Measurable[rec3 n R T D] fun q => g q φ := (measurable_distOn_apply φ).comp hg
      exact fun B hB => hrs _ ⟨_, h1 hB, rfl⟩
    let b : Fld (fieldBall (max R T)) → ℝ := fun z => X z (testIncl D (fieldBall (max R T)) φ)
    have hb : Measurable b := (measurable_distOn_apply _).comp hXm
    have hi := noise_indep (fieldBall_boundedDisk (max R T)).2 (fieldBall_nonempty _) hZ
      (interiorProjection_markov (hR.trans (le_max_left R T)) hZ) hX
      (hDn.trans (fieldBall_mono (Nat.le_succ n)))
      (fieldBall_mono (hR.trans (le_max_left R T))) hs (hD.trans hnM)
      (testIncl D (fieldBall (max R T)) φ)
    have hi2 := indep_snd (P := P) hb (measurable_pi_iff.2 fun
      η : {η : Test (fieldBall (max R T)) // Off D η} =>
      (measurable_distOn_apply η.1).comp (measurable_interiorProjection n (max R T)
        (hR.trans (le_max_left R T)))) hi
    have hfac := char_factor hK (hb.comp measurable_snd) hgK
      ((IndepFun_iff_Indep _ _ _).1 hi2) hEK
    have hlaw : ∫ x, cis ((b ∘ Prod.snd) x) ∂P.prod (gffLaw (fieldBall (max R T)) fun _ => 0) =
        (Real.exp (-greenCov (points D) φ φ / 2) : ℂ) := by
      have h1 := integral_fun_snd (μ := P) (ν := gffLaw (fieldBall (max R T)) fun _ => 0)
        fun z => cis (b z)
      refine Eq.trans h1 ?_
      rw [probReal_univ, one_smul,
        ext_char hX.isZBGFFExtOn, incl_gv (hDn.trans hnM)]
      rfl
    rw [integral_mul_const, ← hlaw, ← hfac]
    refine setIntegral_congr_ae hEF ?_
    filter_upwards [hgv] with x hx _
    rw [hx]
    congr 1
    show restrictField D (rd p e f n R T hR hT x).1 φ =
      (rd p e f n R T hR hT x).1 (testIncl D (fieldBall R) φ) -
        X x.2 (testIncl D (fieldBall (max R T)) φ) +
        X x.2 (testIncl D (fieldBall (max R T)) φ)
    rw [restrictField_eq hDR, restrictDist_apply, sub_add_cancel]
  · rw [law_eq]
    have hgb : Measurable g := hg.mono hle le_rfl
    have h1 : ∀ᵐ q ∂(P.prod (gffLaw (fieldBall (max R T)) fun _ => 0)).map
        (rd p e f n R T hR hT), HarmonicMean D (g q) := by
      refine (ae_map_iff hF.aemeasurable (hgb (P1150.measurableSet_harmonicMean D))).2 ?_
      filter_upwards [hgv, mean_harm hR hT hP hD hX] with x hx hh
      rw [hx, harm_iff]
      exact hh
    exact h1.mono fun _ h _ => h

#print axioms Gap3_of
end CriticalFK.P1222
