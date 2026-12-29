import CriticalFK.P555PlanDefs
import CriticalFK.P35SlabClass
import CriticalFK.P53ConformalClass
import CriticalFK.P342Field
import CriticalFK.P54MulReference
import MoT.S11ZGB
import MoT.S03F4C

/-! P923: Cameron-Martin for the plane field pinned on the unit circle, and the germ at `0` of two independent copies. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P923
open MoT.S03F1 MoT.S03F2 MoT.S03F4 MoT.S11ZG MoT.Anc
open QuantumZipper.GermZeroOne (IsTrivialSigma)

/-! ### Completed germs -/

/-- A zero-one law for the germ gives the zero-one law for the intersection of the completed sigma fields. -/
theorem trivial_completed {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) {F : ℕ → MeasurableSpace Ω}
    (hF : Antitone F) (h : S15.TrivialSigma P (⨅ n, F n)) :
    S15.TrivialSigma P (⨅ n, S15.completedSigma P (F n)) := by
  intro A hA
  choose B hB hAB using fun n => P341.exists_rep (F n) P (MeasurableSpace.measurableSet_iInf.1 hA n)
  let L : Set Ω := ⋂ N : ℕ, ⋃ k : ℕ, B (N + k)
  have hanti : Antitone (fun N : ℕ => ⋃ k : ℕ, B (N + k)) := by
    refine antitone_nat_of_succ_le fun N => iUnion_subset fun k => ?_
    rw [show N + 1 + k = N + (k + 1) by omega]
    exact subset_iUnion (fun k => B (N + k)) (k + 1)
  have hL : ∀ n, MeasurableSet[F n] L := by
    intro n
    have hs : L = ⋂ N : ℕ, ⋃ k : ℕ, B (n + N + k) := by
      apply Subset.antisymm
      · exact subset_iInter fun N => iInter_subset (fun N => ⋃ k : ℕ, B (N + k)) (n + N)
      · exact subset_iInter fun N => (iInter_subset _ N).trans (hanti (Nat.le_add_left N n))
    rw [hs]
    refine @MeasurableSet.iInter _ _ (F n) _ _ fun N => ?_
    refine @MeasurableSet.iUnion _ _ (F n) _ _ fun k => ?_
    exact hF (by omega : n ≤ n + N + k) _ (hB _)
  have hAL : A =ᵐ[P] L := by
    filter_upwards [ae_all_iff.2 hAB] with ω hω
    have hω' : ∀ n, (ω ∈ A ↔ ω ∈ B n) := fun n => iff_of_eq (hω n)
    refine propext ?_
    simp only [L, mem_iInter, mem_iUnion, ← hω', exists_const, forall_const]
  rw [measure_congr hAL]
  exact h L (MeasurableSpace.measurableSet_iInf.2 hL)

/-! ### Cameron-Martin -/

theorem plane0_cg : CG ⊤ plane0 (id : PlaneField → PlaneField) := by
  have H := isGauss_iff_gau.1 plane0_gauss
  exact ⟨H.prob, H.meas, fun φ hφ => ⟨_, (H.law (ker_pin circ_isPin) hφ).2⟩⟩

theorem plane0_shift (f : LQGMetric.MarkovZB.zsSub (oneW : Set ℂ)) :
    plane0.map (fun h => h + regular ⊤ f.1) ≪ plane0 := by
  have H := isGauss_iff_gau.1 plane0_gauss
  have hK := ker_pin circ_isPin
  have hd : IsDir ⊤ plane0 (id : PlaneField → PlaneField) f.1 (fun h => h (lp f)) := by
    refine ⟨(measurable_eval _).aemeasurable, ⟨fun _ => lp f, fun _ => trivial, ?_⟩, fun φ _ => ?_⟩
    · simp
    · refine (H.mul hK (φ := lp f) (ψ := φ) trivial trivial).trans ?_
      rw [pair_pin_lp circ_isPin oneW_circ]
      exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  have h := law_field plane0_cg (f.2.1.continuous.locallyIntegrable.locallyIntegrableOn _) hd
  have h2 : plane0.map (fun h => h + regular ⊤ f.1) = _ := h.symm
  rw [h2, Measure.map_id]
  exact tilt_ac _ _

/-- A bump of height one near `0`. -/
def bmp : ContDiffBump (0 : ℂ) := ⟨1 / 3, 1 / 2, by norm_num, by norm_num⟩

def cut (c : ℝ) : LQGMetric.MarkovZB.zsSub (oneW : Set ℂ) :=
  ⟨fun z => c * bmp z, contDiff_const.mul bmp.contDiff, bmp.hasCompactSupport.mul_left, by
    refine (tsupport_mul_subset_right).trans ?_
    rw [bmp.tsupport_eq]
    exact Metric.closedBall_subset_ball (by norm_num [bmp])⟩

theorem near_cut {r : ℝ} (hr : r ≤ 1 / 4) (c : ℝ) (h : PlaneField) :
    near r (h + regular ⊤ (cut c).1) = shift (near r h) c := by
  refine MoT.S03S2.fext fun φ => ?_
  rw [P50.shift_apply, near_eval, near_eval]
  change h _ + regular ⊤ (cut c).1 _ = _
  rw [regular_eval ((cut c).2.1.continuous.locallyIntegrable.locallyIntegrableOn _)]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change c * bmp z * _ = c * _
  by_cases hz : r ≤ ‖z‖
  · have h0 := asTest_off (U := ⊤) φ hz
    rw [h0, ← asTest_apply (ballWin_le ⊤ r) φ z, h0]; simp
  · rw [bmp.one_of_mem_closedBall (by simp only [bmp, Metric.mem_closedBall, dist_zero_right]; linarith),
      asTest_apply (ballWin_le ⊤ r) φ z, mul_one]

/-! ### Two independent copies -/

abbrev two : Measure (PlaneField × PlaneField) := plane0.prod plane0

theorem two_shift (c d : ℝ) :
    two.map (fun p => (p.1 + regular ⊤ (cut c).1, p.2 + regular ⊤ (cut d).1)) ≪ two := by
  have h := Measure.map_prod_map plane0 plane0 (measurable_add_fld (regular ⊤ (cut c).1))
    (measurable_add_fld (regular ⊤ (cut d).1))
  have e : two.map (fun p => (p.1 + regular ⊤ (cut c).1, p.2 + regular ⊤ (cut d).1)) = _ := h.symm
  rw [e]
  exact (plane0_shift _).prod (plane0_shift _)

/-- What the two fields show on radius `1/(n+1)`. -/
abbrev twoN (n : ℕ) : MeasurableSpace (PlaneField × PlaneField) :=
  (nearN ⊤ n).comap Prod.fst ⊔ (nearN ⊤ n).comap Prod.snd

theorem two_germ : IsTrivialSigma (⨅ n, twoN n) two := by
  refine QuantumZipper.GermZeroOne.isTrivialSigma_iInf_sup
    (fun n => (MeasurableSpace.comap_mono (nearN_le ⊤ n)).trans measurable_fst.comap_le)
    (fun n => (MeasurableSpace.comap_mono (nearN_le ⊤ n)).trans measurable_snd.comap_le)
    (fun _ _ h => MeasurableSpace.comap_mono (nearN_anti ⊤ h))
    (fun _ _ h => MeasurableSpace.comap_mono (nearN_anti ⊤ h)) ?_ ?_ ?_
  · have hi := indepFun_prod (μ := plane0) (ν := plane0) (X := fun p => p) (Y := fun p => p)
      measurable_id measurable_id
    rw [IndepFun_iff_Indep] at hi
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left hi (MeasurableSpace.comap_mono (nearN_le ⊤ 0)))
      (MeasurableSpace.comap_mono (nearN_le ⊤ 0))
  · exact MoT.S11G.trivial_iInf_comap Prod.fst_surjective measurePreserving_fst (nearN_le ⊤)
      (nearN_trivial germ_plane0)
  · exact MoT.S11G.trivial_iInf_comap Prod.snd_surjective measurePreserving_snd (nearN_le ⊤)
      (nearN_trivial germ_plane0)

theorem measurable_twoN (n : ℕ) :
    Measurable[twoN n] fun p : PlaneField × PlaneField =>
      (near (1 / ((n : ℝ) + 1)) p.1, near (1 / ((n : ℝ) + 1)) p.2) := by
  have h1 := (comap_measurable (near (1 / ((n : ℝ) + 1)) : PlaneField → _)).comp
    (@comap_measurable _ _ (nearN ⊤ n) (Prod.fst : PlaneField × PlaneField → PlaneField))
  have h2 := (comap_measurable (near (1 / ((n : ℝ) + 1)) : PlaneField → _)).comp
    (@comap_measurable _ _ (nearN ⊤ n) (Prod.snd : PlaneField × PlaneField → PlaneField))
  exact (h1.mono le_sup_left le_rfl).prodMk (h2.mono le_sup_right le_rfl)

end CriticalFK.P923
