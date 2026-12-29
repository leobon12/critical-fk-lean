import CriticalFK.P1002Plan

/-! P1107: the field-only conditional disk integral (P1002.Gap2). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1107
open S49 ST3 P719 P1002
attribute [local irreducible] P607.halfTest P467.nrm

/-- The test after integration of the independent loops. -/
def fieldTest (F : Core → ℝ≥0∞) (p : PField × ℝ) : ℝ≥0∞ := ∫⁻ Γ, F (p.1, Γ) ∂nest

theorem measurable_fieldTest {F : Core → ℝ≥0∞} (mF : Measurable F) :
    Measurable (fieldTest F) :=
  mF.lintegral_prod_right'.comp measurable_fst

theorem diskTest_dil {F : Core → ℝ≥0∞} (mF : Measurable F) {h : HField}
    (hh : h ∈ P610.GF) {a : ℝ} (ha : 0 < a) :
    diskTest F (P467.dl a h) = diskTest F h :=
  P607.halfTest_dil (measurable_fieldTest mF) 0 (P610.good_GA hh.1) ha

theorem invariant_diskTest {F : Core → ℝ≥0∞} (mF : Measurable F) :
    S44.DuoInvariant ((Prod.fst ⁻¹' P610.GF).indicator
      (fun x : S44.Duo => diskTest F x.1)) := by
  intro x a ha
  change (Prod.fst ⁻¹' P610.GF).indicator (fun x : S44.Duo => diskTest F x.1) (P467.dd a x) =
    (Prod.fst ⁻¹' P610.GF).indicator (fun x : S44.Duo => diskTest F x.1) x
  by_cases hx : x.1 ∈ P610.GF
  · rw [indicator_of_mem (show P467.dd a x ∈ Prod.fst ⁻¹' P610.GF from (P610.dl_GF ha).2 hx),
      indicator_of_mem (show x ∈ Prod.fst ⁻¹' P610.GF from hx)]
    exact diskTest_dil mF hx ha
  · rw [indicator_of_notMem (show P467.dd a x ∉ Prod.fst ⁻¹' P610.GF from
        fun h => hx ((P610.dl_GF ha).1 h)),
      indicator_of_notMem (show x ∉ Prod.fst ⁻¹' P610.GF from hx)]

/-- The marked half-plane field integrates every disk test to the core law. -/
theorem marked_diskTest {F : Core → ℝ≥0∞} (mF : Measurable F) {q : ℝ × ℝ}
    (hq : q ∈ S41.quadrant)
    (hg : ∀ᵐ d ∂S05.J 2 (q.2, q.1), P281.markedVer 2 d ∈ P610.GF) :
    ∫⁻ d, diskTest F (P281.markedVer 2 d) ∂S05.J 2 (q.2, q.1) =
      ∫⁻ y, F y ∂coreLaw (q.1 + q.2) := by
  have m := measurable_fieldTest mF
  have hp : (q.2, q.1) ∈ F04.positiveQuadrant := ⟨hq.2, hq.1⟩
  have hl : 0 < q.2 + q.1 := add_pos hp.1 hp.2
  calc
    _ = ∫⁻ d, P607.rootedTest (fieldTest F) 0
          (S44.rootedDisk (S41.markedField 2 d) true) ∂S05.J 2 (q.2, q.1) := by
      apply lintegral_congr_ae
      filter_upwards [hg, P281.J_marks P149.local_chaos hq] with d hd hm
      rw [P281.marked_ver hm]
      exact (P607.rootedTest_half m 0 (P610.good_GA hd.1)).symm
    _ = ∫⁻ d, P607.rootedTest (fieldTest F) 0 d ∂S05.K 2 (q.2 + q.1) :=
      P468.critical_rooted_integral _ hp true
        ((P607.measurable_rootedTest m).comp (measurable_id.prodMk measurable_const))
        (P607.rootedTest_invariant m 0)
    _ = ∫⁻ h, fieldTest F (h, 0) ∂discLaw 2 (q.2 + q.1) := P607.root_integral_disc hl m 0
    _ = _ := by
      rw [add_comm q.2 q.1, coreLaw, lintegral_prod _ mF.aemeasurable]
      rfl

theorem Gap2_of : CriticalFK.P1002.Gap2 := by
  intro F mF
  have mD := measurable_diskTest mF
  filter_upwards [P610.mean_identify 0 (f := fun x => diskTest F x.1)
    (mD.comp measurable_fst) (invariant_diskTest mF), P610.marked_GF,
    P467.ae_ms (Or.inl rfl : P467.W23 2)] with q he hg hq
  rw [← marked_diskTest mF hq.1 hg]
  calc
    _ = ∫⁻ h, ∫⁻ _ψ, diskTest F (P467.nrm h) ∂(S41.heights 0 0).law ∂P467.kb 2 q := by
      simp
    _ = ∫⁻ x, diskTest F (P610.zeroLevel 0 x).1 ∂P467.kd 2 (S41.heights 0 0) q :=
      P467.mean_kd 2 (S41.heights 0 0) (F := fun x => diskTest F x.1)
        (mD.comp measurable_fst) q
    _ = _ := he
    _ = _ := by simp [P610.kernelVersion]

end CriticalFK.P1107
#print axioms CriticalFK.P1107.Gap2_of
