import CriticalFK.P1209Law
import CriticalFK.P1209Avg

/-! P1209: the data of the comparison for both sides of a meeting, and the averaged
errors read with the harmonic mean itself. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open InteractingSLE.LocalSets
namespace CriticalFK.P1209
open S10 P801 P1018 P1065 P1074 P1183
open P1187 (up)

/-- The averaged error of the side `W.side s` against its intersection with `W₂.side s₂`
for a fixed sample: chart `(k, n)`, base point `z`, mean `v`, own height `c`, small part `t`
and radius `ρ` of the disc. -/
def Err (k n : ℕ) (W W₂ : S10.Wall) (s s₂ : Side) (c : ℝ) (v : ℂ → ℝ) (z : ℂ) (t ρ : ℝ) : ℝ≥0∞ :=
  P1187.J t t⁻¹ ρ (up (lft n) (sid (rationalPoint k) W s))
    (up (lft n) (punct (sid (rationalPoint k) W s ⊓ sid (rationalPoint k) W₂ s₂)))
    ((z - rationalPoint k)⁻¹ + lft n) fun y => v (bk (rationalPoint k) (y - lft n)) - c

/-- The averaged error only reads the difference off the closed set, and up to sign. -/
theorem J_congr {η T ρ : ℝ} {S C : Set ℂ} {z : ℂ} {w w' : ℂ → ℝ}
    (h : ∀ y ∈ H \ C, |w y| = |w' y|) :
    P1187.J η T ρ S C z w = P1187.J η T ρ S C z w' := by
  have e : ∀ y n, P1187.errF (P25.dn n) (P25.dn_pos n) η T S C w y =
      P1187.errF (P25.dn n) (P25.dn_pos n) η T S C w' y := by
    intro y n
    by_cases hF : P25.Fr (2 * P25.dn n) C y
    · have hy := h y (hF.sub (P25.dn_pos n) (mem_closedBall_self (P25.dn_pos n).le))
      have hy2 : w y ^ 2 = w' y ^ 2 := by rw [← sq_abs, hy, sq_abs]
      unfold P1187.errF
      congr 1
      · simp only [indicator_apply, hy]
      · simp only [indicator_apply, hy2]
    · unfold P1187.errF
      rw [indicator_of_notMem fun k => hF k.1, indicator_of_notMem fun k => hF k.1,
        indicator_of_notMem fun k => hF k.1, indicator_of_notMem fun k => hF k.1]
  unfold P1187.J P1187.errFL
  simp only [e]

variable {d : Overlap} {P P₀ : Measure d.Ω} {B : Set d.Ω} {ℛ : MeasurableSpace d.Ω} {g : d.Ω → PlaneField}
  {v : d.Ω → ℂ → ℝ}

/-- The data of a side on the sample space of an experiment. -/
def Data (d : Overlap) (P : Measure d.Ω) (𝒢 𝒥 : MeasurableSpace d.Ω) (W W₂ : d.Ω → S10.Wall)
    (s s₂ : Side) (A₀ G : Set d.Ω) (X X₂ M : PlaneTest → d.Ω → ℝ) (c : d.Ω → ℝ)
    (v : d.Ω → ℂ → ℝ) (r : d.Ω × ℂ → ℝ) : Prop :=
  @SideData d.Ω 𝒢 𝒥 d.mΩ P W W₂ s s₂ A₀ G X X₂ M c v r

theorem value_meas (hm : IsMeeting d P ℛ g v) :
    @Measurable (d.Ω × ℂ) ℝ (@Prod.instMeasurableSpace _ _ d.mΩ _) _
      fun p => P1187.value (g p.1) p.2 :=
  @P1187.measurable_value d.Ω d.mΩ ⊤ g ((joint_gm hm).mono (joint_le hm) le_rfl)

theorem value_mean (hm : IsMeeting d P ℛ g v) : ∀ᵐ ω ∂P, ω ∈ d.G →
    ∀ z ∈ points (d.U ω ⊓ d.V ω), P1187.value (g ω) z = v ω z := by
  filter_upwards [hm.mean] with ω h hG z hz
  exact P1187.value_eq le_top (h hG).1 (h hG).2 hz

/-- The data of the base side. -/
theorem data_U (hm : IsMeeting d P ℛ g v) :
    Data d P (recU d) ℛ d.wall d.other d.side d.oside univ d.G (fun φ ω => d.K ω φ)
      (fun φ ω => d.K ω φ) (fun φ ω => g ω φ) (fun ω => (d.wall ω).datum d.side) v
      (fun p => P1187.value (g p.1) p.2) := by
  have e := fun φ : PlaneTest => LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
  refine @SideData.mk d.Ω (recU d) ℛ d.mΩ P _ _ _ _ _ _ _ _ _ _ _ _
    (recU_le_joint hm) (joint_le hm) (wall_meas d) hm.measurable_other MeasurableSet.univ
    (joint_success hm) (subset_univ _) ((ae_wall_valid hm.isBase).mono fun _ h _ => h) hm.valid
    ((P202.measurable_datum d.side).comp (wall_meas d)) (fun φ => (e φ).comp (joint_hm hm))
    (fun φ => (e φ).comp (joint_hm hm)) (fun φ => (e φ).comp (joint_gm hm)) (value_meas hm)
    (fun φ => ?_) (law_J hm) (ae_of_all _ fun _ _ => rfl) ?_
  · rw [univ_inter]; exact law_U hm.isBase φ
  · filter_upwards [hm.mean, value_mean hm] with ω h h' hG
    exact ⟨(h hG).1, (h hG).2, h' hG⟩

/-- The data of the base side for the law `P₀` before conditioning, on the event `B`. -/
theorem data_U₀ (b : Before d P P₀ B) (hm : IsMeeting d P ℛ g v) :
    Data d P₀ d.base ℛ d.wall d.other d.side d.oside B (d.G ∩ B) (fun φ ω => d.K ω φ)
      (fun φ ω => d.K ω φ) (fun φ ω => g ω φ) (fun ω => (d.wall ω).datum d.side) v
      (fun p => P1187.value (g p.1) p.2) := by
  have e := fun φ : PlaneTest => LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
  have hR := joint_le hm
  refine @SideData.mk d.Ω d.base ℛ d.mΩ P₀ _ _ _ _ _ _ _ _ _ _ _ _
    hm.base_le hR hm.isBase.measurable_wall hm.measurable_other b.event
    (@MeasurableSet.inter _ ℛ _ _ (joint_success hm) (hm.base_le _ b.event)) inter_subset_right
    (b.ae_iff.1 (ae_wall_valid hm.isBase))
    ((b.ae_iff.1 hm.valid).mono fun _ h hG => h hG.2 hG.1)
    ((P202.measurable_datum d.side).comp hm.isBase.measurable_wall)
    (fun φ => (e φ).comp (joint_hm hm))
    (fun φ => (e φ).comp (joint_hm hm)) (fun φ => (e φ).comp (joint_gm hm)) (value_meas hm)
    (fun φ => ?_) (fun φ => ?_) (ae_of_all _ fun _ _ => rfl) ?_
  · have h := b.law (hm.base_le.trans hR) (law_base hm.isBase φ)
    rw [inter_comm] at h; exact h
  · have h := b.law hR (law_J hm φ)
    rw [inter_right_comm] at h; exact h
  · filter_upwards [b.ae_iff.1 hm.mean, b.ae_iff.1 (value_mean hm)] with ω h h' hG
    exact ⟨(h hG.2 hG.1).1, (h hG.2 hG.1).2, h' hG.2 hG.1⟩

/-- The data of the other side, for the lift which is normalized there. The other side is
fresh only under the law `P₀` before conditioning, so the finer event is `G ∩ B`. -/
theorem data_V (b : Before d P P₀ B) (hm : IsMeeting d P ℛ g v) :
    Data d P₀ (recV d) ℛ d.other d.wall d.oside d.side d.G (d.G ∩ B)
      (fun φ ω => d.K ω φ - d.shifts ω * (commonPeriod * mass φ))
      (fun φ ω => d.K' ω φ) (fun φ ω => g ω φ - d.shifts ω * (commonPeriod * mass φ))
      (fun ω => (d.other ω).datum d.oside) (fun ω z => v ω z - d.shifts ω * commonPeriod)
      (fun p => P1187.value (g p.1) p.2 - d.shifts p.1 * commonPeriod) := by
  have e := fun φ : PlaneTest => LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
  have hR := joint_le hm
  have nm := fun φ : PlaneTest =>
    (shifts_real hm.measurable_shifts).mul_const (commonPeriod * mass φ)
  have hcm : ∀ ω, d.V ω ⊓ d.U ω = d.U ω ⊓ d.V ω := fun ω => inf_comm _ _
  refine @SideData.mk d.Ω (recV d) ℛ d.mΩ P₀ _ _ _ _ _ _ _ _ _ _ _ _
    (recV_le_joint hm) hR (other_meas d) (hm.isBase.measurable_wall.mono hm.base_le le_rfl)
    (success_meas d)
    (@MeasurableSet.inter _ ℛ _ _ (joint_success hm) (hm.base_le _ b.event)) inter_subset_left
    b.valid ((b.ae_iff.1 (ae_wall_valid hm.isBase)).mono fun _ h hG => h hG.2)
    ((P202.measurable_datum d.oside).comp (other_meas d))
    (fun φ => ((e φ).comp (joint_hm hm)).sub ((nm φ).mono hR le_rfl))
    (fun φ => (e φ).comp b.mK') (fun φ => ((e φ).comp (joint_gm hm)).sub (nm φ))
    ((value_meas hm).sub ((((shifts_real hm.measurable_shifts).mono hR le_rfl).comp
      (@measurable_fst _ _ d.mΩ _)).mul_const _))
    (law_V b) (fun φ => ?_) (lift_test b.lift) ?_
  · have h := law_J' hm.isBase.probability hm φ
    simp only [← hcm] at h
    have h' := b.law hR h
    rw [inter_right_comm] at h'; exact h'
  · filter_upwards [b.ae_iff.1 hm.mean, b.ae_iff.1 (value_mean hm)] with ω h h' hG
    obtain ⟨h1, h2⟩ := h hG.2 hG.1
    have h3 := h' hG.2 hG.1
    rw [← hcm] at h1 h2 h3
    refine ⟨fun z hz => (h1 z hz).sub (InnerProductSpace.harmonicAt_const _), fun φ hφ => ?_,
      fun z hz => congrArg (· - (d.shifts ω : ℝ) * commonPeriod) (h3 z hz)⟩
    have hi : Integrable fun z => v ω z * φ z := by
      have hc : ContinuousOn (v ω) (points (d.V ω ⊓ d.U ω)) := fun z hz =>
        (h1 z hz).1.continuousAt.continuousWithinAt
      have h4 : Continuous fun z => v ω z * φ z := by
        refine continuous_iff_continuousAt.2 fun z => ?_
        by_cases hz : z ∈ tsupport φ
        · exact (hc.continuousAt ((d.V ω ⊓ d.U ω).isOpen.mem_nhds (hφ hz))).mul
            φ.continuous.continuousAt
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
          rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      exact h4.integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_left)
    have hj : Integrable fun z => (d.shifts ω * commonPeriod : ℝ) * φ z :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
    simp only [sub_mul]
    rw [integral_sub hi hj, ← h2 φ hφ, integral_const_mul]
    show _ - _ * (_ * ∫ z, φ z) = _
    ring

end CriticalFK.P1209
