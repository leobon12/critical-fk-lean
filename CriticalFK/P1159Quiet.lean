import CriticalFK.P1159Defs
import CriticalFK.P1311Law
import CriticalFK.P1179Marks
import CriticalFK.P599Cut

/-! P1159: almost all marks avoid the jump times of the limit tree, jointly in sample and marks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153

variable {Ω : Type} [MeasurableSpace Ω]

/-! Marks avoid the jumps of the limit tree. -/

/-- The jump of the node at a at a time; 0 if there is no node. -/
def jumpAt (a : S12.Address) (q : S12.PrimaryInput × ℝ≥0) : ℝ :=
  Sum.elim (fun _ => 0) (fun v => G (path v) q.2) (q.1 a)

theorem jumpAt_measurable (a : S12.Address) : Measurable (jumpAt a) := by
  have h1 : Measurable fun q : S12.PrimaryNode × ℝ≥0 => G (path q.1) q.2 :=
    P1311.G_measurable.comp ((P661.path_measurable.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable (fun q : (Unit × ℝ≥0) ⊕ (S12.PrimaryNode × ℝ≥0) =>
      Sum.elim (fun _ => (0 : ℝ)) (fun q => G (path q.1) q.2) q) := measurable_const.sumElim h1
  have h3 := h2.comp (MeasurableEquiv.sumProdDistrib Unit S12.PrimaryNode ℝ≥0).measurable
  have h4 : Measurable fun q : (Unit ⊕ S12.PrimaryNode) × ℝ≥0 => Sum.elim (fun _ => (0 : ℝ)) (fun v => G (path v) q.2) q.1 := by
    convert h3 using 1
    funext ⟨u, τ⟩
    cases u <;> rfl
  have h5 : Measurable fun q : S12.PrimaryInput × ℝ≥0 => (q.1 a, q.2) :=
    ((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd
  exact h4.comp h5

theorem jumps_countable (x : S12.SidePath) : {τ | G x τ ≠ 0}.Countable := by
  have h : {τ | G x τ ≠ 0} ⊆ ⋃ n : ℕ, {τ | τ ≤ (n : ℝ≥0) ∧ 1 / ((n : ℝ) + 1) ≤ |G x τ|} := by
    intro τ hτ
    obtain ⟨n, hn⟩ := exists_nat_ge (τ : ℝ≥0)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hτ)
    refine mem_iUnion.2 ⟨max n k, hn.trans (by exact_mod_cast le_max_left _ _), le_trans ?_ hk.le⟩
    have : (k : ℝ) ≤ (max n k : ℕ) := by exact_mod_cast le_max_right _ _
    gcongr
  exact (countable_iUnion fun n : ℕ => (finite_big x n (show 0 < 1 / ((n : ℝ) + 1) by positivity)).countable).mono h

theorem quiet_ae {μ : Measure Ω} [SFinite μ] {f : Ω → S12.PrimaryInput} (hf : AEMeasurable f μ) :
    ∀ᵐ z ∂μ.prod mosaicMarkLaw, Quiet (f z.1) z.2.1 := by
  have := P599.Cut.markLaw_sfinite
  have key : ∀ (a : S12.Address) (lo hi : ℚ) (k : ℕ), lo < hi → ∀ᵐ z ∂μ.prod mosaicMarkLaw,
      0 ≤ (lo : ℝ) → jumpAt a (f z.1, (mosaicTime z.2 (.mark lo hi k)).toNNReal) = 0 := by
    intro a lo hi k hlt
    have hm : Measurable fun m : MosaicMarks => (mosaicTime m (.mark lo hi k)).toNNReal := by
      have h1 : Measurable fun m : MosaicMarks => m.1 (4, [], k) := (measurable_pi_apply _).comp measurable_fst
      exact ((h1.const_mul _).const_add _).real_toNNReal
    have hS : MeasurableSet {z : Ω × MosaicMarks | 0 ≤ (lo : ℝ) →
        jumpAt a (hf.mk f z.1, (mosaicTime z.2 (.mark lo hi k)).toNNReal) = 0} := by
      have h1 := (jumpAt_measurable a).comp ((hf.measurable_mk.comp measurable_fst).prodMk (hm.comp measurable_snd))
      exact MeasurableSet.imp (.const _) (h1 (measurableSet_singleton 0))
    have h2 : ∀ᵐ z ∂μ.prod mosaicMarkLaw, 0 ≤ (lo : ℝ) →
        jumpAt a (hf.mk f z.1, (mosaicTime z.2 (.mark lo hi k)).toNNReal) = 0 := by
      refine (Measure.ae_prod_iff_ae_ae hS).2 (.of_forall fun ω => ?_)
      rcases h : hf.mk f ω a with u | v
      · exact .of_forall fun m _ => by simp [jumpAt, h]
      · have hc : ((fun τ : ℝ≥0 => (τ : ℝ)) '' {τ | G (path v) τ ≠ 0}).Countable := (jumps_countable _).image _
        filter_upwards [P1179.marks_avoid_countable hc] with m hm hlo
        obtain ⟨h1, -, h3⟩ := hm lo hi k hlt
        by_contra hne
        refine h3 ⟨_, ?_, Real.coe_toNNReal _ (hlo.trans h1.le)⟩
        simpa [jumpAt, h] using hne
    have h3 : ∀ᵐ z ∂μ.prod mosaicMarkLaw, f z.1 = hf.mk f z.1 := Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk
    filter_upwards [h2, h3] with z h4 h5
    rwa [h5]
  have h : ∀ᵐ z ∂μ.prod mosaicMarkLaw, ∀ (a : S12.Address) (lo hi : ℚ) (k : ℕ), lo < hi → 0 ≤ (lo : ℝ) →
      jumpAt a (f z.1, (mosaicTime z.2 (.mark lo hi k)).toNNReal) = 0 := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun lo => ae_all_iff.2 fun hi => ae_all_iff.2 fun k => ?_
    by_cases hlt : lo < hi
    · exact (key a lo hi k hlt).mono fun z h _ => h
    · exact .of_forall fun z h => absurd h hlt
  filter_upwards [h] with z hz a v hv lo hi k hlo hlt
  have := hz a lo hi k hlt hlo
  simp only [jumpAt, hv, Sum.elim_inr] at this
  exact this

end CriticalFK.P1159
#print axioms CriticalFK.P1159.quiet_ae
