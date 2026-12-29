import CriticalFK.P131Section
import CriticalFK.P130Field
import CriticalFK.P131Finite
import CriticalFK.P131Transfer

/-! P131: the sample space of a disk with two marks of its boundary length, and the law of the disk in the
centered chart of the two marks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P91

variable {γ s : ℝ}

/-- The second mark. -/
def markKer : Kernel RootedState ℂ := lenOf (Prod.fst : RootedState → DiskState) measurable_fst
instance : IsFiniteKernel markKer := by unfold markKer; infer_instance

theorem markKer_apply (p : RootedState) : markKer p = lengthProbability p.1.2.2 := rfl

theorem sampled_comp [IsProbabilityMeasure (diskLaw γ s)] : sampledRootLaw γ s = (diskLaw γ s) ⊗ₘ (lenOf id measurable_id) := by
  ext B hB
  rw [sampled_eq, graph_apply _ hB, Measure.compProd_apply hB]

/-- The coordinate on the line of a point of the circle. -/
def co (q : ℂ) : ℝ := (uncayley q).re

theorem measurable_co : Measurable co := by
  unfold co uncayley
  exact Complex.measurable_re.comp ((measurable_const.mul (measurable_const.add measurable_id)).div (measurable_const.sub measurable_id))

theorem uncayley_cayley {z : ℂ} (hz : 0 ≤ z.im) : uncayley (S04.cayley z) = z := by
  have h := add_I_ne hz
  have hI := Complex.I_ne_zero
  have e : (1 : ℂ) - S04.cayley z = 2 * Complex.I / (z + Complex.I) := by
    rw [S04.cayley, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
  have e' : Complex.I * (1 + S04.cayley z) = z * (2 * Complex.I) / (z + Complex.I) := by
    rw [S04.cayley, eq_div_iff h, mul_assoc, add_mul, div_mul_cancel₀ _ h]; ring
  rw [uncayley, e, e', div_div_div_cancel_right₀ h, mul_div_cancel_right₀ _ (by simp)]

theorem co_cayley (x : ℝ) : co (S04.cayley x) = x := by
  rw [co, uncayley_cayley (by simp)]; simp

theorem co_bd {x : ℝ} (hx : x ≠ 0) : co (bd x) = x := by rw [bd_ne hx, co_cayley]

/-! ## The boundary measure read from the field -/

theorem measurable_half (γ : ℝ) : Measurable (halfLength γ) := by
  by_cases h : γ = 2
  · have e : halfLength γ = fun h => ENNReal.ofReal (boundaryScale γ) • boundaryCritical hWin {0}ᶜ h := by
      funext k; unfold halfLength boundaryInitial; rw [ite_eq_left h]
    rw [e]
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    exact ((Measure.measurable_coe hB).comp (P130.measurable_boundaryCritical S08L.flat_zero)).const_mul _
  · exact measurable_halfLength h

/-- The length measure of a field of the strip, on the circle. -/
def lenM (γ : ℝ) (h : StripField) : FiniteMeasure ℂ := finiteVersion ((halfLength γ (ofStrip γ h)).map bd)

theorem measurable_lenM (γ : ℝ) : Measurable (lenM γ) :=
  measurable_finiteVersion.comp ((Measure.measurable_map _ measurable_bd).comp ((measurable_half γ).comp (measurable_ofStrip γ)))

theorem state_len (γ : ℝ) (h : StripField) : (diskState γ h).2.2 = lenM γ h := lengthState_eq γ h

theorem measurableSet_eqFM {X : Type*} [MeasurableSpace X] {f g : X → FiniteMeasure ℂ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x = g x} := measurableSet_eq_fun hf hg

/-! ## The three facts about the disk which are used -/

/-- What is used of the laws of Section 4. -/
structure Data (γ s : ℝ) : Prop where
  pos : 0 < γ
  le : γ ≤ 2
  s_pos : 0 < s
  prob : IsProbabilityMeasure (diskLaw γ s)
  meas : Measurable fun ω => diskState γ (S04.diskField γ s ω)
  circle : ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s
  mark : MarkingIdentity γ s
  sub : Subcritical γ ∨ γ = 2

theorem Data.field (H : Data γ s) : Measurable (S04.diskField γ s) := measurable_fst.comp H.meas

theorem Data.shape (H : Data γ s) : IsProbabilityMeasure (shapeLaw γ) := by
  have : IsProbabilityMeasure ((shapeLaw γ).map fun ω => diskState γ (S04.diskField γ s ω)) := H.prob
  exact Measure.isProbabilityMeasure_of_map H.meas.aemeasurable

/-- The sample with two marks. -/
def twoLaw (γ s : ℝ) : Measure (RootedState × ℂ) := (sampledRootLaw γ s) ⊗ₘ markKer

theorem Data.root (H : Data γ s) : IsProbabilityMeasure (sampledRootLaw γ s) := by
  have := H.prob; exact sampled_prob H.s_pos H.circle

theorem Data.one (H : Data γ s) : ∀ᵐ p ∂sampledRootLaw γ s, markKer p univ = 1 := by
  filter_upwards [sampled_good H.s_pos H.circle] with p hp
  exact (lengthProbability_prob H.s_pos hp.1).measure_univ

theorem Data.two (H : Data γ s) : IsProbabilityMeasure (twoLaw γ s) := ⟨by
  have := H.root
  rw [twoLaw, Measure.compProd_apply MeasurableSet.univ, lintegral_congr_ae (g := fun _ => 1) (H.one.mono fun p hp => by simpa using hp)]
  simp⟩

/-- The measurable facts about the sample. -/
def Nice (γ s : ℝ) (q : RootedState × ℂ) : Prop :=
  CircleLength q.1.1.2.2 s ∧ q.1.1.2.2 = lenM γ q.1.1.1 ∧ q.1.2 ∈ boundaryCircle ∧ q.2 ∈ boundaryCircle ∧
    S04.cayley (co q.1.2) = q.1.2 ∧ S04.cayley (co q.2) = q.2

theorem cay_co {q : ℂ} (h : q ∈ boundaryCircle) (h1 : q ≠ 1) : S04.cayley (co q) = q := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, S04.cayley x = q := by
    have hq : ‖q‖ = 1 := h
    have h2 : (1 : ℂ) - q ≠ 0 := sub_ne_zero.2 h1.symm
    refine ⟨co q, ?_⟩
    have him : (co q : ℂ) = uncayley q := by
      rw [co, ← Complex.conj_eq_iff_re, uncayley]
      have hzz : (starRingEnd ℂ) q * q = 1 := by rw [Complex.conj_mul', hq]; simp
      have h3 : (1 : ℂ) - (starRingEnd ℂ) q ≠ 0 := by
        intro h; apply h2
        simpa using congrArg (starRingEnd ℂ) h
      simp only [map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I]
      rw [div_eq_div_iff h3 h2]
      linear_combination (2 * Complex.I) * hzz
    rw [him, S04.cayley, uncayley]
    have h3 : Complex.I * (1 + q) / (1 - q) + Complex.I = 2 * Complex.I / (1 - q) := by field_simp; ring
    have h4 : Complex.I * (1 + q) / (1 - q) - Complex.I = 2 * Complex.I * q / (1 - q) := by field_simp; ring
    rw [h3, h4]
    have hI := Complex.I_ne_zero
    field_simp
  rw [← hx, co_cayley]

theorem Data.state (H : Data γ s) : ∀ᵐ d ∂diskLaw γ s, d.2.2 = lenM γ d.1 := by
  refine (ae_map_iff H.meas.aemeasurable (measurableSet_eqFM measurable_snd.snd ((measurable_lenM γ).comp measurable_fst))).2 ?_
  exact Eventually.of_forall fun ω => state_len γ _

theorem measurable_cayley' : Measurable S04.cayley := (measurable_id.sub_const _).div (measurable_id.add_const _)

theorem len_ae (hs : 0 < s) {ν : Measure ℂ} (h : CircleLength ν s) : ∀ᵐ q ∂lengthProbability ν, q ∈ boundaryCircle ∧ S04.cayley (co q) = q := by
  have h1 : ∀ᵐ q ∂lengthProbability ν, q ≠ 1 := by
    have h2 : lengthProbability ν {1} = 0 := by rw [lengthProbability, Measure.smul_apply, h.2.2.1, smul_zero]
    exact measure_eq_zero_iff_ae_notMem.1 h2
  filter_upwards [lengthProbability_circle h, h1] with q a b using ⟨a, cay_co a b⟩

theorem Data.nice (H : Data γ s) : ∀ᵐ q ∂twoLaw γ s, Nice γ s q := by
  have := H.root; have := H.prob
  have mc : MeasurableSet {q : ℂ | S04.cayley (co q) = q} :=
    measurableSet_eq_fun (measurable_cayley'.comp (Complex.measurable_ofReal.comp measurable_co)) measurable_id
  have mN : MeasurableSet {q : RootedState × ℂ | Nice γ s q} :=
    ((measurableSet_circleLength s).preimage measurable_fst.fst.snd.snd).inter
      ((measurableSet_eqFM measurable_fst.fst.snd.snd ((measurable_lenM γ).comp measurable_fst.fst.fst)).inter
        ((measurableSet_circle.preimage measurable_fst.snd).inter ((measurableSet_circle.preimage measurable_snd).inter
          ((mc.preimage measurable_fst.snd).inter (mc.preimage measurable_snd)))))
  refine (Measure.ae_compProd_iff mN).2 ?_
  rw [sampled_comp]
  have m1 : MeasurableSet {p : RootedState | (CircleLength p.1.2.2 s ∧ p.1.2.2 = lenM γ p.1.1) ∧ p.2 ∈ boundaryCircle ∧ S04.cayley (co p.2) = p.2} :=
    (((measurableSet_circleLength s).preimage measurable_fst.snd.snd).inter
      (measurableSet_eqFM measurable_fst.snd.snd ((measurable_lenM γ).comp measurable_fst.fst))).inter
      ((measurableSet_circle.preimage measurable_snd).inter (mc.preimage measurable_snd))
  have h1 : ∀ᵐ p ∂(diskLaw γ s) ⊗ₘ (lenOf id measurable_id), (CircleLength p.1.2.2 s ∧ p.1.2.2 = lenM γ p.1.1) ∧ p.2 ∈ boundaryCircle ∧ S04.cayley (co p.2) = p.2 := by
    refine (Measure.ae_compProd_iff m1).2 ?_
    filter_upwards [H.circle, H.state] with d h1 h2
    filter_upwards [len_ae H.s_pos h1] with q hq using ⟨⟨h1, h2⟩, hq⟩
  filter_upwards [h1] with p hp
  filter_upwards [len_ae H.s_pos hp.1.1] with q hq using ⟨hp.1.1, hp.1.2, hp.2.1, hq.1, hp.2.2, hq.2⟩

end CriticalFK.P131
