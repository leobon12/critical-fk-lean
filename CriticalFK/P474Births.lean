import CriticalFK.P474Prefixes
import CriticalFK.P100Match

/-! The rational-probe enumeration is preserved by common geometric prefixes. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem mem_target_before_birth (d : S05.MarkedD) (g : S05.Geometry) (q : ℂ)
    {r : ℝ≥0} (hr : (r : ℝ≥0∞) < S05.birthTime d g q) :
    q ∈ S05.targetComponent d g r := by
  by_contra hn
  exact (not_le_of_gt hr) (iInf_le_of_le ⟨r, hn⟩ le_rfl)

theorem birth_eq_of_first_exit (d : S05.MarkedD) (g : S05.Geometry) (q : ℂ)
    {s : ℝ≥0} (hs : q ∉ S05.targetComponent d g s)
    (hp : ∀ r < s, q ∈ S05.targetComponent d g r) :
    S05.birthTime d g q = s := by
  refine le_antisymm (iInf_le_of_le ⟨s, hs⟩ le_rfl) (le_iInf fun r => ?_)
  exact ENNReal.coe_le_coe.2 (le_of_not_gt fun hr => r.2 (hp r.1 hr))

theorem cut_off_target {d : S05.MarkedD} {g : S05.Geometry} {q : ℂ}
    (hd : P112.Marks d) (hg : P103.Tame g) (hq : P100.Cuts d g q) :
    q ∉ S05.targetComponent d g (S05.birthTime d g q).toNNReal := by
  intro hn
  exact hq.2.2.2 (P112.comp_eq hq.comp
    (P112.target_spec hd hg _).1 hq.2.2.1 hn)

theorem birth_prefix {d e : S05.MarkedD} {g h : S05.Geometry} {q : ℂ}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hd : P112.Marks d) (hg : P103.Tame g)
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0)
    (hT : ∀ r ≤ s, S05.targetComponent d g r = S05.targetComponent e h (φ r))
    (hq : P100.Cuts d g q) (hb : (S05.birthTime d g q).toNNReal ≤ s) :
    S05.birthTime e h q = φ (S05.birthTime d g q).toNNReal := by
  let b := (S05.birthTime d g q).toNNReal
  have eb : S05.birthTime d g q = (b : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal hq.2.1.ne).symm
  apply birth_eq_of_first_exit
  · rw [← hT b hb]
    exact cut_off_target hd hg hq
  · intro u hu
    have huI : u ∈ φ '' Icc 0 b := by
      rw [prefix_image hc hm h0 hb]
      exact ⟨zero_le, hu.le⟩
    obtain ⟨r, hr, rfl⟩ := huI
    have hrb : r < b :=
      (hm.lt_iff_lt ⟨hr.1, hr.2.trans hb⟩ ⟨zero_le, hb⟩).1 hu
    rw [← hT r (hr.2.trans hb)]
    apply mem_target_before_birth
    rw [eb]
    exact ENNReal.coe_lt_coe.2 hrb

theorem born_prefix {d e : S05.MarkedD} {g h : S05.Geometry} {q : ℂ}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hd : P112.Marks d) (hg : P103.Tame g)
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0)
    (hT : ∀ r ≤ s, S05.targetComponent d g r = S05.targetComponent e h (φ r))
    (hC : ∀ r ≤ s, S05.complementAt d g r = S05.complementAt e h (φ r))
    (hq : P100.Cuts d g q) (hb : (S05.birthTime d g q).toNNReal ≤ s) :
    S05.bornRegion d g q = S05.bornRegion e h q := by
  unfold S05.bornRegion
  rw [birth_prefix hd hg hc hm h0 hT hq hb, ENNReal.toNNReal_coe, hC _ hb]

theorem cuts_prefix {d e : S05.MarkedD} {g h : S05.Geometry} {q : ℂ}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hd : P112.Marks d) (hg : P103.Tame g)
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0)
    (hT : ∀ r ≤ s, S05.targetComponent d g r = S05.targetComponent e h (φ r))
    (hC : ∀ r ≤ s, S05.complementAt d g r = S05.complementAt e h (φ r))
    (hq : P100.Cuts d g q) (hb : (S05.birthTime d g q).toNNReal ≤ s) :
    P100.Cuts e h q := by
  have et := birth_prefix hd hg hc hm h0 hT hq hb
  have eU := born_prefix hd hg hc hm h0 hT hC hq hb
  refine ⟨hq.1, ?_, ?_, ?_⟩
  · rw [et]; exact ENNReal.coe_lt_top
  · rw [← eU]; exact hq.2.2.1
  · rw [et, ENNReal.toNNReal_coe, ← eU, ← hT _ hb]
    exact hq.2.2.2

/-- The same probe records the same cut region and chart. Signs and side labels
are separate obligations; this lemma uses only the trace and target components. -/
theorem raw_prefix_chart {γ : ℝ} {d e : S05.MarkedD} {g h : S05.Geometry}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hd : P112.Marks d) (hg : P103.Tame g)
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0)
    (hT : ∀ r ≤ s, S05.targetComponent d g r = S05.targetComponent e h (φ r))
    (hC : ∀ r ≤ s, S05.complementAt d g r = S05.complementAt e h (φ r))
    {n : ℕ} {ch : S05.PinchDisk S05.D}
    (hn : S05.rawCut γ d g n = some ch) (hs : ch.time ≤ s) :
    ∃ ch', S05.rawCut γ e h n = some ch' ∧
      ch'.time = φ ch.time ∧ ch'.chart = ch.chart := by
  obtain ⟨hq, hi, rfl⟩ := P100.raw_iff.1 hn
  change (S05.birthTime d g (S05.rationalPoint n)).toNNReal ≤ s at hs
  have et := birth_prefix hd hg hc hm h0 hT hq hs
  have eU := born_prefix hd hg hc hm h0 hT hC hq hs
  refine ⟨P100.recd γ e h (S05.rationalPoint n), P100.raw_iff.2
    ⟨cuts_prefix hd hg hc hm h0 hT hC hq hs, ?_, rfl⟩, ?_, ?_⟩
  · rw [← eU]; exact hi
  · change (S05.birthTime e h _).toNNReal = _
    rw [et, ENNReal.toNNReal_coe]
    rfl
  · exact congrArg S05.componentChart eU.symm

end CriticalFK.P474
