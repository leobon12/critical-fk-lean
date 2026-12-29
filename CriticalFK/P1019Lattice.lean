import CriticalFK.P1019Rigidity
import CriticalFK.P203SignedLabels

/-! The quantitative repair recovers unequal-height STAR for the intended
same-parity disk comparisons. It does not impose a lattice on arbitrary pairs. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1019
open S10 P801

theorem height_gap_of_multiple {q w : ℝ}
    (hm : ∃ n : ℤ, q - w = (n : ℝ) * (2 * heightGap)) (hne : q ≠ w) :
    2 * heightGap ≤ |q - w| := by
  obtain ⟨n, hn⟩ := hm
  have hn0 : n ≠ 0 := by
    intro he
    rw [he, Int.cast_zero, zero_mul] at hn
    exact hne (sub_eq_zero.1 hn)
  have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  rw [hn, abs_mul, abs_of_pos (mul_pos two_pos heightGap_pos)]
  nlinarith [heightGap_pos]

theorem node_height_lattice {U : Window} {c : ℝ} {h : Fld U}
    (hh : ∀ s, P38.ActiveNode U c h s →
      P203.RootLabelSteps (P38.nodeState U c h s).1
        (P38.nodeState U c h s).2 (restrictField (P38.nodeState U c h s).1 h))
    (s : Address) (hs : P38.ActiveNode U c h s) :
    ∃ n : ℤ, (P38.nodeState U c h s).2 = c + (n : ℝ) * (2 * heightGap) := by
  induction s with
  | nil => exact ⟨0, by simp [P38.nodeState]⟩
  | cons i s ih =>
    obtain ⟨n, hn⟩ := ih hs.1
    have hi := hh s hs.1 i hs.2
    change (P38.nodeState U c h (i :: s)).2 =
        (P38.nodeState U c h s).2 - 2 * heightGap ∨
      (P38.nodeState U c h (i :: s)).2 =
        (P38.nodeState U c h s).2 + 2 * heightGap at hi
    rcases hi with hi | hi
    · refine ⟨n - 1, ?_⟩
      rw [hi, hn]
      push_cast
      ring
    · refine ⟨n + 1, ?_⟩
      rw [hi, hn]
      push_cast
      ring

theorem ae_node_height_lattice (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ s, S43.ActiveNode U c h s →
      ∃ n : ℤ, (S43.nodeState U c h s).2 = c + (n : ℝ) * (2 * heightGap) := by
  filter_upwards [P203.ae_node_labelSteps hF.1 hU c] with h hh s hs
  simpa only [P38.s43_nodeState] using
    node_height_lattice hh s (by simpa only [P38.s43_activeNode] using hs)

theorem ae_hierarchy_height_lattice (hF : S43.U6_1a)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} (hU : S43.BoundedDisk U) {c : ℝ}
    {h : Ω → Fld U} {T : Ω → Hierarchy} (hp : HasFullGibbsLaw P U c h T) :
    ∀ᵐ ω ∂P, ∀ s, (T ω).active s →
      ∃ n : ℤ, nodeHeight (T ω) s = c + (n : ℝ) * (2 * heightGap) := by
  have ha := ae_node_height_lattice hF hU c
  rw [← fullGibbs_field_law hF hp] at ha
  filter_upwards [ae_fullGibbs_sample hF hp, ae_of_ae_map hp.1.aemeasurable ha]
    with ω ht hh s hs
  rw [ht] at hs ⊢
  exact hh s (by simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq] using hs)

/-- The period-four lift preserves the period-two height lattice. -/
theorem aligned_height_multiple {c d q w : ℝ} (j : ℤ)
    (hphase : ∃ m : ℤ, c - d = (m : ℝ) * (2 * heightGap))
    (hq : ∃ m : ℤ, q = c + (m : ℝ) * (2 * heightGap))
    (hw : ∃ m : ℤ, w = d + (m : ℝ) * (2 * heightGap)) :
    ∃ m : ℤ, q - (w - (j : ℝ) * commonPeriod) = (m : ℝ) * (2 * heightGap) := by
  obtain ⟨a, ha⟩ := hphase
  obtain ⟨b, rfl⟩ := hq
  obtain ⟨e, rfl⟩ := hw
  refine ⟨a + b - e + 2 * j, ?_⟩
  unfold commonPeriod
  push_cast
  nlinarith

theorem same_lattice_treeStar {T R : Hierarchy} {O : Window} {c d : ℝ} (j : ℤ)
    (hphase : ∃ n : ℤ, c - d = (n : ℝ) * (2 * heightGap))
    (hT : ∀ s, T.active s → ∃ n : ℤ, nodeHeight T s = c + (n : ℝ) * (2 * heightGap))
    (hR : ∀ t, R.active t → ∃ n : ℤ, nodeHeight R t = d + (n : ℝ) * (2 * heightGap))
    (hstar : TreeStar T R O ((j : ℝ) * commonPeriod)) :
    ∀ s t, T.active s → R.active t → nodeWindow T s ≤ O → nodeWindow R t ≤ O →
      nodeWindow R t ≤ nodeWindow T s →
      nodeHeight T s ≠ nodeHeight R t - (j : ℝ) * commonPeriod →
      ∃ i, T.active (i :: s) ∧ nodeWindow R t ≤ nodeWindow T (i :: s) := by
  intro s t hs ht hso hto hsub hne
  exact hstar s t hs ht hso hto hsub
    (height_gap_of_multiple (aligned_height_multiple j hphase (hT s hs) (hR t ht)) hne)

theorem diskBoundary_same_lattice (p e f : Bool) :
    ∃ n : ℤ, P203.diskBoundary p e - P203.diskBoundary p f =
      (n : ℝ) * (2 * heightGap) := by
  refine ⟨(if e then 1 else 0) - (if f then 1 else 0), ?_⟩
  cases p <;> cases e <;> cases f <;>
    norm_num [P203.diskBoundary, integerHeight] <;> ring

end CriticalFK.P1019
