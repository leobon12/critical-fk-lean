import CriticalFK.P203SignedReadout

/-! The actual labels of the disk reader lie in the required parity class.
The only local-set input is the label clause of the two-valued coupling,
transferred to every active cell of the same field. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

def RootLabelSteps (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  ∀ i, CellIndex U (rootLayer U c h) i →
    (rootLayer U c h).label i = c - 2 * heightGap ∨
    (rootLayer U c h).label i = c + 2 * heightGap

theorem measurable_rootLabelSteps (hF : TwoValuedFamilySpec twoValuedFamily) :
    MeasurableLocalProperty RootLabelSteps := by
  intro V
  let A := P202.firstLayer V
  have hA : Measurable A := P202.measurable_firstLayer hF V
  have hl : MeasurableSet {p : Window × ℝ × Fld V |
      ∀ i, CellIndex p.1 (A p) i →
        (A p).label i = p.2.1 - 2 * heightGap ∨
        (A p).label i = p.2.1 + 2 * heightGap} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact ((measurable_fst.prodMk hA) (P202.measurableSet_cellIndex i)).imp
      ((measurableSet_eq_fun ((P202.measurable_label_apply i).comp hA)
        (measurable_snd.fst.sub_const _)).union
      (measurableSet_eq_fun ((P202.measurable_label_apply i).comp hA)
        (measurable_snd.fst.add_const _)))
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  convert hle.inter hl using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp [hp, RootLabelSteps, A, P202.firstLayer, rootLayer]
  · simp only [mem_ofPred_eq, mem_inter_iff, hp, false_and]

theorem ae_node_labelSteps (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ s, ActiveNode U c h s →
      RootLabelSteps (nodeState U c h s).1 (nodeState U c h s).2
        (restrictField (nodeState U c h s).1 h) := by
  apply ae_all_node_properties hF (measurable_rootLabelSteps hF) _ hU c
  intro V hV b
  have hm := rootLayer_map hF hV b
  have hh := ae_of_ae_map (measurable_id.prodMk hm.1).aemeasurable hm.2.2.2.1
  exact hh.mono fun k hk => hk.2.2.2

theorem node_height_lattice {U : Window} {m : ℤ} {h : Fld U}
    (hh : ∀ s, ActiveNode U (integerHeight m) h s →
      RootLabelSteps (nodeState U (integerHeight m) h s).1
        (nodeState U (integerHeight m) h s).2
        (restrictField (nodeState U (integerHeight m) h s).1 h))
    (s : List ℕ) (hs : ActiveNode U (integerHeight m) h s) :
    ∃ k : ℤ, (nodeState U (integerHeight m) h s).2 = integerHeight (m + 2 * k) := by
  induction s with
  | nil => exact ⟨0, by simp [nodeState]⟩
  | cons i s ih =>
    obtain ⟨k, hk⟩ := ih hs.1
    have hi := hh s hs.1 i hs.2
    change (nodeState U (integerHeight m) h (i :: s)).2 =
        (nodeState U (integerHeight m) h s).2 - 2 * heightGap ∨
      (nodeState U (integerHeight m) h (i :: s)).2 =
        (nodeState U (integerHeight m) h s).2 + 2 * heightGap at hi
    rcases hi with hi | hi
    · refine ⟨k - 1, ?_⟩
      rw [hi, hk]
      unfold integerHeight
      push_cast
      ring
    · refine ⟨k + 1, ?_⟩
      rw [hi, hk]
      unfold integerHeight
      push_cast
      ring

theorem midpointResidue_step (m : ℤ) (e : ℤ) :
    midpointResidue (integerHeight m) (integerHeight m + (2 * (e : ℝ)) * heightGap) =
      (m + e) % 4 := by
  have he : (integerHeight m + (integerHeight m + (2 * (e : ℝ)) * heightGap)) /
      (2 * heightGap) = ((m + e : ℤ) : ℝ) := by
    unfold integerHeight
    push_cast
    field_simp [heightGap_pos.ne']
    ring
  simp only [midpointResidue, he, Int.floor_intCast]

theorem nodeWall_parity {U : Window} {m : ℤ} {h : Fld U}
    (hh : ∀ s, ActiveNode U (integerHeight m) h s →
      RootLabelSteps (nodeState U (integerHeight m) h s).1
        (nodeState U (integerHeight m) h s).2
        (restrictField (nodeState U (integerHeight m) h s).1 h))
    (s : List ℕ) (hn : s ≠ []) (hs : ActiveNode U (integerHeight m) h s) :
    (nodeWall U (integerHeight m) h s).level % 2 = (m + 1) % 2 := by
  cases s with
  | nil => exact (hn rfl).elim
  | cons i s =>
    obtain ⟨k, hk⟩ := node_height_lattice hh s hs.1
    have hi := hh s hs.1 i hs.2
    change (nodeState U (integerHeight m) h (i :: s)).2 =
        (nodeState U (integerHeight m) h s).2 - 2 * heightGap ∨
      (nodeState U (integerHeight m) h (i :: s)).2 =
        (nodeState U (integerHeight m) h s).2 + 2 * heightGap at hi
    change midpointResidue _ _ % 2 = _
    rcases hi with hi | hi
    · rw [hi, hk]
      have he : integerHeight (m + 2 * k) - 2 * heightGap =
          integerHeight (m + 2 * k) + (2 * ((-1 : ℤ) : ℝ)) * heightGap := by
        push_cast
        ring
      rw [he, midpointResidue_step]
      omega
    · rw [hi, hk]
      have he : integerHeight (m + 2 * k) + 2 * heightGap =
          integerHeight (m + 2 * k) + (2 * ((1 : ℤ) : ℝ)) * heightGap := by norm_num
      rw [he, midpointResidue_step]
      omega

end CriticalFK.P203
