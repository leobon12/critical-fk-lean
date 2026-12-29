import CriticalFK.S43Statements
import CriticalFK.P38JordanNesting

/-! A simple boundary determines its
loop, so the full readout and its law are unique before constructing them. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3 S10

theorem s43_nodeState (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) :
    S43.nodeState U c h s = nodeState U c h s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [S43.nodeState, nodeState, ih]
    rw [ih]

theorem s43_nodeLayer (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) :
    S43.nodeLayer U c h s = nodeLayer U c h s := by
  simp only [S43.nodeLayer, nodeLayer, s43_nodeState]
  rw [s43_nodeState]

theorem s43_activeNode (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) :
    S43.ActiveNode U c h s ↔ ActiveNode U c h s := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [S43.ActiveNode, ActiveNode, s43_nodeState, s43_nodeLayer, ih]

def s43ActiveEquiv (U : Window) (c : ℝ) (h : Fld U) :
    {s : List ℕ // s ≠ [] ∧ S43.ActiveNode U c h s} ≃ ActiveIndex U c h :=
  Equiv.subtypeEquivRight (fun s => and_congr_right fun _ => s43_activeNode U c h s)

theorem s43_readout_iff {U : Window} {c : ℝ} {h : Fld U} {Γ : LoopCollection} :
    S43.IsNestedReadout U c h Γ ↔
      IsNestedReadout U c h Γ ∧ ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨⟨(s43ActiveEquiv U c h).symm.trans e, fun s => ?_⟩, fun i => ?_⟩
    · simpa only [Equiv.trans_apply, s43_nodeState, s43ActiveEquiv,
      Equiv.subtypeEquivRight_apply, Equiv.subtypeEquivRight_symm_apply] using
        (he ((s43ActiveEquiv U c h).symm s)).2
    · simpa only [e.apply_symm_apply] using (he (e.symm i)).1
  · rintro ⟨⟨e, he⟩, hs⟩
    refine ⟨(s43ActiveEquiv U c h).trans e, fun s => ⟨hs _, ?_⟩⟩
    simpa only [Equiv.trans_apply, s43_nodeState, s43ActiveEquiv,
      Equiv.subtypeEquivRight_apply, Equiv.subtypeEquivRight_symm_apply] using he (s43ActiveEquiv U c h s)

theorem s43_readout_unique {U : Window} {c : ℝ} {h : Fld U} {Γ Δ : LoopCollection}
    (hΓ : S43.IsNestedReadout U c h Γ) (hΔ : S43.IsNestedReadout U c h Δ) : Γ = Δ := by
  obtain ⟨hΓ, hsΓ⟩ := s43_readout_iff.1 hΓ
  obtain ⟨hΔ, hsΔ⟩ := s43_readout_iff.1 hΔ
  exact nested_readout_unique hΓ hΔ hsΓ hsΔ

theorem onSphere_injective : Function.Injective onSphere := by
  intro U V h
  apply SetLike.coe_injective
  exact (Set.image_injective.mpr (Option.some_injective ℂ)) h

theorem s43_disk_law_unique {U : Set Sphere} {ν μ : ProbabilityMeasure LoopCollection}
    (hν : S43.IsNestedCLE4In U ν) (hμ : S43.IsNestedCLE4In U μ) : ν = μ := by
  obtain ⟨W, hW, hWU, F, hF, hν, hFr⟩ := hν
  obtain ⟨V, hV, hVU, G, hG, hμ, hGr⟩ := hμ
  have hVW : V = W := onSphere_injective (hVU.trans hWU.symm)
  subst V
  apply Subtype.ext
  change (ν : Measure LoopCollection) = (μ : Measure LoopCollection)
  rw [← hν, ← hμ]
  apply Measure.map_congr
  filter_upwards [hFr, hGr] with h hh hk
  exact s43_readout_unique hh.1 hk.1

theorem s43_disk_witness {W : Window} {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsNestedCLE4In (onSphere W) ν) :
    ∃ F : Fld W → LoopCollection,
      AEMeasurable F (gffLaw W (fun _ => 0)) ∧
      (gffLaw W (fun _ => 0)).map F = (ν : Measure LoopCollection) ∧
      ∀ᵐ h ∂gffLaw W (fun _ => 0),
        S43.IsNestedReadout W 0 h (F h) ∧ (F h).IsSimpleDisjoint := by
  obtain ⟨V, hV, he, F, hF⟩ := hν
  have : V = W := onSphere_injective he
  subst V
  exact ⟨F, hF⟩

theorem s43_layer_jordanChildren (h : S43.U6_1a)
    (U : Window) (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), JordanChildren U c k := by
  have hh := h.2.2.1 U (Or.inl hU) hU.2 c
  have hm := (rootLayer_map h.1 hU c).1
  have ht := ae_of_ae_map hm.aemeasurable hh
  filter_upwards [ht] with k hk i hi
  obtain ⟨Γ, _, e, he⟩ := hk
  obtain ⟨η, hη, hinj⟩ := (he ⟨i, hi⟩).1
  refine ⟨η, hinj, ?_⟩
  rw [← trace_loopOf η, hη]
  exact (he ⟨i, hi⟩).2

theorem s43_ae_node_jordanTrace (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ s : ActiveIndex U c k,
      JordanTrace (windowBoundary (nodeState U c k s).1) := by
  filter_upwards [ae_all_node_properties_null h.1 (null_jordanChildren h.1)
    (s43_layer_jordanChildren h) hU c] with k hk s
  obtain ⟨s, hn, hs⟩ := s
  cases s with
  | nil => exact (hn rfl).elim
  | cons i s => exact hk s hs.1 i hs.2

theorem s43_ae_readout_infinite (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ Γ : LoopCollection,
      S43.IsNestedReadout U c k Γ → Infinite (Occurrence Γ) := by
  filter_upwards [ae_nested_readout_infinite h.1 hU c] with k hk Γ hr
  exact hk Γ (s43_readout_iff.1 hr).1

#print axioms s43_readout_unique
#print axioms s43_disk_law_unique
#print axioms s43_ae_node_jordanTrace
#print axioms s43_ae_readout_infinite

end CriticalFK.P38
