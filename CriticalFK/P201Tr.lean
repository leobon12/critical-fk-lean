import CriticalFK.P201Code
import CriticalFK.P201FillTopo
import SupercriticalConformalCovariance.ZBConformal.Setup

/-! P201: transfer of layers through a conformal map between open dense parts of two windows.
The deterministic part: traces, null sets, means, measurability, round trip. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical

namespace CriticalFK.P201

/-- A conformal map `f` from the part `V0` of `V` onto the part `W0` of `W`, with inverse `g`; the
part `W0` has full measure, contains the rational points of `W` and cuts no connected open set. -/
structure Ch (V W V0 W0 : Window) (f g : ℂ → ℂ) : Prop where
  hV : V0 ≤ V
  hW : W0 ≤ W
  hf : IsConformalBijection f (V0 : Set ℂ) (W0 : Set ℂ)
  hg : IsConformalBijection g (W0 : Set ℂ) (V0 : Set ℂ)
  gf : ∀ z ∈ V0, g (f z) = z
  fg : ∀ z ∈ W0, f (g z) = z
  rat : ∀ n, rationalPoint n ∈ W → rationalPoint n ∈ W0
  cc : ∀ C : Set ℂ, IsOpen C → IsPreconnected C → C ⊆ W → IsPreconnected (C ∩ W0)
  nul : volume ((W : Set ℂ) \ W0) = 0

/-- The transferred layer. -/
def tr (V W V0 W0 : Window) (f g : ℂ → ℂ) (A : Layer) : Layer where
  closed := ⟨closure (f '' (A.trace ∩ V0)) ∪ frontier (points W), isClosed_closure.union isClosed_frontier⟩
  label n := if rationalPoint n ∈ W0 then layerMean V A (g (rationalPoint n)) else 0

theorem tr_trace (V W V0 W0 : Window) (f g : ℂ → ℂ) (A : Layer) :
    (tr V W V0 W0 f g A).trace = closure (f '' (A.trace ∩ V0)) ∪ frontier (points W) := rfl

theorem not_front {W : Window} {w : ℂ} (h : w ∈ W) : w ∉ frontier (points W) := by
  rw [show frontier (points W) = closure (points W) \ points W from W.isOpen.frontier_eq]
  exact fun h' => h'.2 h

section
variable {V W V0 W0 : Window} {f g : ℂ → ℂ} (H : Ch V W V0 W0 f g) {A : Layer}
include H

theorem tr_mem {w : ℂ} (hw : w ∈ W0) : w ∈ (tr V W V0 W0 f g A).trace ↔ g w ∈ A.trace := by
  rw [tr_trace]
  constructor
  · rintro (h | h)
    · by_contra hA
      have ho : IsOpen ((W0 : Set ℂ) ∩ g ⁻¹' A.traceᶜ) :=
        H.hg.1.continuousOn.isOpen_inter_preimage W0.isOpen A.closed.isClosed.isOpen_compl
      obtain ⟨_, ⟨h1, h2⟩, z, ⟨h3, h4⟩, rfl⟩ := mem_closure_iff.1 h _ ho ⟨hw, hA⟩
      rw [mem_preimage, H.gf z h4] at h2
      exact h2 h3
    · exact absurd h (not_front (H.hW hw))
  · intro h
    exact Or.inl (subset_closure ⟨g w, ⟨h, H.hg.2.mapsTo hw⟩, H.fg w hw⟩)

theorem tr_off {w : ℂ} (hw : w ∈ W0) : w ∈ off W (tr V W V0 W0 f g A) ↔ g w ∈ off V A := by
  rw [mem_off, mem_off, tr_mem H hw]
  exact ⟨fun h => ⟨H.hV (H.hg.2.mapsTo hw), h.2⟩, fun h => ⟨H.hW hw, h.2⟩⟩

theorem tr_valid : frontier (points W) ⊆ (tr V W V0 W0 f g A).trace ∧
    (tr V W V0 W0 f g A).trace ⊆ closure (points W) := by
  refine ⟨subset_union_right, union_subset (closure_mono ?_) frontier_subset_closure⟩
  rintro _ ⟨z, hz, rfl⟩
  exact H.hW (H.hf.2.mapsTo hz.2)

theorem tr_null (h : volume (A.trace ∩ points V) = 0) :
    volume ((tr V W V0 W0 f g A).trace ∩ points W) = 0 := by
  have h1 : volume (f '' (A.trace ∩ V0)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((H.hf.1.mono inter_subset_right).restrictScalars ℝ)
      (measure_mono_null (inter_subset_inter_right _ H.hV) h)
  refine measure_mono_null (fun w hw => ?_) (measure_union_null h1 H.nul)
  by_cases h0 : w ∈ W0
  · exact Or.inl ⟨g w, ⟨(tr_mem H h0).1 hw.1, H.hg.2.mapsTo h0⟩, H.fg w h0⟩
  · exact Or.inr ⟨hw.2, h0⟩

/-- **The means correspond.** -/
theorem tr_mean {w : ℂ} (hw : w ∈ W0) :
    layerMean W (tr V W V0 W0 f g A) w = layerMean V A (g w) := by
  rw [layerMean_eq]
  by_cases h : w ∈ off W (tr V W V0 W0 f g A)
  · rw [ite_eq_left h]
    set O := off W (tr V W V0 W0 f g A) with hO
    obtain ⟨h1, h2⟩ := ix_spec h
    set n := ix O w
    have hn : rationalPoint n ∈ W0 := H.rat n (off_le _ _ h1.1)
    show (if rationalPoint n ∈ W0 then layerMean V A (g (rationalPoint n)) else 0) = _
    rw [ite_eq_left hn, layerMean_eq, layerMean_eq, ite_eq_left ((tr_off H hn).1 h1.1),
      ite_eq_left ((tr_off H hw).1 h)]
    congr 1
    have hC : IsPreconnected ((cmp O n : Set ℂ) ∩ W0) :=
      H.cc _ (cmp O n).isOpen isPreconnected_connectedComponentIn ((cmp_le O n).trans (off_le _ _))
    refine ix_conn (hC.image g (H.hg.1.continuousOn.mono inter_subset_right)) ?_
      ⟨w, ⟨h2, hw⟩, rfl⟩ ⟨_, ⟨self_cmp h1.1, hn⟩, rfl⟩
    rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
    exact (tr_off H hu0).1 (cmp_le _ _ hu)
  · rw [ite_eq_right h, layerMean_eq, ite_eq_right fun h' => h ((tr_off H hw).2 h')]

/-- The labels. -/
theorem tr_label {P : ℝ → Prop} (hA : ∀ n, CellIndex V A n → P (A.label n)) {n : ℕ}
    (hn : CellIndex W (tr V W V0 W0 f g A) n) : P ((tr V W V0 W0 f g A).label n) := by
  have hn0 : rationalPoint n ∈ W0 := H.rat n (off_le _ _ ((cellIndex_iff _ _ _).1 hn).1)
  show P (if rationalPoint n ∈ W0 then layerMean V A (g (rationalPoint n)) else 0)
  have h1 := (tr_off H hn0).1 ((cellIndex_iff _ _ _).1 hn).1
  rw [ite_eq_left hn0, layerMean_eq, ite_eq_left h1]
  exact hA _ ((cellIndex_iff _ _ _).2 (ix_spec h1).1)

theorem meas_tr : Measurable (tr V W V0 W0 f g) := by
  refine meas_layer (fun n => ?_) fun n => ?_
  · have e : {A : Layer | ((tr V W V0 W0 f g A).trace ∩ bl n).Nonempty} =
        {A : Layer | (A.trace ∩ ((V0 : Set ℂ) ∩ f ⁻¹' (bl n : Set ℂ))).Nonempty} ∪
          {_A : Layer | (frontier (points W) ∩ bl n).Nonempty} := by
      ext A
      simp only [mem_ofPred_eq, mem_union, tr_trace, union_inter_distrib_right, union_nonempty]
      refine or_congr ⟨?_, ?_⟩ Iff.rfl
      · rintro ⟨w, h1, h2⟩
        obtain ⟨_, h3, z, ⟨h4, h5⟩, rfl⟩ := mem_closure_iff.1 h1 _ (bl n).isOpen h2
        exact ⟨z, h4, h5, h3⟩
      · rintro ⟨z, h1, h2, h3⟩
        exact ⟨f z, subset_closure ⟨z, ⟨h1, h2⟩, rfl⟩, h3⟩
    rw [e]
    exact (meas_hit (H.hf.1.continuousOn.isOpen_inter_preimage V0.isOpen (bl n).isOpen)).union
      (MeasurableSet.const _)
  · by_cases h : rationalPoint n ∈ W0
    · have e : (fun A => (tr V W V0 W0 f g A).label n) = fun A => layerMean V A (g (rationalPoint n)) :=
        funext fun A => ite_eq_left h
      rw [e]
      exact meas_lm measurable_const measurable_id measurable_const
    · have e : (fun A => (tr V W V0 W0 f g A).label n) = fun _ => (0 : ℝ) := funext fun A => ite_eq_right h
      rw [e]; exact measurable_const

end

/-- **Round trip** from a window to a part of another one and back. -/
theorem tr_round {U D D0 : Window} {f g : ℂ → ℂ} (H : Ch U D U D0 f g) (H' : Ch D U D0 U g f) {A B : Layer}
    (h1 : frontier (points U) ⊆ A.trace) (h2 : A.trace ⊆ closure (points U))
    (hB : B.trace = (tr U D U D0 f g A).trace)
    (hl : ∀ n, CellIndex D (tr U D U D0 f g A) n → (tr U D U D0 f g A).label n = B.label n) :
    A.trace = (tr D U D0 U g f B).trace ∧ ∀ n, CellIndex U A n → A.label n = (tr D U D0 U g f B).label n := by
  have ht : A.trace = (tr D U D0 U g f B).trace := by
    ext w
    by_cases hw : w ∈ U
    · rw [tr_mem H' hw, hB, tr_mem H (H.hf.2.mapsTo hw), H.gf w hw]
    · constructor
      · intro h
        refine Or.inr ?_
        rw [show frontier (points U) = closure (points U) \ points U from U.isOpen.frontier_eq]
        exact ⟨h2 h, hw⟩
      · intro h
        have h3 := (tr_valid H' (A := B)).2 h
        refine h1 ?_
        rw [show frontier (points U) = closure (points U) \ points U from U.isOpen.frontier_eq]
        exact ⟨h3, hw⟩
  refine ⟨ht, fun n hn => ?_⟩
  have hnU : rationalPoint n ∈ U := off_le _ _ ((cellIndex_iff _ _ _).1 hn).1
  have hm : ∀ z, layerMean D B z = layerMean D (tr U D U D0 f g A) z := fun z => by
    rw [← nrm_mean z (A := B), ← nrm_mean z (A := tr U D U D0 f g A), nrm_eq hB.symm hl]
  show A.label n = if rationalPoint n ∈ U then layerMean D B (f (rationalPoint n)) else 0
  rw [ite_eq_left hnU, hm, tr_mean H (H.hf.2.mapsTo hnU), H.gf _ hnU, layerMean_eq,
    ite_eq_left ((cellIndex_iff _ _ _).1 hn).1, ix_rat ((cellIndex_iff _ _ _).1 hn)]

end CriticalFK.P201
