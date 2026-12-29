import CriticalFK.P38ConformalDomains

/-! Joint measurability for the pullback of a layer whose caller is a
random subdomain. This is the event needed before conditional transfer. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance
open scoped Classical

namespace CriticalFK.P38
open S10

theorem measurableSet_layer_window_hit {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {p : Window × Layer | (p.2.trace ∩ (points p.1 ∩ O)).Nonempty} := by
  have he : {p : Window × Layer | (p.2.trace ∩ (points p.1 ∩ O)).Nonempty} =
      ⋃ n : ℕ, {p : Window × Layer | (P201.bl n : Set ℂ) ⊆ points p.1 ∩ O} ∩
        {p : Window × Layer | (p.2.trace ∩ P201.bl n).Nonempty} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨z, hzA, hzW⟩
      obtain ⟨n, hzn, hn⟩ := P201.exists_bl (p.1.isOpen.inter hO) hzW
      exact ⟨n, hn, z, hzA, hzn⟩
    · rintro ⟨n, hn, z, hzA, hzn⟩
      exact ⟨z, hzA, hn hzn⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  have hm : MeasurableSet {p : Window × Layer | (P201.bl n : Set ℂ) ⊆ points p.1 ∩ O} := by
    simp only [subset_inter_iff]
    exact (measurable_fst (P201.meas_sub (P201.bl n).isOpen)).inter (MeasurableSet.const _)
  exact hm.inter (measurable_snd (P201.meas_hit (P201.bl n).isOpen))

theorem conformalPullWindow_image_inter {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (W : Window) (O : Set ℂ) :
    f '' (points (conformalPullWindow hf W) ∩ O) =
      points W ∩ f '' (points U ∩ O) := by
  ext w
  constructor
  · rintro ⟨z, ⟨⟨hz, hzw⟩, hzo⟩, rfl⟩
    exact ⟨hzw, z, ⟨hz, hzo⟩, rfl⟩
  · rintro ⟨hw, z, ⟨hz, hzo⟩, rfl⟩
    exact ⟨z, ⟨⟨hz, hw⟩, hzo⟩, rfl⟩

theorem measurable_conformalPullLayer_varying {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) :
    Measurable (fun p : Window × Layer =>
      conformalPullLayer (conformalPullWindow hf p.1) p.1 f p.2) := by
  apply P201.meas_layer
  · intro n
    simp only [conformalPullLayer_hit (hO := (P201.bl n).isOpen),
      conformalPullWindow_image_inter]
    have hfr : MeasurableSet {p : Window × Layer |
        (frontier (points (conformalPullWindow hf p.1)) ∩ P201.bl n).Nonempty} :=
      ((measurable_conformalPullWindow hf).comp measurable_fst)
        (measurableSet_window_frontier_meets (P201.bl n).isOpen)
    have him : IsOpen (f '' (points U ∩ P201.bl n)) :=
      P25.Disc.isOpen_image (U.isOpen.inter (P201.bl n).isOpen)
        (hf.1.mono inter_subset_left) (hf.2.injOn.mono inter_subset_left)
    exact hfr.union (measurableSet_layer_window_hit him)
  · intro n
    exact P201.meas_diag
      (P201.meas_ix.comp (P201.meas_off.prodMk measurable_const))
        (fun j => (P201.meas_lab j).comp measurable_snd)

#print axioms measurableSet_layer_window_hit
#print axioms measurable_conformalPullLayer_varying

end CriticalFK.P38
