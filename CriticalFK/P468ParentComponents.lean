import CriticalFK.P468ComponentBirth
import InteractingSLE.Spec.Supplement.SB2LnPull

/-! Full-trace components in the parent's disk coordinates. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding H
open scoped Classical NNReal ENNReal
namespace CriticalFK.P468
open S05 hiding D
open P114 (Ma)
open QuantumZipper (H)

theorem ma_ne_target {d : MarkedD} (hd : P112.Marks d) {z : ℂ} (hz : 0 ≤ z.im) :
    Ma d z ≠ d.2 := by
  have h := P110.mo_ne hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2) hz
  rwa [P101.mid_sq hd.1 hd.2.1] at h

theorem ma_bounded_away {d : MarkedD} (hd : P112.Marks d) {A : Set ℂ}
    (hA : A ⊆ H) (hb : Bornology.IsBounded A) : d.2 ∉ closure (Ma d '' A) := by
  have hs : closure A ⊆ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal (fun z hz => (show 0 < z.im from hA hz).le)
      (isClosed_le continuous_const Complex.continuous_im)
  have hc : ContinuousOn (Ma d) (closure A) :=
    fun z hz => (P114.ma_diff hd (hs hz)).continuousAt.continuousWithinAt
  have hi : closure (Ma d '' A) ⊆ Ma d '' closure A :=
    closure_minimal (image_mono subset_closure) (hb.isCompact_closure.image_of_continuousOn hc).isClosed
  rintro hz
  obtain ⟨z, hz, he⟩ := hi hz
  exact ma_ne_target hd (hs hz) he

theorem ma_full_complement {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) :
    D \ insert d.2 (range (parentTrace d g)) = Ma d '' (H \ range g.full) := by
  have htrace : ∀ t, parentTrace d g t = Ma d (g.full t) := P114.ma_trace hd hg
  ext w
  constructor
  · rintro ⟨hw, hn⟩
    obtain ⟨z, hz, rfl⟩ := (P114.ma_bij hd).surjOn hw
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rintro ⟨t, rfl⟩
    exact hn (mem_insert_of_mem _ ⟨t, htrace t⟩)
  · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
    refine ⟨(P114.ma_bij hd).mapsTo hz, ?_⟩
    rintro (he | ⟨t, ht⟩)
    · exact ma_ne_target hd hz.le he
    · rw [htrace] at ht
      exact hn ⟨t, P114.ma_inj hd (hg.2 t) (show 0 ≤ z.im from hz.le) ht⟩

theorem ma_full_component {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) {z : ℂ} (hz : z ∈ H \ range g.full) :
    Ma d '' connectedComponentIn (H \ range g.full) z =
      P212.piece (insert d.2 (range (parentTrace d g))) (Ma d z) := by
  have hd' : DifferentiableOn ℂ (Ma d) H :=
    fun w hw => (P114.ma_diff hd hw.le).differentiableWithinAt
  obtain ⟨i1, i2, i3, i4⟩ := P110.inv_facts QuantumZipper.isOpen_H hd' (P114.ma_bij hd)
  have hf : MapsTo (Ma d) (H \ range g.full) (D \ insert d.2 (range (parentTrace d g))) := by
    intro w hw
    rw [ma_full_complement hd hg]
    exact mem_image_of_mem _ hw
  have hi : MapsTo (Function.invFunOn (Ma d) H)
      (D \ insert d.2 (range (parentTrace d g))) (H \ range g.full) := by
    intro w hw
    rw [ma_full_complement hd hg] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rwa [i3 v hv.1]
  exact InteractingSLE.Theorem14.SB.Ln.image_connectedComponentIn_of_invOn
    (hd'.continuousOn.mono sdiff_subset) (i1.continuousOn.mono sdiff_subset)
    hf hi (fun w hw => i3 w hw.1) (fun w hw => i4 w hw.1) hz

end CriticalFK.P468

#print axioms CriticalFK.P468.ma_bounded_away
#print axioms CriticalFK.P468.ma_full_component
