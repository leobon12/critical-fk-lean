import CriticalFK.P03CompletionLocalCharts

/-! A compact Möbius chart has a buffered planar transition within the regular
chart. These buffers allow whole-window field-law transfer. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P03
open ST2

theorem punctured_ne_pole {z : Sphere} (hz : z ∈ ST2.punctured) : z ≠ pole := by
  intro he
  exact hz ⟨2, he.symm⟩

theorem mobius_compact_chart_buffer
    (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) (U : Window) (hU : ChartAway f U) :
    ∃ V U' V' : Window,
      MoT.ConfOnto (P46.planeMap f) U V ∧
      ChartAway (Homeomorph.refl Sphere) V ∧
      closure (V : Set ℂ) ⊆ (U' : Set ℂ) ∧
      closure (U : Set ℂ) ⊆ (V' : Set ℂ) ∧
      MoT.Conf (P46.planeMap f) V' U' ∧
      ChartAway (Homeomorph.refl Sphere) U' ∧
      ∀ z ∈ (U : Set ℂ), pt (P46.planeMap f z) = f (pt z) := by
  have hOpen : IsOpen ST2.punctured := (finite_range standardMarks).isClosed.isOpen_compl
  let O : Set ℂ := (f ∘ pt) ⁻¹' ST2.punctured
  have hO : IsOpen O := hOpen.preimage (f.continuous.comp OnePoint.continuous_coe)
  obtain ⟨B, hB, hUB, hBO, hBc⟩ :=
    exists_open_between_and_isCompact_closure hU.1 hO (image_subset_iff.mp hU.2)
  let V' : Window := ⟨B, hB⟩
  have hrel (z : ℂ) (hz : z ∈ closure B) :
      pt (P46.planeMap f z) = f (pt z) :=
    P46.planeMap_pt f (punctured_ne_pole (hBO hz))
  have hpc : ContinuousOn (P46.planeMap f) (closure B) :=
    fun z hz => (P46.planeMap_continuousAt f (punctured_ne_pole (hBO hz))).continuousWithinAt
  have hKc := hBc.image_of_continuousOn hpc
  have hKW : P46.planeMap f '' closure B ⊆ (S01.sampledPlaneWindow : Set ℂ) := by
    rintro _ ⟨z, hz, rfl⟩
    apply (pt_mem_punctured_iff_regular _).mp
    rw [hrel z hz]
    exact hBO hz
  obtain ⟨A, hA, hKA, hAW, hAc⟩ :=
    exists_open_between_and_isCompact_closure hKc S01.sampledPlaneWindow.isOpen hKW
  let U' : Window := ⟨A, hA⟩
  have hψ' : MoT.Conf (P46.planeMap f) V' U' := by
    apply P46.planeMap_conf f hf
    intro z hz
    exact ⟨P46.planeMap f z, hKA ⟨z, subset_closure hz, rfl⟩,
      hrel z (subset_closure hz)⟩
  have hUU' : U ≤ V' := subset_closure.trans hUB
  have hψ := MoT.S03S2.conf_mono hψ' hUU'
  let V := P46.chartImage hψ
  have honto : MoT.ConfOnto (P46.planeMap f) U V := P46.confOnto_chartImage hψ
  have hVcl : closure (V : Set ℂ) ⊆ P46.planeMap f '' closure (U : Set ℂ) :=
    closure_minimal (image_mono subset_closure)
      (hU.1.image_of_continuousOn (hpc.mono (hUB.trans subset_closure))).isClosed
  have hVclA : closure (V : Set ℂ) ⊆ A := hVcl.trans
    ((image_mono (hUB.trans subset_closure)).trans hKA)
  have hVaway : ChartAway (Homeomorph.refl Sphere) V := by
    refine ⟨(hU.1.image_of_continuousOn (hpc.mono (hUB.trans subset_closure))).of_isClosed_subset
      isClosed_closure hVcl, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (pt_mem_punctured_iff_regular z).mpr (hAW (subset_closure (hVclA hz)))
  refine ⟨V, U', V', honto, hVaway, hVclA, hUB, hψ', ⟨hAc, ?_⟩,
    fun z hz => hrel z (subset_closure (hUU' hz))⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (pt_mem_punctured_iff_regular z).mpr (hAW hz)

end CriticalFK.P03
