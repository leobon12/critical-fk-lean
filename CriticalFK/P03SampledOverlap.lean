import CriticalFK.P03SampledRegular
import CriticalFK.P03MobiusPatches
import CriticalFK.P03PatchAgreement
import CriticalFK.P03OverlapDistances

/-! Distances agree on the common regular part of any two sampled charts. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P03
open ST2 S02

theorem sampled_overlap_distances (ξ : Ioi (0 : ℝ)) (D : DGMetric) {n : ℕ}
    (sp : State × (Fin n → Sphere)) (hp : Function.Injective (trackedPoint sp.2))
    (hm : SampledRegularData ξ D sp) (hc : SampledCovarianceAt ξ D sp)
    (a b : Fin 3 → Fin (3 + n)) (ha : Function.Injective a) (hb : Function.Injective b)
    (x y u v : S01.sampledPlaneWindow)
    (hx : sampledRegularChart sp.2 a x ∉ range (trackedPoint sp.2))
    (hy : sampledRegularChart sp.2 a y ∉ range (trackedPoint sp.2))
    (hxu : sampledRegularChart sp.2 a x = sampledRegularChart sp.2 b u)
    (hyv : sampledRegularChart sp.2 a y = sampledRegularChart sp.2 b v) :
    localMetric ξ D S01.sampledPlaneWindow (P46.sampledField a sp) (x, y) =
      localMetric ξ D S01.sampledPlaneWindow (P46.sampledField b sp) (u, v) := by
  let d := localMetric ξ D S01.sampledPlaneWindow (P46.sampledField a sp)
  let e := localMetric ξ D S01.sampledPlaneWindow (P46.sampledField b sp)
  let j := sampledRegularChart sp.2 a
  let k := sampledRegularChart sp.2 b
  let A := (range (trackedPoint sp.2))ᶜ
  have hd : P02.IsLocalLengthMetric d := hm.metric a ha
  have he : P02.IsLocalLengthMetric e := hm.metric b hb
  have hj := sampledRegularChart_openEmbedding sp.2 a
  have hk := sampledRegularChart_openEmbedding sp.2 b
  have hAj : A ⊆ range j := tracked_complement_subset_chart sp.2 hp a ha
  have hAk : A ⊆ range k := tracked_complement_subset_chart sp.2 hp b hb
  have hFj : (j ⁻¹' A)ᶜ.Finite := by
    simpa only [A, preimage_compl, compl_compl] using
      (finite_range (trackedPoint sp.2)).preimage hj.injective.injOn
  have hFk : (k ⁻¹' A)ᶜ.Finite := by
    simpa only [A, preimage_compl, compl_compl] using
      (finite_range (trackedPoint sp.2)).preimage hk.injective.injOn
  apply @distances_eq_of_common_local_geometry
    S01.sampledPlaneWindow S01.sampledPlaneWindow Sphere
    (regularMetric d hd) (regularMetric e he) _
    (regularMetric_length d hd) (regularMetric_length e he)
    j k hj.isEmbedding hk.isEmbedding A hAj hAk hFj hFk
    (fun p _ => hm.loops a ha hd p) (fun p _ => hm.loops b hb he p)
    _ x y u v hx hy hxu hyv
  intro p hpA
  obtain ⟨p₁, hp₁⟩ := hAj hpA
  obtain ⟨p₂, hp₂⟩ := hAk hpA
  have h₁₂ : sampledChart sp.2 a (pt (p₁ : ℂ)) =
      sampledChart sp.2 b (pt (p₂ : ℂ)) := hp₁.trans hp₂.symm
  obtain ⟨U, V, ψ, hψ, hUc, hVc, hUA, hVA, hpU, hpV, hcomp⟩ :=
    mobius_common_patch (sampledChart sp.2 a) (sampledChart sp.2 b)
      (normalizingMap_spec (hp.comp ha)).1 (normalizingMap_spec (hp.comp hb)).1
      A (finite_range (trackedPoint sp.2)).isClosed.isOpen_compl
      p₁ p₂ h₁₂ (by change j p₁ ∈ A; rwa [hp₁])
  have hUW := P46.sampledChart_window sp.2 hp a ha U hUA
  have hVZ := P46.sampledChart_window sp.2 hp b hb V hVA
  have hcost (r s : V) :
      P02.internalDistance d {z | z.1 ∈ (U : Set ℂ)}
        (includeWindow hUW ⟨ψ r, hψ.2.mapsTo r.2⟩)
        (includeWindow hUW ⟨ψ s, hψ.2.mapsTo s.2⟩) =
      P02.internalDistance e {z | z.1 ∈ (V : Set ℂ)}
        (includeWindow hVZ r) (includeWindow hVZ s) := by
    exact (hm.internal a ha U hUW _ _).symm.trans
      ((hc a b ha hb U V ψ hψ hUc hVc hUA hVA hcomp
        r s (hψ.2.mapsTo r.2) (hψ.2.mapsTo s.2)).symm.trans
        (hm.internal b hb V hVZ r s))
  obtain ⟨N, hN, hdist⟩ := local_agreement_of_internal_patches d e hd he j k hj hk
    hUW hVZ ψ hψ.2.mapsTo (fun z => hcomp z z.2) hcost p₁ p₂ hpU hpV h₁₂
  exact ⟨N, hp₁ ▸ hN, hdist⟩

end CriticalFK.P03
