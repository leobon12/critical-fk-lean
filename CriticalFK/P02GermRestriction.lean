import CriticalFK.P02InternalLocal
import CriticalFK.P46Internal

/-! Local equality of metric germs determines internal distances. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem internalDistance_eq_of_local {V U : Window} (hVU : V ≤ U)
    (d : Distance U) (e : Distance V)
    (hd : IsLocalLengthMetric d) (he : IsLocalLengthMetric e)
    (hloc : ∀ x : V, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      d (⟨y, hVU y.2⟩, ⟨z, hVU z.2⟩) = e (y, z)) (x y : V) :
    internalDistance d {z | z.1 ∈ (V : Set ℂ)}
      ⟨x, hVU x.2⟩ ⟨y, hVU y.2⟩ = e (x, y) := by
  have hlen (p : C(unitInterval, V)) :
      curveLength d ((P46.windowInclusion hVU).comp p) = curveLength e p :=
    curveLength_comp_eq_of_local e d he hd (P46.windowInclusion hVU) hloc p
  apply le_antisymm
  · rw [← he.length]
    refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
    exact iInf_le_of_le ((P46.windowInclusion hVU).comp p) <|
      iInf_le_of_le (congrArg (P46.windowInclusion hVU) h0) <|
      iInf_le_of_le (congrArg (P46.windowInclusion hVU) h1) <|
      iInf_le_of_le (fun t => (p t).2) (hlen p).le
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hp => ?_
    let q : C(unitInterval, V) :=
      ⟨fun t => ⟨p t, hp t⟩, (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
    have hq0 : q 0 = x := Subtype.ext (congrArg (fun z : U => z.1) h0)
    have hq1 : q 1 = y := Subtype.ext (congrArg (fun z : U => z.1) h1)
    have heq : (P46.windowInclusion hVU).comp q = p := by ext t; rfl
    have hl := hlen q
    rw [heq] at hl
    rw [hl, ← he.length]
    exact iInf_le_of_le q <| iInf_le_of_le hq0 <| iInf_le_of_le hq1 <|
      iInf_le_of_le (fun _ => mem_univ _) le_rfl

end CriticalFK.P02
