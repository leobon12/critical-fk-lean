import CriticalFK.P1064Defs
import CriticalFK.P1013Defs
import IGBlueprint.Lib.N22_1CutoffPatch

/-! P1196: a field of a ball becomes a field of the plane without change on a
smaller ball, and traces along a wall in the smaller ball are the same for
both. The subtree of a Jordan hierarchy at an active address. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1196
open S10 P801 P203 P205 P1064

/-- Cutoff: the plane field has the prescribed restriction to the smaller window. -/
theorem exists_plane_extension {U V : Window} {K : Set ℂ} (hK : IsCompact K)
    (hVK : points V ⊆ K) (hKU : K ⊆ points U) (h : Fld U) :
    ∃ M : PlaneField, restrictField V M = restrictField V h := by
  have hVU : V ≤ U := hVK.trans hKU
  obtain ⟨χ, -, h1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := U) hK hKU
  let M : PlaneField := h.comp (Lib.N22_1.cutoff_plane_to_window χ)
  refine ⟨M, Lib.N25_2Pin.fld_ext fun φ => ?_⟩
  rw [Lib.N2_3R.restrictField_apply le_top, Lib.N2_3R.restrictField_apply hVU]
  change h (Lib.N22_1.cutoff_plane_to_window χ (asTest ⊤ φ)) = _
  congr 1
  ext z
  change asTest ⊤ φ z * χ z = asTest U φ z
  rw [Lib.N4_7.asTest_apply le_top, Lib.N4_7.asTest_apply hVU]
  by_cases hz : z ∈ tsupport φ
  · rw [h1 (hVK (φ.tsupport_subset hz)), Pi.one_apply, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- Late sleeves are the same functions in every window around the boundary. -/
theorem sleeve_coe {f : SphereMap} {V : Region} (hf : Extended f disc V) (U : Window)
    (hVU : frontier V ⊆ onSphere U) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, ⇑(transportedSleeve U f θ n ψ) = ⇑(transportedSleeve ⊤ f θ n ψ) := by
  filter_upwards [P1085.transportedSleeve_restrict hf U hVU θ hψ] with n hn
  funext z
  rw [← hn, Lib.N4_7.asTest_apply le_top]

theorem angularTrace_restrict_iff {f : SphereMap} {V : Region} (hf : Extended f disc V)
    {N U : Window} (hNU : N ≤ U) (hV : frontier V ⊆ onSphere N) (h : Fld U) (c : ℝ) :
    AngularTrace (restrictField N h) f c ↔ AngularTrace h f c := by
  have he (θ : ℝ) (ψ : ℝ → ℝ) (hψ : AngularTest ψ) :
      (fun n => restrictField N h (transportedSleeve N f θ n ψ)) =ᶠ[atTop]
        fun n => h (transportedSleeve U f θ n ψ) := by
    filter_upwards [sleeve_coe hf N hV θ hψ,
      sleeve_coe hf U (hV.trans (image_mono hNU)) θ hψ] with n h1 h2
    rw [Lib.N2_3R.restrictField_apply hNU]
    congr 1
    ext z
    rw [Lib.N4_7.asTest_apply hNU, h1, h2]
  exact ⟨fun hh θ ψ hψ => (hh θ ψ hψ).congr' (he θ ψ hψ),
    fun hh θ ψ hψ => (hh θ ψ hψ).congr' (he θ ψ hψ).symm⟩

/-- A full trace passes to every plane field with the same restriction. -/
theorem fullTrace_plane {N U : Window} (hNU : N ≤ U) {V : Region}
    (hV : frontier V ⊆ onSphere N) {h : Fld U} {M : PlaneField}
    (hM : restrictField N M = restrictField N h) {c : ℝ} (hc : FullTrace h V c) :
    FullTrace M V c := by
  intro f hf hi
  apply (P1085.angularTrace_restrict_iff hf N hV M c).mp
  rw [hM]
  exact (angularTrace_restrict_iff hf hNU hV h c).mpr (hc f hf hi)

/-- All descendants of an active vertex, with addresses read from it. -/
def subtree (D : JordanHierarchy) (a : Address) (ha : D.tree.active a) : JordanHierarchy where
  tree :=
    { domain := fun b => D.tree.domain (b ++ a)
      active := fun b => D.tree.active (b ++ a)
      isOpen := fun b => D.tree.isOpen _
      parent_active := fun i b h => D.tree.parent_active i (b ++ a) h
      child_closure := fun i b h => D.tree.child_closure i (b ++ a) h
      siblings := fun b i j hi hj hij => D.tree.siblings (b ++ a) i j hi hj hij }
  height b := D.height (b ++ a)
  root_active := ha
  jordan b hb h := D.jordan (b ++ a) (List.append_ne_nil_of_left_ne_nil hb a) h
  steps i b h := D.steps i (b ++ a) h
  finite_large ε hε := by
    refine ((D.finite_large ε hε).preimage (f := fun b => b ++ a)
      (List.append_left_injective a).injOn).subset ?_
    rintro b ⟨h1, h2, h3⟩
    exact ⟨List.append_ne_nil_of_left_ne_nil h1 a, h2, h3⟩
  dense_children b h := D.dense_children (b ++ a) h
  shrink u hu hs := D.shrink (fun n => u n ++ a) hu fun n => by
    obtain ⟨i, hi⟩ := hs n
    exact ⟨i, by rw [hi]; rfl⟩

theorem subtree_regular {D : JordanHierarchy} (hD : P1013.TreeRegular D) (a : Address)
    (ha : D.tree.active a) : P1013.TreeRegular (subtree D a ha) :=
  ⟨fun b h => hD.1 (b ++ a) h, fun b h => hD.2 (b ++ a) h⟩

end CriticalFK.P1196
