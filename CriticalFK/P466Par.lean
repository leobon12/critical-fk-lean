import CriticalFK.P466Match
import IGBlueprint.Lib.N43_4FinClk

/-!
# The trunk in its own capacity
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P466
open S44

/-- A generated path does not rest. -/
theorem no_rest {W : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} (hW : Continuous W) (hW0 : W 0 = 0) (hη : Continuous η)
    (hg : InteractingSLE.IsGeneratingTrace W ⊤ η) {a b : ℝ≥0} (hab : a < b) : ∃ r ∈ Icc a b, η r ≠ η a := by
  by_contra hn
  push Not at hn
  let A : Stage := ⟨⟨W, fun _ _ _ => 0, ⊤⟩, η⟩
  have e : η '' Icc 0 a = η '' Icc 0 b := by
    refine (image_mono (Icc_subset_Icc_right hab.le)).antisymm ?_
    rintro _ ⟨r, hr, rfl⟩
    rcases le_total r a with h | h
    · exact ⟨r, ⟨hr.1, h⟩, rfl⟩
    · exact ⟨a, ⟨zero_le, le_rfl⟩, (hn r ⟨h, hr.2⟩).symm⟩
  have h1 := Lib.N37_3Ed.hull_eq_of_image (a := A) (b := A) hη (hg.2.2 a ENNReal.coe_lt_top) (hg.2.2 b ENNReal.coe_lt_top) e
  exact hab.ne (Lib.N37_3Ed.time_eq_of_hull (a := A) (b := A) hW hW hW0 hW0 h1)

/-- **A generated path with the curve of a simple trunk is injective, and is the trunk up to a change of time.** -/
theorem exists_par {W : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} (hW : Continuous W) (hW0 : W 0 = 0) (hη : Continuous η)
    (hg : InteractingSLE.IsGeneratingTrace W ⊤ η) (hf : Tendsto (pt ∘ η) atTop (𝓝 pole)) {k : HField}
    (hs : (line k).Simple) (hh : halfChord (line k)) (kc : Continuous (trunkAt k)) (ki : Function.Injective (trunkAt k)) (k0 : trunkAt k 0 = 0)
    (kf : Tendsto (fun u => pt (trunkAt k u)) atTop (𝓝 pole)) (e : rayC η = line k) : ∃ κ, Par k W η κ := by
  have hf' : Tendsto η atTop (Bornology.cobounded ℂ) := by
    have : Tendsto η atTop (comap pt (𝓝 pole)) := tendsto_comap_iff.2 hf
    rwa [comap_pole] at this
  have hi : Function.Injective η := by
    set F : ℝ → Sph := fun u => if u < 1 then pt (η (u / (1 - u)).toNNReal) else pole with hF
    have he : ∀ u : ℝ, u < 1 → F u = pt (η (u / (1 - u)).toNNReal) := fun u hu => ite_eq_left hu
    have h1 : F 1 = pole := ite_eq_right (lt_irrefl _)
    have hq : ∀ r : ℝ≥0, F (qt r) = pt (η r) := fun r => by
      rw [he _ (qt_mem r).2]; show pt (η (pt' (qt r))) = _; rw [pt'_qt]
    have hqI : ∀ r : ℝ≥0, qt r ∈ unitInterval := fun r => ⟨(qt_mem r).1, (qt_mem r).2.le⟩
    have hF' : ContinuousOn F (Icc 0 1) := ray_cont hη hf'
    obtain ⟨φ, hφ⟩ := Lib.N43_4Fin.exists_clock (γ := F) hF' ⟨qt 0, hqI 0, 1, ⟨zero_le_one, le_rfl⟩, by
      rw [hq, h1]; exact OnePoint.coe_ne_infty _⟩
    have hφ' : ∀ r : ℝ≥0, (line k).run (φ (qt r)) = pt (η r) := fun r => by rw [← e, ← hq]; exact hφ.run _ (hqI r)
    have key : ∀ a b : ℝ≥0, a < b → η a ≠ η b := fun a b hab hab' => by
      have h2 : φ (qt a) = φ (qt b) := hs (hφ.mem (hqI a)) (hφ.mem (hqI b)) (by rw [hφ', hφ', hab'])
      obtain ⟨r, hr, hne⟩ := no_rest hW hW0 hη hg hab
      refine hne (OnePoint.coe_injective (?_ : pt (η r) = pt (η a)))
      rw [← hφ', ← hφ']
      congr 1
      exact le_antisymm (h2 ▸ hφ.mono (qt_le.2 hr.2)) (hφ.mono (qt_le.2 hr.1))
    intro a b hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (key a b h)
    · exact h
    · exact absurd hab.symm (key b a h)
  obtain ⟨κ, q1, q2, q3, q4, q5⟩ := time_of_curve hη hi hg.1 hf' hs hh kc ki k0 kf e
  exact ⟨κ, hW, hW0, hη, InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hg, q1, q2, q3, fun r => (q5 r).symm⟩

end CriticalFK.P466
