import CriticalFK.P1895Local
import CriticalFK.P1895Sphere
import CriticalFK.P231CallersOf

/-! P1895: two fields whose loops in a window agree: the characters of the difference of the fields are those of the jumps along the loops which leave the window.
If the fields agree in the window, then the jumps agree, so the crossing loops have the same traces in the window. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P1166
open IGBlueprint.Lib.N2_3 (oSet kSet oWin isOpen_oSet oSet_subset_kSet isCompact_kSet)
open IGBlueprint.Lib.N21_2Fin (CodeIx)

/-- The tests of the family as tests of the plane. -/
def up (s : Finset ℕ) (i : Option CodeIx) : PlaneTest := asTest ⊤ (fam (oWin s) i)

theorem up_coe (s : Finset ℕ) (i : Option CodeIx) : (up s i : ℂ → ℝ) = fam (oWin s) i :=
  Lib.N2_3.coe_asTest _ (subset_univ _)

theorem up_supp (s : Finset ℕ) (i : Option CodeIx) : tsupport (up s i) ⊆ oSet s := by
  rw [up_coe]; exact (fam (oWin s) i).tsupport_subset

theorem up_mass {s : Finset ℕ} (hs : (oSet s).Nonempty) (i : Option CodeIx) : ∃ k : ℤ, mass (up s i) = 4 * k := by
  obtain ⟨k, hk⟩ := fam_mass (E := oWin s) hs i
  exact ⟨k, by rw [← hk, mass, mass, up_coe]⟩

/-- What is used of a sample: validity, and the limit of the counts along fixed scales. -/
structure Fine (ε : Finset ℕ → Option CodeIx → ℕ → ℝ) (J : AuxiliaryField) : Prop where
  valid : ValidSystem false (walls false J)
  pole : ∀ W, Occurs (walls false J) W → pole ∉ W.loop.trace
  conv : ∀ s i, (oSet s).Nonempty → Tendsto (fun j => cis (J.rep (up s i) - cut (up s i) (ε s i j) (walls false J))) atTop (𝓝 1)

/-- Scales. -/
def Scales (ε : Finset ℕ → Option CodeIx → ℕ → ℝ) : Prop := ∀ s i, (oSet s).Nonempty → (∀ j, 0 < ε s i j) ∧ Tendsto (ε s i) atTop (𝓝 0)

variable {ε : Finset ℕ → Option CodeIx → ℕ → ℝ} {J K : AuxiliaryField} {U : Window} {s : Finset ℕ}

/-- **The characters of the difference are those of the jumps.** -/
theorem star (hε : Scales ε) (hJ : Fine ε J) (hK : Fine ε K) (hin : InsideSame U (walls false J) (walls false K))
    (hs : IsPreconnected (oSet s)) (hne : (oSet s).Nonempty) (hsU : kSet s ⊆ points U) (F G : Finset ST3.Loop)
    (hF : (F : Set ST3.Loop) = crossing (walls false J) U (oSet s)) (hG : (G : Set ST3.Loop) = crossing (walls false K) U (oSet s)) (i : Option CodeIx) :
    cis (∫ z, (step F (walls false J) z - step G (walls false K) z) * fam (oWin s) i z) = cis (J.rep (up s i) - K.rep (up s i)) := by
  obtain ⟨δ, hδ, h⟩ := cut_diff hJ.valid hK.valid hJ.pole hK.pole hin hs (oSet_subset_kSet s) (isCompact_kSet s) hsU F G hF hG
  obtain ⟨h0, h1⟩ := hε s i hne
  obtain ⟨k, hk⟩ := up_mass hne i
  set I := ∫ z, (step F (walls false J) z - step G (walls false K) z) * fam (oWin s) i z with hI
  have h2 : Tendsto (fun j => cis (J.rep (up s i) - cut (up s i) (ε s i j) (walls false J)) * (cis (K.rep (up s i) - cut (up s i) (ε s i j) (walls false K)))⁻¹) atTop (𝓝 (1 * 1⁻¹)) :=
    (hJ.conv s i hne).mul ((hK.conv s i hne).inv₀ one_ne_zero)
  have h3 : ∀ᶠ j in atTop, cis (J.rep (up s i) - cut (up s i) (ε s i j) (walls false J)) * (cis (K.rep (up s i) - cut (up s i) (ε s i j) (walls false K)))⁻¹ =
      cis (J.rep (up s i) - K.rep (up s i) - I) := by
    filter_upwards [h1.eventually_le_const hδ] with j hj
    obtain ⟨m, hm⟩ := h _ (h0 j) hj (up s i) (up_supp s i)
    simp only [up_coe] at hm
    rw [← hI] at hm
    have e : ∀ x y : ℝ, cis x * (cis y)⁻¹ = cis (x - y) := fun x y => by
      simp only [cis]; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    have hm' : cut (up s i) (ε s i j) (walls false J) - cut (up s i) (ε s i j) (walls false K) = I + Real.pi * m * mass (up s i) := by
      rw [up_coe]
      exact hm
    rw [e]
    refine cis_shift (AddSubgroup.mem_zmultiples_iff.2 ⟨-(2 * m * k), ?_⟩)
    rw [zsmul_eq_mul]; push_cast
    rw [hk] at hm'
    linarith
  have h4 : cis (J.rep (up s i) - K.rep (up s i) - I) = 1 := by
    have h5 := tendsto_nhds_unique (tendsto_const_nhds.congr' (h3.mono fun _ h => h.symm)) h2
    simpa using h5
  have h6 : J.rep (up s i) - K.rep (up s i) = (J.rep (up s i) - K.rep (up s i) - I) + I := by ring
  rw [h6, P201.cis_add, h4, one_mul]

/-- Fields which agree in U have the same characters there. -/
theorem same_char (he : localField U J = localField U K) (hs : (oSet s).Nonempty) (hsU : kSet s ⊆ points U) (i : Option CodeIx) :
    cis (J.rep (up s i) - K.rep (up s i)) = 1 := by
  have hle : oWin s ≤ U := (oSet_subset_kSet s).trans hsU
  obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff_window.1 (he : reduceField commonPeriod (restrictField U J.rep) = reduceField commonPeriod (restrictField U K.rep))
  obtain ⟨k, hk⟩ := up_mass hs i
  let ψ : Test U := asTest U (fam (oWin s) i)
  have e : (asTest ⊤ ψ : PlaneTest) = up s i := DFunLike.coe_injective (by
    rw [up_coe, Lib.N2_3.coe_asTest _ (subset_univ _), Lib.N2_3.coe_asTest _ ((fam (oWin s) i).tsupport_subset.trans hle)])
  have h1 := DFunLike.congr_fun hj ψ
  rw [Lib.N21_2.shift_apply_window, Lib.N4_7.restrictField_apply le_top, Lib.N4_7.restrictField_apply le_top, e] at h1
  have h2 : mass ψ = 4 * k := by
    rw [← hk, mass, mass, up_coe, Lib.N2_3.coe_asTest _ ((fam (oWin s) i).tsupport_subset.trans hle)]
  refine cis_turns (AddSubgroup.mem_zmultiples_iff.2 ⟨-(j * (4 * k)), ?_⟩)
  rw [h1, h2, zsmul_eq_mul]; simp only [commonPeriod, heightGap]; push_cast; ring

theorem crossing_fin (hJ : Fine ε J) (hsU : kSet s ⊆ points U) : (crossing (walls false J) U (oSet s)).Finite :=
  (crossing_finite hJ.valid (isCompact_kSet s) hsU).subset (crossing_mono (oSet_subset_kSet s))

/-- **If the fields agree in U, the sums of jumps differ by a constant.** -/
theorem flat (hε : Scales ε) (hJ : Fine ε J) (hK : Fine ε K) (hin : InsideSame U (walls false J) (walls false K)) (he : localField U J = localField U K)
    (hs : IsPreconnected (oSet s)) (hne : (oSet s).Nonempty) (hsU : kSet s ⊆ points U) (F G : Finset ST3.Loop)
    (hF : (F : Set ST3.Loop) = crossing (walls false J) U (oSet s)) (hG : (G : Set ST3.Loop) = crossing (walls false K) U (oSet s)) :
    ∃ c : ℝ, ∀ᵐ z, z ∈ oSet s → step F (walls false J) z - step G (walls false K) z = c := by
  obtain ⟨j, hj⟩ := fam_function (E := oWin s) (g := fun z => step F (walls false J) z - step G (walls false K) z)
    (((step_integrable F _).sub (step_integrable G _)).locallyIntegrableOn _) fun i => by
      rw [star hε hJ hK hin hs hne hsU F G hF hG i, same_char he hne hsU i]
  exact ⟨_, hj⟩

end CriticalFK.P1895
