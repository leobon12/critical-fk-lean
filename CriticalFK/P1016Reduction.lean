import CriticalFK.P801Plan

/-! Reduction to two deterministic geometric facts. The comparison is used
only through its crosscut clause, for both side charts of the same loop. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
namespace CriticalFK.P1016
open S10 P801

def CrosscutPair (W V : S10.Wall) (a b : ℝ) : Prop :=
  ∀ s t, 2 * heightGap ≤ |sideHeight a s - sideHeight b t| →
    ¬ ProperBoundaryComponent (W.side s) (V.side t)

def CrossingBound : Prop :=
  ∀ (W V : S10.Wall) (a b : ℝ), W.Valid → V.Valid →
    CrosscutPair V W b a → NoCrossing W V

def ContactBound : Prop :=
  ∀ (W V : S10.Wall) (a b : ℝ), W.Valid → V.Valid →
    CrosscutPair V W b a → ∀ s, TouchesFrom W V s →
      |a - sideHeight b s| < heightGap

theorem actualLevel_integer {h : PlaneField} {W : S10.Wall}
    (hh : IsActualLevel h W (actualLevel h W)) :
    ∃ n : ℤ, actualLevel h W = (n : ℝ) * heightGap := by
  obtain ⟨k, hk⟩ := hh.1
  refine ⟨W.level + 4 * k, ?_⟩
  rw [hk]
  simp only [integerHeight, commonPeriod]
  push_cast
  ring

theorem integer_height_eq {a b : ℝ}
    (ha : ∃ m : ℤ, a = (m : ℝ) * heightGap)
    (hb : ∃ n : ℤ, b = (n : ℝ) * heightGap)
    (s : Side) (hclose : |a - sideHeight b s| < heightGap) :
    a = sideHeight b s := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  have hg := heightGap_pos
  have hlt := abs_lt.1 hclose
  cases s <;> simp only [sideHeight, Side.sign, neg_one_mul, one_mul] at *
  · have hmn : (-1 : ℝ) < ((m - n + 1 : ℤ) : ℝ) ∧
        ((m - n + 1 : ℤ) : ℝ) < 1 := by
      push_cast
      constructor <;> nlinarith [hlt.1, hlt.2]
    have hz : m - n + 1 = 0 := by
      have h1 : (-1 : ℤ) < m - n + 1 := by exact_mod_cast hmn.1
      have h2 : m - n + 1 < (1 : ℤ) := by exact_mod_cast hmn.2
      omega
    have hr : (m : ℝ) - n + 1 = 0 := by exact_mod_cast hz
    nlinarith
  · have hmn : (-1 : ℝ) < ((m - n - 1 : ℤ) : ℝ) ∧
        ((m - n - 1 : ℤ) : ℝ) < 1 := by
      push_cast
      constructor <;> nlinarith [hlt.1, hlt.2]
    have hz : m - n - 1 = 0 := by
      have h1 : (-1 : ℤ) < m - n - 1 := by exact_mod_cast hmn.1
      have h2 : m - n - 1 < (1 : ℤ) := by exact_mod_cast hmn.2
      omega
    have hr : (m : ℝ) - n - 1 = 0 := by exact_mod_cast hz
    nlinarith

theorem crosscutPair_of_comparison {h : PlaneField} {S T : WallSystem}
    (hc : CellComparison univ h h S T 0)
    {W V : S10.Wall} (hW : Occurs S W) (hV : Occurs T V) :
    CrosscutPair W V (actualLevel h W) (actualLevel h V) := by
  intro s t hst
  apply hc.crosscut W V s t hW hV (subset_univ _) (subset_univ _)
  simpa only [realSideMean, sub_zero] using hst

/-- Compiled outline: the target follows from two independent, field-free
geometric bounds. The integer-lattice step is already proved. -/
theorem Gap14_from (hcross : CrossingBound) (hcontact : ContactBound) : P801.Gap14 := by
  intro h S T hS hT hHS hHT hST hTS
  have one : ∀ (A B : WallSystem) (p q : Bool),
      ValidSystem p A → ValidSystem q B →
      SphericalHierarchy h A → SphericalHierarchy h B →
      CellComparison univ h h B A 0 →
      ∀ W V, Occurs A W → Occurs B V → NoCrossing W V ∧
        ∀ s, TouchesFrom W V s → actualLevel h W = realSideMean h V s := by
    intro A B p q hA hB hHA hHB hBA W V hW hV
    have hw := (hA.1 W hW).1
    have hv := (hB.1 V hV).1
    have hc := crosscutPair_of_comparison hBA hV hW
    refine ⟨hcross W V _ _ hw hv hc, ?_⟩
    intro s hs
    exact integer_height_eq (actualLevel_integer (hHA.1 W hW))
      (actualLevel_integer (hHB.1 V hV)) s (hcontact W V _ _ hw hv hc s hs)
  exact ⟨one S T false true hS hT hHS hHT hTS,
    one T S true false hT hS hHT hHS hST⟩

end CriticalFK.P1016
