import CriticalFK.P02AtlasPotentials
import CriticalFK.P02RegularGeometry

/-! Local equality and the topology of the metric pasted from an open atlas. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P02.Atlas.Data
variable {U : Window} (A : Atlas.Data U)

/-- A positive chart ball is contained in a compact set inside any prescribed
ambient neighborhood. -/
theorem exists_escape_radius (i : A.Index) (x : A.window i)
    (O : Set ℂ) (hO : IsOpen O) (hx : (x : ℂ) ∈ O) :
    ∃ (K : Set ℂ) (r : ℝ≥0), IsClosed K ∧ K ⊆ (A.window i : Set ℂ) ∩ O ∧
      0 < (r : ℝ≥0∞) ∧ ∀ z : A.window i,
        A.distance i (x, z) < r → (z : ℂ) ∈ K := by
  obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset
    ((A.window i).isOpen.inter hO) ⟨x.2, hx⟩
  have ho : IsOpen {z : A.window i | (z : ℂ) ∈ interior K} :=
    isOpen_interior.preimage continuous_subtype_val
  obtain ⟨ε, hε, hb⟩ := ((A.regular i).topology _).mp ho x hxK
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  exact ⟨K, r, hK.isClosed, hKO, hr,
    fun z hz => interior_subset (hb (hz.trans hrε))⟩

/-- The finite-chain candidate agrees with each chart on a neighborhood of its
diagonal. The domination hypothesis is satisfied by finite-chain distances. -/
theorem locally_eq (k : U → U → ℝ≥0∞) (hk : A.DominatesPotentials k)
    (hup : ∀ i (x y : A.window i), k (A.inclusion i x) (A.inclusion i y) ≤
      A.distance i (x, y)) (i : A.Index) (x : A.window i) :
    ∃ N : Set (A.window i), IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, ∀ z ∈ N,
      k (A.inclusion i y) (A.inclusion i z) = A.distance i (y, z) := by
  obtain ⟨K, r, hK, hKW, hr, hball⟩ := A.exists_escape_radius i x univ isOpen_univ (mem_univ _)
  let δ : ℝ≥0∞ := (r : ℝ≥0∞) / 4
  have hδ : 0 < δ := ENNReal.div_pos hr.ne' (by norm_num)
  have h3δ : δ + δ + δ < (r : ℝ≥0∞) := by
    dsimp [δ]
    have hh : r / 4 + r / 4 + r / 4 < r := by
      apply NNReal.coe_lt_coe.mp
      simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat]
      have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      linarith
    exact_mod_cast hh
  let N : Set (A.window i) := {y | A.distance i (x, y) < δ}
  have hn : IsOpen N := isOpen_lt
    ((A.distance i).continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
  refine ⟨N, hn, by simpa [N, (A.regular i).metric.1] using hδ,
    fun y hy z hz => le_antisymm (hup i y z) ?_⟩
  have hyz : A.distance i (y, z) < δ + δ :=
    ((A.regular i).metric.2.2.2 y x z).trans_lt (ENNReal.add_lt_add
      (by simpa only [(A.regular i).metric.2.2.1 y x] using (show A.distance i (x, y) < δ from hy)) hz)
  have hb : ∀ w : A.window i, A.distance i (y, w) < δ + δ → (w : ℂ) ∈ K := by
    intro w hw
    apply hball
    exact ((A.regular i).metric.2.2.2 x y w).trans_lt
      ((ENNReal.add_lt_add hy hw).trans (by simpa [add_assoc] using h3δ))
  have hp := A.potential_le k hk i y (δ + δ) K hK
    (hKW.trans inter_subset_left) hb (A.inclusion i z)
  rwa [A.potential_inclusion, min_eq_right hyz.le] at hp

theorem separates (k : U → U → ℝ≥0∞) (hk : A.DominatesPotentials k)
    (hcover : ∀ x : U, ∃ i, (x : ℂ) ∈ (A.window i : Set ℂ))
    (x y : U) (hxy : k x y = 0) : x = y := by
  obtain ⟨i, hx⟩ := hcover x
  let x' : A.window i := ⟨x, hx⟩
  obtain ⟨K, r, hK, hKW, hr, hb⟩ := A.exists_escape_radius i x' univ isOpen_univ (mem_univ _)
  have hp := A.potential_le k hk i x' r K hK (hKW.trans inter_subset_left) hb y
  have he : A.inclusion i x' = x := rfl
  rw [he, hxy] at hp
  by_cases hy : (y : ℂ) ∈ (A.window i : Set ℂ)
  · have hmin : min (r : ℝ≥0∞) (A.distance i (x', ⟨y, hy⟩)) = 0 := by
      exact le_antisymm (by simpa [potential, hy] using hp) zero_le
    have hz : A.distance i (x', ⟨y, hy⟩) = 0 := by
      rcases le_total (r : ℝ≥0∞) (A.distance i (x', ⟨y, hy⟩)) with h | h
      · rw [min_eq_left h] at hmin
        exact (hr.ne' hmin).elim
      · rwa [min_eq_right h] at hmin
    exact Subtype.ext (congrArg (fun w : A.window i => (w : ℂ)) ((A.regular i).metric.2.1 _ _ hz))
  · have hp' : (r : ℝ≥0∞) ≤ 0 := by simpa [potential, hy] using hp
    exact (not_le_of_gt hr hp').elim

/-- Every prescribed open neighborhood contains a ball for the pasted distance. -/
theorem ball_subset (k : U → U → ℝ≥0∞) (hk : A.DominatesPotentials k)
    (hcover : ∀ x : U, ∃ i, (x : ℂ) ∈ (A.window i : Set ℂ))
    (O : Set U) (hO : IsOpen O) (x : U) (hx : x ∈ O) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ y : U, k x y < r → y ∈ O := by
  obtain ⟨i, hxW⟩ := hcover x
  let x' : A.window i := ⟨x, hxW⟩
  have hopen : IsOpen (Subtype.val '' O : Set ℂ) := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hO
  obtain ⟨K, r, hK, hKW, hr, hb⟩ := A.exists_escape_radius i x'
    (Subtype.val '' O) hopen ⟨x, hx, rfl⟩
  refine ⟨r, hr, fun y hy => ?_⟩
  have hp := (A.potential_le k hk i x' r K hK (hKW.trans inter_subset_left) hb y).trans_lt hy
  have hyK : (y : ℂ) ∈ K := by
    by_contra hn
    rw [A.potential_eq_of_not_mem i x' r K hb hn] at hp
    exact lt_irrefl _ hp
  obtain ⟨z, hz, he⟩ := (hKW hyK).2
  have hzy : z = y := Subtype.ext he
  exact hzy ▸ hz

end CriticalFK.P02.Atlas.Data
