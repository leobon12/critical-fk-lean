import CriticalFK.P221HistoryAtlas
import CriticalFK.P221ChartBounds

/-! The finite history atlas provides the observation window and the exact
ordered list of chart-relative origins required by the caller definition. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11
namespace HistoryAtlas
variable {d : DepthReader} {J : ExtensionArray} {roots : ℕ → ℕ}
  {K : Set ℂ} {U : Window} (A : HistoryAtlas d J roots K U)

abbrev Index := {z : K // z ∈ A.charts}

instance : Fintype A.Index := inferInstanceAs (Fintype {z // z ∈ A.charts})

def patch (a : ℝ) (i : A.Index) : Window :=
  ⟨ball i.val.val (a * A.radius i.val), isOpen_ball⟩

def unionWindow (a : ℝ) : Window :=
  ⟨⋃ i : A.Index, points (A.patch a i), isOpen_iUnion fun _ => isOpen_ball⟩

theorem patch_mono {a b : ℝ} (hab : a ≤ b) (i : A.Index) :
    A.patch a i ≤ A.patch b i :=
  ball_subset_ball (mul_le_mul_of_nonneg_right hab (A.positive i.val).le)

theorem patch_closure {a : ℝ} (ha : a ≤ 4) (i : A.Index) :
    closure (points (A.patch a i)) ⊆ points U := by
  exact (closure_minimal (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right ha
      (A.positive i.val).le))) isClosed_closedBall).trans (A.contained i.val)

theorem union_closure {a : ℝ} (ha : a ≤ 4) :
    closure (points (A.unionWindow a)) ⊆ points U := by
  change closure (⋃ i : A.Index, points (A.patch a i)) ⊆ _
  rw [closure_iUnion_of_finite]
  exact iUnion_subset fun i => A.patch_closure ha i

theorem union_bounded (a : ℝ) : Bornology.IsBounded (points (A.unionWindow a)) := by
  exact Bornology.isBounded_iUnion.mpr fun i : A.Index => isBounded_ball

theorem union_cover : K ⊆ points (A.unionWindow 1) := by
  intro z hz
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (A.cover hz)
  refine mem_iUnion.mpr ⟨⟨i, hi⟩, ?_⟩
  change z ∈ ball i.val (1 * A.radius i)
  simpa only [one_mul] using hzi

def chartList : List A.Index := Finset.univ.toList

def origins (s : ℕ) : DepthOrigins :=
  A.chartList.map fun i => (A.patch 3 i, A.origin i.val s)

theorem origins_charts (s : ℕ) :
    (A.origins s).map Prod.fst = A.chartList.map (A.patch 3) := by
  simp only [origins, List.map_map, Function.comp_def]

theorem origins_valid : ValidDepthOrigins K U A.origins := by
  refine ⟨A.chartList.map (A.patch 3), ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
    exact A.patch_closure (by norm_num) i
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (A.union_cover hz)
    refine mem_iUnion₂.mpr ⟨A.patch 3 i, ?_, A.patch_mono (by norm_num) i hi⟩
    exact List.mem_map.mpr ⟨i, by simp [chartList], rfl⟩
  · intro s
    refine ⟨A.origins_charts s, ?_⟩
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact A.even i.val s

end HistoryAtlas
end CriticalFK.P221
