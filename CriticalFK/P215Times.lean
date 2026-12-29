import CriticalFK.P215FiniteChain
import Mathlib.Topology.UnitInterval

/-! Monotone finite subdivisions on a compact set of hitting times. -/
noncomputable section
open Set
namespace CriticalFK.P215

theorem exists_last_time {K : Set ℝ} (hK : IsCompact K) (h0 : 0 ∈ K)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ s ∈ K, s ≤ t ∧ ∀ u ∈ K, u ≤ t → u ≤ s := by
  obtain ⟨s, hs, hmax⟩ := (hK.inter_right isClosed_Iic).exists_isGreatest
    (show (K ∩ Iic t).Nonempty from ⟨0, h0, ht⟩)
  exact ⟨s, hs.1, hs.2, fun u hu hut => hmax ⟨hu, hut⟩⟩

theorem exists_next_time {K : Set ℝ} (hK : IsCompact K) (h1 : 1 ∈ K)
    {t : ℝ} (ht : t ≤ 1) :
    ∃ s ∈ K, t ≤ s ∧ ∀ u ∈ K, t ≤ u → s ≤ u := by
  obtain ⟨s, hs, hmin⟩ := (hK.inter_right isClosed_Ici).exists_isLeast
    (show (K ∩ Ici t).Nonempty from ⟨1, h1, ht⟩)
  exact ⟨s, hs.1, hs.2, fun u hu htu => hmin ⟨hu, htu⟩⟩

/-- Round down each time to its last hit. Endpoints are retained and the
rounding is monotone; repeated rounded times are permitted. -/
theorem exists_last_time_map {K : Set ℝ} (hK : IsCompact K)
    (hKI : K ⊆ Icc 0 1) (h0 : 0 ∈ K) (h1 : 1 ∈ K) :
    ∃ l : unitInterval → ℝ, l 0 = 0 ∧ l 1 = 1 ∧ Monotone l ∧
      ∀ t, l t ∈ K ∧ l t ≤ t ∧ ∀ u ∈ K, u ≤ t → u ≤ l t := by
  choose l hlK hlt hlmax using
    (fun t : unitInterval => exists_last_time hK h0 t.property.1)
  refine ⟨l, ?_, ?_, ?_, fun t => ⟨hlK t, hlt t, hlmax t⟩⟩
  · exact le_antisymm (hlt 0) (hKI (hlK 0)).1
  · exact le_antisymm (hlt 1) (hlmax 1 1 h1 le_rfl)
  · intro s t hst
    exact hlmax t _ (hlK s) ((hlt s).trans hst)

/-- The portion removed by rounding down belongs to one complementary
interval, unless the time already is a hit. -/
theorem last_time_gap {K : Set ℝ} (hK : IsCompact K) (h1 : 1 ∈ K)
    {s t : ℝ} (_hs : s ∈ K) (hst : s ≤ t) (ht : t ≤ 1)
    (hmax : ∀ u ∈ K, u ≤ t → u ≤ s) :
    s = t ∨ ∃ v ∈ K, t ≤ v ∧ s < v ∧ Disjoint (Ioo s v) K := by
  by_cases he : s = t
  · exact Or.inl he
  have hst' : s < t := lt_of_le_of_ne hst he
  obtain ⟨v, hv, htv, hmin⟩ := exists_next_time hK h1 ht
  refine Or.inr ⟨v, hv, htv, hst'.trans_le htv, ?_⟩
  rw [Set.disjoint_left]
  intro u hu huK
  rcases le_total u t with hut | htu
  · exact (not_le_of_gt hu.1) (hmax u huK hut)
  · exact (not_le_of_gt hu.2) (hmin u huK htu)

end CriticalFK.P215
