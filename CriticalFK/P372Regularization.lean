import CriticalFK.S17StatementsRetests
import Mathlib.Topology.MetricSpace.Closeds

/-! P372. U9.regularization: Fatou for events, realization of a certificate, and the compact
record of a sequence of walks with bounded cost in a compact set. No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P372
open S17

/-- Fatou for events. -/
theorem measure_le_liminf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Set Ω) (B : ℕ → Set Ω) (h : ∀ᵐ ω ∂μ, ω ∈ A → ∀ᶠ j in atTop, ω ∈ B j) :
    μ A ≤ liminf (fun j => μ (B j)) atTop := by
  have h1 : μ A ≤ μ (⋃ n, ⋂ j ≥ n, B j) := by
    refine measure_mono_ae ?_
    filter_upwards [h] with ω hω hA
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hω hA)
    exact mem_iUnion.2 ⟨n, mem_iInter₂.2 fun j hj => hn j hj⟩
  have hmono : Monotone fun n => ⋂ j ≥ n, B j := fun m n hmn ω hω =>
    mem_iInter₂.2 fun j hj => mem_iInter₂.1 hω j (le_trans hmn hj)
  rw [hmono.measure_iUnion] at h1
  rw [liminf_eq_iSup_iInf_of_nat]
  exact h1.trans (iSup_mono fun n => le_iInf₂ fun j hj => measure_mono fun ω hω =>
    mem_iInter₂.1 hω j hj)

/-- A certificate is realized eventually, with open losses. -/
theorem certificate_realized {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W}
    {ω : Ω} {K V : Set O} {x y : O} {t : ℝ≥0} (h : ProtectedCertificate E ω K x y t)
    (hV : IsOpen V) (hKV : K ⊆ V) (hE : OrderedWalkLaws E) {ε η : ℝ≥0} (hε : 0 < ε)
    (hη : 0 < η) :
    ∀ᶠ j in atTop, ∃ w : W j, E.available ω j w ∧
      dist (E.draw ω j w 0) x < ε ∧ dist (E.draw ω j w 1) y < ε ∧
      range (E.draw ω j w) ⊆ V ∧ E.cost ω j w ≤ (t : ℝ≥0∞) + η := by
  classical
  obtain ⟨r, ⟨-, hx, hy, hs0, hs1, -, hK, -⟩, hr⟩ := h
  have := hr 1 ![0, 1] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all) rfl rfl
    (fun a b => if a = 0 ∧ b = 1 then V else univ) (by
      intro a b _
      by_cases hc : a = 0 ∧ b = 1
      · rw [ite_eq_left hc]
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨hV, hK.trans hKV⟩
      · rw [ite_eq_right hc]; exact ⟨isOpen_univ, subset_univ _⟩) ε η hε hη
  filter_upwards [this] with j hj
  obtain ⟨w, k, hw, -, hk0, hk1, hd, hc⟩ := hj
  have hk1' : k 1 = E.edges ω j w := hk1
  have L := hE.1 ω j w hw
  obtain ⟨hp, hpr, hpc⟩ := hc 0 1 (by simp)
  have d0 := hd 0
  have d1 := hd 1
  simp only [hk0, hk1', ite_true, and_self] at hp hpr hpc d0 d1
  have P := L.2.2.1 0 _ (Nat.zero_le _) le_rfl
  refine ⟨_, hp, ?_, ?_, hpr, hpc.trans ?_⟩
  · rw [P.2.2.1]; simpa [hx] using d0
  · rw [P.2.2.2.1]; simpa [hy] using d1
  · refine add_le_add ?_ le_rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hs0, tsub_zero]
    exact_mod_cast hs1

/-- The mark `q` of a walk with `n` edges. -/
def markIndex (n : ℕ) (q : MarkTime) : ℕ := ⌊(q.1 : ℚ) * n⌋₊

theorem markIndex_mono (n : ℕ) : Monotone (markIndex n) := fun _ _ hab =>
  Nat.floor_mono (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n))

theorem markIndex_zero (n : ℕ) : markIndex n 0 = 0 := by simp [markIndex]
theorem markIndex_one (n : ℕ) : markIndex n 1 = n := by simp [markIndex]
theorem markIndex_le (n : ℕ) (q : MarkTime) : markIndex n q ≤ n := by
  have h : q ≤ 1 := q.2.2
  exact (markIndex_mono n h).trans_eq (markIndex_one n)

/-- Consecutive cuts. -/
theorem range_split {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W} {ω : Ω}
    {j : ℕ} (hE : OrderedWalkLaws E) {w : W j} (hw : E.available ω j w) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ E.edges ω j w) :
    range (E.draw ω j (E.part j w a c)) = range (E.draw ω j (E.part j w a b)) ∪
      range (E.draw ω j (E.part j w b c)) := by
  rcases Nat.eq_zero_or_pos (E.edges ω j w) with hz | hp
  · obtain rfl : c = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain rfl : a = 0 := by omega
    rw [union_self]
  · obtain ⟨t, hm, -, -, -, hr⟩ := (hE.2 ω j w hw).2 hp
    have h1 := hr ⟨a, by omega⟩ ⟨b, by omega⟩ hab
    have h2 := hr ⟨b, by omega⟩ ⟨c, by omega⟩ hbc
    have h3 := hr ⟨a, by omega⟩ ⟨c, by omega⟩ (hab.trans hbc)
    simp only at h1 h2 h3
    rw [h1, h2, h3, ← image_union, Icc_union_Icc_eq_Icc (hm hab) (hm hbc)]

theorem mem_of_tendsto_compacts {X : Type*} [MetricSpace X] {x : ℕ → X} {a : X}
    {S : ℕ → TopologicalSpace.NonemptyCompacts X} {T : TopologicalSpace.NonemptyCompacts X}
    (hx : Tendsto x atTop (𝓝 a)) (hS : Tendsto S atTop (𝓝 T)) (h : ∀ j, x j ∈ S j) : a ∈ T := by
  have h1 := (TopologicalSpace.NonemptyCompacts.lipschitz_infDist.continuous.tendsto (a, T)).comp
    (hx.prodMk_nhds hS)
  have h2 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (Metric.infDist a (T : Set X))) := by
    refine h1.congr fun j => ?_
    exact Metric.infDist_zero_of_mem (h j)
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  exact (T.isCompact.isClosed.mem_iff_infDist_zero T.nonempty).2 h3

end CriticalFK.P372
