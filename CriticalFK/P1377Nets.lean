import CriticalFK.P1179Plan

/-! P1377: a common finite family of Cauchy sets controls a varying set.
Empty sets are allowed throughout; both approximation directions are explicit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P1377

def SetCauchy (S : ℕ → Set ST1.Sphere) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
    (∀ z ∈ S j, ∃ w ∈ S k, dist z w < ε) ∧
    (∀ w ∈ S k, ∃ z ∈ S j, dist z w < ε)

def Near (ε : ℝ) (S T : Set ST1.Sphere) : Prop :=
  (∀ z ∈ S, ∃ w ∈ T, dist z w < ε) ∧
  (∀ w ∈ T, ∃ z ∈ S, dist z w < ε)

theorem near_symm {ε : ℝ} {S T : Set ST1.Sphere} (h : Near ε S T) :
    Near ε T S := by
  constructor
  · intro w hw
    obtain ⟨z, hz, hd⟩ := h.2 w hw
    exact ⟨z, hz, by simpa only [dist_comm] using hd⟩
  · intro z hz
    obtain ⟨w, hw, hd⟩ := h.1 z hz
    exact ⟨w, hw, by simpa only [dist_comm] using hd⟩

theorem near_trans {ε δ : ℝ} {S T U : Set ST1.Sphere}
    (h : Near ε S T) (g : Near δ T U) : Near (ε + δ) S U := by
  constructor
  · intro z hz
    obtain ⟨w, hw, hzw⟩ := h.1 z hz
    obtain ⟨u, hu, hwu⟩ := g.1 w hw
    exact ⟨u, hu, (dist_triangle z w u).trans_lt (add_lt_add hzw hwu)⟩
  · intro u hu
    obtain ⟨w, hw, hwu⟩ := g.2 u hu
    obtain ⟨z, hz, hzw⟩ := h.2 w hw
    exact ⟨z, hz, (dist_triangle z w u).trans_lt (add_lt_add hzw hwu)⟩

def probeUnion {ι : Type} (T : ι → ℕ → Set ST1.Sphere)
    (F : Finset ι) (j : ℕ) : Set ST1.Sphere := ⋃ a ∈ F, T a j

theorem finite_union_cauchy {ι : Type} (T : ι → ℕ → Set ST1.Sphere)
    (F : Finset ι) (h : ∀ a ∈ F, SetCauchy (T a)) :
    SetCauchy (probeUnion T F) := by
  intro ε hε
  have he : ∀ a ∈ F, ∀ᶠ n in atTop, ∀ j ≥ n, ∀ k ≥ n,
      Near ε (T a j) (T a k) := by
    intro a ha
    obtain ⟨N, hN⟩ := h a ha ε hε
    exact (eventually_ge_atTop N).mono fun n hn j hj k hk =>
      hN j (hn.trans hj) k (hn.trans hk)
  have hf := (Finset.eventually_all F).mpr he
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  refine ⟨N, fun j hj k hk => ?_⟩
  constructor
  · intro z hz
    obtain ⟨a, ha, hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨w, hw, hd⟩ := (hN N le_rfl a ha j hj k hk).1 z hz
    exact ⟨w, mem_iUnion₂.mpr ⟨a, ha, hw⟩, hd⟩
  · intro w hw
    obtain ⟨a, ha, hw⟩ := mem_iUnion₂.mp hw
    obtain ⟨z, hz, hd⟩ := (hN N le_rfl a ha j hj k hk).2 w hw
    exact ⟨z, mem_iUnion₂.mpr ⟨a, ha, hz⟩, hd⟩

/-- The probes may depend on the tolerance, but are fixed before the index
goes to infinity. Membership in the finite family is the only uniformity needed. -/
theorem cauchy_of_probes {ι : Type} (S : ℕ → Set ST1.Sphere)
    (T : ι → ℕ → Set ST1.Sphere) (good : ι → Prop)
    (ht : ∀ a, good a → SetCauchy (T a))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ F : Finset ι,
      (∀ a ∈ F, good a) ∧ ∀ᶠ j in atTop, Near ε (S j) (probeUnion T F j)) :
    SetCauchy S := by
  intro ε hε
  obtain ⟨F, hF, hnear⟩ := hc (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := finite_union_cauchy T F
    (fun a ha => ht a (hF a ha)) (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hnear
  refine ⟨max N M, fun j hj k hk => ?_⟩
  have h1 := hM j ((le_max_right _ _).trans hj)
  have h2 := hM k ((le_max_right _ _).trans hk)
  have h3 : Near (ε / 3) (probeUnion T F j) (probeUnion T F k) :=
    hN j ((le_max_left _ _).trans hj) k ((le_max_left _ _).trans hk)
  have h4 := near_trans (near_trans h1 h3) (near_symm h2)
  change Near ε (S j) (S k)
  convert h4 using 1
  ring

theorem setCauchy_congr {S T : ℕ → Set ST1.Sphere}
    (he : ∀ᶠ j in atTop, S j = T j) (ht : SetCauchy T) : SetCauchy S := by
  intro ε hε
  obtain ⟨N, hN⟩ := ht ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  refine ⟨max N M, fun j hj k hk => ?_⟩
  rw [hM j ((le_max_right _ _).trans hj), hM k ((le_max_right _ _).trans hk)]
  exact hN j ((le_max_left _ _).trans hj) k ((le_max_left _ _).trans hk)

end CriticalFK.P1377
#print axioms CriticalFK.P1377.cauchy_of_probes
