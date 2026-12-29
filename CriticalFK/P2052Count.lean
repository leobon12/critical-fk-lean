import CriticalFK.P2052Walk
import CriticalFK.P2051Count

/-! P2052: the number of bad places, from the compiled comparison of P2051 (`Twins.fill_or`, `bad_places`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2052
open I01 P1856 P2051

theorem bad_le {S S' : Scene} {η : ℝ} {Z Z₁ : Set ℂ} {N : ℕ} (T : Twins S S' η Z N) (O : Once S) (hN : 1 ≤ N) {κ ρ R δ β κ₁ ε₁ r₀ r₁ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hR0 : 0 ≤ R)
    (hr : ∀ x, ∀ z ∈ pt '' Z₁, dist x z ≤ r₀ → x ∈ pt '' Z) (hr₀ : R + 20 * η + r₁ ≤ r₀)
    (hR : 2 * N * (κ + 10 * η) + 20 * η ≤ R) (hκ₁ : 2 * N * (κ + 10 * η) + 20 * η ≤ κ₁)
    (hA : LargeRims Z ε₁ δ S) (hB : NearOnLoop Z δ β κ₁ S) (hC : LinesApart Z ε₁ β S) (hM : PortMesh Z κ ρ S) (hE : ShortTrees Z ε₁ ρ S) :
    cnt (Bad S S' Z₁ r₁) ≤ N * ((2 + 2 * N * (2 * N * (N * N + N))) * ENNReal.ofReal (ε₁ * S.real.scale)) + (2 * (group S).length : ℕ) := by
  let A := BadPlace S Z δ β ρ
  let F : Set (Fl S) := {t | ∃ a ∈ A, S.flag a = some t}
  have hNe : (1:ℝ≥0∞) ≤ N := by exact_mod_cast hN
  have hF : cnt F ≤ cnt A := by
    let f : Fl S → Spot := fun t => if h : ∃ a ∈ A, S.flag a = some t then h.choose else (0,0,false)
    have hf {t : Fl S} (h : t ∈ F) : f t ∈ A ∧ S.flag (f t) = some t := by
      have h' : ∃ a ∈ A, S.flag a = some t := h
      simp only [f, dif_pos h']; exact h'.choose_spec
    refine cnt_inj f (fun t ht => (hf ht).1) fun t ht u hu he => ?_
    exact Option.some.inj ((hf ht).2.symm.trans (he ▸ (hf hu).2))
  have hsub : Bad S S' Z₁ r₁ ⊆ (⋃ t ∈ F, {a | S.flag a = some t}) ∪ {a | (∃ y p, Rim S a y p) ∧ ¬ ∃ y p, Open S a y p} := by
    rintro a ⟨⟨o, ho, z, hz, hd⟩, hrim, hG⟩
    by_cases hO : ∃ y p, Open S a y p
    · left
      obtain ⟨y, p, hO⟩ := hO
      obtain ⟨t, ht, -⟩ := id hO
      refine mem_iUnion₂.2 ⟨t, ?_, ht⟩
      by_contra hF
      rw [spot_eq ht] at ho
      have hZ : ∀ x, dist x o ≤ R + 20 * η → x ∈ pt '' Z := fun x hx => hr x z hz (by linarith [dist_triangle x o z])
      have hNa : S.Near Z a := ⟨o, by rwa [spot_eq ht], hZ o (by rw [dist_self]; linarith)⟩
      have hnA : a ∉ A := fun h => hF ⟨a, h, ht⟩
      simp only [A, BadPlace, mem_union, not_or] at hnA
      obtain ⟨⟨h1, h2⟩, h3⟩ := hnA
      refine hG (T.fill_or hη hκ hM hB ht hO ho hZ ?_ hR hκ₁ hR0 (fun h => ?_) fun k y n h4 h5 => h3 ⟨t, k, y, n, ht, h4, h5⟩)
      · by_contra h; exact h2 ⟨hNa, ⟨y, p, hO⟩, h⟩
      · obtain ⟨u, e1, e2⟩ := h; exact h1 ⟨hNa, u, e1, ⟨y, p, hO.toRim⟩, e2⟩
    · exact .inr ⟨hrim, hO⟩
  refine (cnt_mono hsub).trans ((cnt_union _ _).trans (add_le_add ?_ (cnt_nat (by exact_mod_cast O.roots))))
  refine (cnt_fibre F _ hNe fun t _ => cnt_nat (T.facts.fibre t)).trans ?_
  exact mul_le_mul_right (hF.trans (bad_places T.facts T.cover hN hA hC hE)) _

/-- In real numbers: fewer than L + 1 bad places. -/
theorem bad_lt {S S' : Scene} {Z₁ : Set ℂ} {r₁ K ε₁ ρ₁ : ℝ} {G : ℕ} {N : ℕ} (hK : K = N * (2 + 2 * N * (2 * N * (N * N + N)))) (hP : 0 < S.real.scale) (hε : 0 ≤ ε₁)
    (h : cnt (Bad S S' Z₁ r₁) ≤ N * ((2 + 2 * N * (2 * N * (N * N + N))) * ENNReal.ofReal (ε₁ * S.real.scale)) + (2 * G : ℕ))
    (h1 : K * ε₁ ≤ ρ₁ / 2) (h2 : (2 * G : ℝ) ≤ ρ₁ / 2 * S.real.scale) : (Bad S S' Z₁ r₁).encard < (⌊ρ₁ * S.real.scale⌋₊ : ℕ∞) + 1 := by
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have h3 : (N : ℝ≥0∞) * ((2 + 2 * N * (2 * N * (N * N + N))) * ENNReal.ofReal (ε₁ * S.real.scale)) + (2 * G : ℕ) = ENNReal.ofReal (K * (ε₁ * S.real.scale) + 2 * G) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hK0, ← mul_assoc]
    congr 1
    · congr 1
      rw [hK, show (N * (2 + 2 * N * (2 * N * (N * N + N))) : ℝ) = ((N * (2 + 2 * N * (2 * N * (N * N + N))) : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
      push_cast; ring
    · rw [show (2 * G : ℝ) = ((2 * G : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  rw [h3] at h
  have h4 : K * (ε₁ * S.real.scale) + 2 * G ≤ ρ₁ * S.real.scale := by nlinarith
  have h5 : ρ₁ * S.real.scale < (⌊ρ₁ * S.real.scale⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h6 : cnt (Bad S S' Z₁ r₁) < ((⌊ρ₁ * S.real.scale⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
    refine h.trans_lt ?_
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by push_cast; linarith)
  unfold cnt at h6
  exact_mod_cast h6
end CriticalFK.P2052
