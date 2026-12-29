import CriticalFK.P469Nest
import CriticalFK.P457Tree

/-! Discovery times of either parity are dense in the nested trunk interval. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469

/-- Both positive and negative discoveries occur in every open subinterval
of the trunk. This is a deterministic consequence of filling and shrinking. -/
theorem dense_foundAt {N : S42.Nest} (hF : S42.Fills N) (hS : S42.Shrinks N)
    {p : ℝ × (ℝ × ℝ)} (hp : N [] = some p) (e : Bool)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ p.2.2) :
    ∃ σ q, σ ≠ [] ∧ N σ = some q ∧ (Even σ.length ↔ e = true) ∧
      S44.foundAt N σ ∈ Ioo u v := by
  set δ := (v - u) / 3 with hδ
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hvol : volume (Ioo (u + δ) (v - δ)) ≠ 0 := by
    rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
    dsimp [δ]
    linarith
  obtain ⟨w, hw, hw'⟩ : ∃ w ∈ Ioo (u + δ) (v - δ),
      w ∈ Ico 0 p.2.2 → ∀ n : ℕ,
        ∃ σ q, σ.length = n ∧ N σ = some q ∧ w ∈ P457.seg N σ q := by
    by_contra hc
    push Not at hc
    refine hvol (measure_mono_null (fun w hw => ?_) (P457.ae_level hF hp))
    obtain ⟨ha, n, hb⟩ := hc w hw
    intro h
    obtain ⟨σ, q, h1, h2, h3⟩ := h ha n
    exact hb σ q h1 h2 h3
  obtain ⟨m, hm⟩ := hS δ hδ0
  let n : ℕ := 2 * (m + 1) + if e then 0 else 1
  have hmn : m ≤ n := by dsimp [n]; split <;> omega
  have hn0 : n ≠ 0 := by dsimp [n]; split <;> omega
  have hne : Even n ↔ e = true := by
    cases e <;> simp [n]
  obtain ⟨σ, q, hlen, hq, hseg⟩ := hw'
    ⟨by linarith [hw.1], by linarith [hw.2]⟩ n
  have hσ : σ ≠ [] := by
    intro he
    apply hn0
    rw [← hlen, he]
    rfl
  have hshort := (hm σ (hlen ▸ hmn) q hq).2
  have hstart : u < N.start σ := by
    have := hseg.2
    linarith [hw.1]
  have hend : N.start σ + q.2.2 < v := by
    have := hseg.1
    linarith [hw.2]
  refine ⟨σ, q, hσ, hq, hlen ▸ hne, ?_⟩
  unfold S44.foundAt
  split_ifs
  · exact ⟨hstart, by linarith [(hF.pos σ q hq).2]⟩
  · simp only [hq, Option.map_some, Option.getD_some]
    exact ⟨by linarith [(hF.pos σ q hq).2], hend⟩

theorem dense_positive_jumps {N : S42.Nest} {x : ℝ → ℝ}
    (hF : S42.Fills N) (hS : S42.Shrinks N) (hT : S42.Traces N x)
    {p : ℝ × (ℝ × ℝ)} (hp : N [] = some p)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ p.2.2) :
    ∃ t ∈ Ioo u v, 0 < x t - Function.leftLim x t := by
  obtain ⟨σ, q, hσ, hq, he, ht⟩ := dense_foundAt hF hS hp true hu huv hv
  exact ⟨_, ht, (traces_jump_pos_iff hF hT .left hσ hq).2 (he.2 rfl)⟩

theorem dense_negative_jumps {N : S42.Nest} {x : ℝ → ℝ}
    (hF : S42.Fills N) (hS : S42.Shrinks N) (hT : S42.Traces N x)
    {p : ℝ × (ℝ × ℝ)} (hp : N [] = some p)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ p.2.2) :
    ∃ t ∈ Ioo u v, x t - Function.leftLim x t < 0 := by
  obtain ⟨σ, q, hσ, hq, he, ht⟩ := dense_foundAt hF hS hp false hu huv hv
  refine ⟨_, ht, ?_⟩
  rw [traces_jump hT .left hσ hq, ite_eq_right (by simpa using he)]
  exact neg_neg_of_pos (cellLens_sum_pos hF .left hq)

end CriticalFK.P469

#print axioms CriticalFK.P469.dense_foundAt
#print axioms CriticalFK.P469.dense_positive_jumps
#print axioms CriticalFK.P469.dense_negative_jumps
