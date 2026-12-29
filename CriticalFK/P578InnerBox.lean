import CriticalFK.P578Main

/-! The offspring disk: ordinary source, target and directions show the helper part of
the record with the full lattice order, uniformly in the size and in the two anchors. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

/-- Probability, for a fixed disk `J`, to see the helper part of the record. -/
def innerProb (e : PassageCase) (r P : ℝ) (R : PassageRecord) (y d₀ d₁ : ℤ) (J : S08.Filling) :
    ℝ≥0∞ :=
  ∫⁻ s, ∫⁻ x, coinTape J.2 {c | InnerSeen e r P R y d₀ d₁ J s (x+1) c}
    ∂uniformBelow (J.1-1) ∂uniformBelow J.1

theorem movesSum_word (l : List (S20.RetainedMove S20.DiskPayload)) (a : Fin 2) :
    movesSum l a = wsum (l.map fun m => (m.step, m.filling)) a := by
  simp only [movesSum, wsum, List.map_map]; rfl

theorem blockWord_take (B : S20.RawBlock S20.DiskPayload) (i : ℕ) (a : Fin 2) :
    wsum ((blockWord B).take i) a = movesSum (B.moves.take i) a := by
  rw [movesSum_word, blockWord, List.map_take]

theorem coinTape_congr {p : ℕ} {D E : S03.Disk p} (h : S03.diskLoops D = S03.diskLoops E) :
    coinTape D = coinTape E := by
  unfold coinTape; rw [h]

/-- The regular helper word stays in a box of the size of its bound. -/
theorem inner_stays {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} (hP : 0 < P)
    {R : PassageRecord} {B : S20.RawBlock S20.DiskPayload}
    (hB : ∀ a, ∀ i ≤ B.moves.length,
      |((R.helperOffsets a - seamNear e P + movesSum (B.moves.take i) a : ℤ) : ℝ)| <
        (e.bound : ℝ) * P)
    {y d₀ d₁ : ℤ} (h0 : |(d₀ : ℝ) - seamNear e P| ≤ (e.regime.v : ℝ)/250 * P)
    (h1 : |(d₁ : ℝ) - seamNear e P| ≤ (e.regime.v : ℝ)/250 * P) {s : ℕ} {G : List Move}
    (hG : InnerFits e r P R y d₀ d₁ s G) :
    Stays (G ++ blockWord B) (((e.bound : ℝ) + e.regime.v) * P) := by
  obtain ⟨⟨-,-,-,-,hv,-,-,-,hi,hiv⟩,hb,-⟩ := he
  have hv' : (0 : ℝ) < e.regime.v := by exact_mod_cast hv
  have hi' : (0 : ℝ) < e.regime.inset := by exact_mod_cast hi
  have hb' : (0 : ℝ) < e.bound := by exact_mod_cast hb
  obtain ⟨hs,hl,g0,g1,hst⟩ := hG
  have hw : (sourceWidth e : ℝ) = ((e.regime.v : ℝ)/10 - e.regime.inset)/100 := by
    simp [sourceWidth]
  rw [hw] at hs
  push_cast at hs
  have hvP : 0 < (e.regime.v : ℝ) * P := by positivity
  have hiP : 0 < (e.regime.inset : ℝ) * P := by positivity
  have hbP : 0 < (e.bound : ℝ) * P := by positivity
  intro j hj a
  rw [List.take_append, wsum_append]
  by_cases hjG : j ≤ G.length
  · rw [Nat.sub_eq_zero_of_le hjG, List.take_zero, wsum_nil, add_zero]
    refine (hst j hjG a).trans (by nlinarith)
  · push Not at hjG
    rw [List.take_of_length_le hjG.le, blockWord_take]
    have hk : j - G.length ≤ B.moves.length := by
      simp only [List.length_append, blockWord, List.length_map] at hj; omega
    have h2 := abs_lt.1 (hB a _ hk)
    have h3 := abs_le.1 hs
    have h4 := abs_le.1 h0
    have h5 := abs_le.1 h1
    push_cast at h2
    rw [abs_le]
    fin_cases a
    · simp only [Fin.zero_eta] at *
      rw [g0]; push_cast
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
    · simp only [Fin.mk_one] at *
      rw [g1]; push_cast
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]

/-- The displacement which the initial gap has to realize. -/
def gapEnd (R : PassageRecord) (y d₀ d₁ : ℤ) (s : ℕ) : Fin 2 → ℤ :=
  ![R.helperOffsets 0 - d₀ + (s - y), R.helperOffsets 1 - d₁ - (s - y)]

theorem gapEnd_small {e : PassageCase} {d : ℕ} (he : e.Valid d) {P : ℝ} (hP : 0 < P)
    {R : PassageRecord}
    (hoff : ∀ a, |(R.helperOffsets a : ℝ) - seamNear e P| < (e.regime.v : ℝ)/200 * P)
    {y d₀ d₁ : ℤ} (h0 : |(d₀ : ℝ) - seamNear e P| ≤ (e.regime.v : ℝ)/250 * P)
    (h1 : |(d₁ : ℝ) - seamNear e P| ≤ (e.regime.v : ℝ)/250 * P) {s : ℕ}
    (hs : |((s : ℤ) - y : ℝ)| ≤ (sourceWidth e : ℝ) * P) (a : Fin 2) :
    |(gapEnd R y d₀ d₁ s a : ℝ)| ≤ (e.regime.v : ℝ)/90 * P := by
  obtain ⟨⟨-,-,-,-,hv,-,-,-,hi,-⟩,-⟩ := he
  have hv' : (0 : ℝ) < e.regime.v := by exact_mod_cast hv
  have hi' : (0 : ℝ) < e.regime.inset := by exact_mod_cast hi
  have hw : (sourceWidth e : ℝ) = ((e.regime.v : ℝ)/10 - e.regime.inset)/100 := by
    simp [sourceWidth]
  rw [hw] at hs
  push_cast at hs
  have hvP : 0 < (e.regime.v : ℝ) * P := by positivity
  have hiP : 0 < (e.regime.inset : ℝ) * P := by positivity
  have k0 := abs_lt.1 (hoff 0)
  have k1 := abs_lt.1 (hoff 1)
  have k2 := abs_le.1 hs
  have k3 := abs_le.1 h0
  have k4 := abs_le.1 h1
  rw [abs_le]
  fin_cases a
  · simp only [gapEnd, Fin.zero_eta, Matrix.cons_val_zero]
    push_cast
    constructor <;> linarith [k0.1, k0.2, k2.1, k2.2, k3.1, k3.2]
  · simp only [gapEnd, Fin.mk_one, Matrix.cons_val_one]
    push_cast
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k4.1, k4.2]

end CriticalFK.P578
