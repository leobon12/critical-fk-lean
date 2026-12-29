import CriticalFK.P578InnerBox

/-! One source: the gap mass times the mass of the recorded helper block. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

/-- Which words the inner exploration has to begin with. -/
def innerWord (e : PassageCase) (r P : ℝ) (R : PassageRecord) (y d₀ d₁ : ℤ) (s : ℕ)
    (B : S20.RawBlock S20.DiskPayload) (w : List Move) : ℝ≥0∞ :=
  if ∃ G, InnerFits e r P R y d₀ d₁ s G ∧ w = G ++ blockWord B then 1 else 0

/-- The raw mass of these words, from the lattice mass `m` of the gap. -/
theorem gap_sum {e : PassageCase} {r P ρ : ℝ} {R : PassageRecord} {y d₀ d₁ : ℤ} {s : ℕ}
    {B : S20.RawBlock S20.DiskPayload} {m : ℝ≥0∞}
    (hs : |((s : ℤ) - y : ℝ)| ≤ (sourceWidth e : ℝ) * P)
    (hw : ∀ G, InnerFits e r P R y d₀ d₁ s G → Stays (G ++ blockWord B) ρ)
    (hm : m ≤ ∑' w : List Move, if w.length = helperInner e r ∧
      (∀ a, wsum w a = gapEnd R y d₀ d₁ s a) ∧ Stays w ((e.regime.v : ℝ)/20 * P)
        then wordMass w else 0) :
    m * wordMass (blockWord B) ≤ ∑' w : List Move,
      (if w.length = helperInner e r + (blockWord B).length ∧ Stays w ρ
        then wordMass w * innerWord e r P R y d₀ d₁ s B w else 0) := by
  have hiff : ∀ G : List Move, (G.length = helperInner e r ∧
      (∀ a, wsum G a = gapEnd R y d₀ d₁ s a) ∧ Stays G ((e.regime.v : ℝ)/20 * P)) ↔
      InnerFits e r P R y d₀ d₁ s G := fun G => by
    rw [Fin.forall_fin_two]
    exact ⟨fun h => ⟨hs,h.1,h.2.1.1,h.2.1.2,h.2.2⟩,
      fun h => ⟨h.2.1,⟨h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩⟩
  refine (mul_le_mul_left hm _).trans ?_
  rw [← ENNReal.tsum_mul_right]
  refine le_trans (ENNReal.tsum_le_tsum fun G => ?_)
    (tsum_family_le (fun G => InnerFits e r P R y d₀ d₁ s G) (fun G => G ++ blockWord B)
      (fun G G' _ _ h => List.append_cancel_right h)
      (fun w => if w.length = helperInner e r + (blockWord B).length ∧ Stays w ρ
        then wordMass w * innerWord e r P R y d₀ d₁ s B w else 0))
  by_cases hG : InnerFits e r P R y d₀ d₁ s G
  · have a1 : (G ++ blockWord B).length = helperInner e r + (blockWord B).length := by
      rw [List.length_append, hG.2.1]
    have a3 : innerWord e r P R y d₀ d₁ s B (G ++ blockWord B) = 1 := ite_eq_left ⟨G,hG,rfl⟩
    rw [ite_eq_left hG, ite_eq_left ((hiff G).2 hG), ite_eq_left ⟨a1,hw G hG⟩, a3, mul_one,
      wordMass_append]
  · rw [ite_eq_right hG, ite_eq_right (fun h => hG ((hiff G).1 h)), zero_mul]

/-- The law of the disk explored from the slot `s`. -/
theorem source_lower {e : PassageCase} {r P ρ : ℝ} {R : PassageRecord} {y d₀ d₁ : ℤ} {s l : ℕ}
    {B : S20.RawBlock S20.DiskPayload} {c : ℝ≥0∞} (hB : R.helper = some B) (hsl : s ≤ l)
    (hl : 8 ≤ l) (hρ : 0 ≤ ρ) (hρl : 8 * ρ + 8 ≤ l)
    (hp : ∀ (p x : ℕ) (w : List Move) (ρ : ℝ), Stays w ρ → 0 ≤ ρ → 8 * ρ + 8 ≤ p →
      (p : ℝ) / 4 ≤ x → (x : ℝ) ≤ 3 * p / 4 → c * wordMass w ≤
        ∫⁻ D, coinTape D {c | w <+: (targetedTrace ⟨p,D⟩ x c).steps} ∂S03.criticalDisk p)
    (n : ℕ) : c / 8 * ∑' w : List Move, (if w.length = n ∧ Stays w ρ
        then wordMass w * innerWord e r P R y d₀ d₁ s B w else 0) ≤
      ∫⁻ D, ∫⁻ x, coinTape D {c | InnerSeen e r P R y d₀ d₁ ⟨l,D⟩ s (x+1) c}
        ∂uniformBelow (l-1) ∂S03.criticalDisk l := by
  refine le_trans (targets_lower hl hρ hρl (fun x w hw h1 h2 => hp l x w ρ hw hρ hρl h1 h2)
    (innerWord e r P R y d₀ d₁ s B)) (reroot_lower (i := s) hsl _ _ ?_)
  intro D E hDE hloops
  refine lintegral_mono fun x => ?_
  dsimp only
  rw [coinTape_congr hloops]
  refine le_trans (tape_lower E (fun c => (targetedTrace ⟨l,E⟩ (x+1) c).steps) n ρ
    (innerWord e r P R y d₀ d₁ s B)
    (({c | InnerSeen e r P R y d₀ d₁ ⟨l,D⟩ s (x+1) c} : Set (List Bool)).indicator 1) ?_)
    (le_of_eq (lintegral_indicator_one MeasurableSet.of_discrete))
  intro c w _ _ hw
  unfold innerWord
  split_ifs with hG
  · obtain ⟨G,hG,rfl⟩ := hG
    rw [indicator_of_mem (show c ∈ {c | InnerSeen e r P R y d₀ d₁ ⟨l,D⟩ s (x+1) c} from
      ⟨E,B,G,hDE,hB,hG,hw⟩)]
    rfl
  · exact zero_le

end CriticalFK.P578
