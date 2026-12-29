import CriticalFK.P1999Defs
import CriticalFK.P1819Marks
import CriticalFK.P1968Laws
import CriticalFK.P659Seeds

/-! P1999: the turn of one seed keeps the law of the tape, and moves the slot of the source. Then the assembly step for two laws. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1999
open I01

/-- One seed moved by t, modulo 1. -/
def turnSeed (κ : SeedKey) (t : ℝ) (s : Seeds) : Seeds := Function.update s κ (Int.fract (s κ + t))

theorem seed_shift (t : ℝ) : MeasurePreserving (fun u => Int.fract (u+t)) seedLaw seedLaw := by
  have h : P494.unif = seedLaw := Measure.restrict_congr_set Ioo_ae_eq_Ico
  rw [← h]; exact P1968.unif_shift t

theorem turnSeed_law (κ : SeedKey) (t : ℝ) : MeasurePreserving (turnSeed κ t) seedsLaw seedsLaw := by
  let _ := P659.seed_probability
  let g : SeedKey → ℝ → ℝ := fun q => if q = κ then fun u => Int.fract (u+t) else id
  have hg : ∀ q, MeasurePreserving (g q) seedLaw seedLaw := fun q => by
    by_cases hq : q = κ
    · simp only [g, hq, ite_true]; exact seed_shift t
    · simp only [g, hq, ite_false]; exact MeasurePreserving.id _
  have e : turnSeed κ t = fun s q => g q (s q) := by
    funext s q
    by_cases hq : q = κ
    · subst hq; simp [turnSeed, g]
    · simp [turnSeed, g, hq]
  rw [e]
  refine ⟨Measurable.of_eval fun q => (hg q).measurable.comp (measurable_pi_apply q), ?_⟩
  have := Measure.infinitePi_map_pi (μ := fun _ : SeedKey => seedLaw) (f := g) fun q => (hg q).measurable
  unfold seedsLaw
  rw [this]; congr 1; funext q; exact (hg q).map_eq

/-- The slot before the turn. -/
theorem slot_turned {p : ℕ} (hp : 0 < p) (i : ℕ) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    P1311.spot p u = (i + P1311.spot p (Int.fract (u + -(i / p : ℝ)))) % p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  set v := Int.fract (u + -(i / p : ℝ)) with hv
  have hv0 : v ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, u = v + i / p + z := ⟨⌊u + -(i / p : ℝ)⌋, by rw [hv, Int.fract]; ring⟩
  rw [P1311.spot_floor hu, P1311.spot_floor hv0]
  have h1 : u * p = v * p + ((i + z * p : ℤ) : ℝ) := by rw [hz]; push_cast; field_simp; ring
  have h2 : (⌊u * p⌋₊ : ℤ) = ⌊v * p⌋₊ + (i + z * p) := by
    rw [Int.natCast_floor_eq_floor (mul_nonneg hu.1 hp'.le), Int.natCast_floor_eq_floor (mul_nonneg hv0.1 hp'.le), h1, Int.floor_add_intCast]
  have h3 : ⌊u * p⌋₊ < p := (Nat.floor_lt (mul_nonneg hu.1 hp'.le)).2 (by nlinarith [hu.2])
  have h4 : ((⌊u * p⌋₊ : ℕ) : ℤ) % p = ((i + ⌊v * p⌋₊ : ℕ) : ℤ) % p := by
    rw [h2]; push_cast
    rw [show (⌊v * p⌋₊ : ℤ) + (i + z * p) = (i + ⌊v * p⌋₊) + z * p by ring, Int.add_mul_emod_self_right]
  have h5 : ⌊u * p⌋₊ % p = (i + ⌊v * p⌋₊) % p := by exact_mod_cast h4
  rw [← h5, Nat.mod_eq_of_lt h3]

/-- Two readings of one tape: φ keeps the law, and carries the one event and the one reading to the other. -/
theorem map_turn {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {φ : X → X} (hφ : MeasurePreserving φ μ μ) {A B : Set X}
    (hB : MeasurableSet B) {F G : X → Y} (hG : Measurable G) (hAB : ∀ᵐ s ∂μ, s ∈ A ↔ φ s ∈ B) (hFG : ∀ᵐ s ∂μ, s ∈ A → F s = G (φ s)) :
    (μ.restrict A).map F = (μ.restrict B).map G := by
  have h1 : μ.restrict A = μ.restrict (φ ⁻¹' B) := Measure.restrict_congr_set (by filter_upwards [hAB] with s h using propext h)
  have h2 : (μ.restrict (φ ⁻¹' B)).map φ = μ.restrict B := (hφ.restrict_preimage hB).map_eq
  rw [← h2, Measure.map_map hG hφ.measurable, ← h1]
  refine Measure.map_congr ?_
  have h3 : ∀ᵐ s ∂μ.restrict (φ ⁻¹' B), s ∈ φ ⁻¹' B := ae_restrict_mem (hφ.measurable hB)
  rw [← h1] at h3
  filter_upwards [h3, ae_restrict_of_ae hAB, ae_restrict_of_ae hFG] with s a b c using c (b.2 a)
end CriticalFK.P1999
