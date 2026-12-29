import CriticalFK.P1930Reads
import CriticalFK.P1491Plan
import CriticalFK.P580Words

/-! P2013: the whole numbers of a tested sample which its inner exploration, drawn as a main exploration, needs. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2013
open I01 S03 P579 P1491 P1930

/-- Cuts, small oscillation up to the first cut, one dip on each side before the second one, positive width, and the place `δ` of the label
relative to the source. -/
structure Nums (e : PassageCase) (r P : ℝ) (S : SegmentTrace) (o : ℕ) : Prop where
  cut : helperInner e r ≤ helperOuterCut e r
  long : helperOuterCut e r ≤ S.steps.length
  osc : ∀ i ≤ helperInner e r, ∀ a, |(S.path i a : ℝ)| < (e.regime.v : ℝ)/5*P
  dip : ∀ a, ∃ i ≤ helperOuterCut e r, (S.path i a : ℝ) < -9*(e.regime.D : ℝ)*P
  wide : ∀ u ≤ helperOuterCut e r, (e.regime.separation : ℝ)*P < (S.perimeter : ℝ) - 1 + S.path u 0 + S.path u 1
  off : ∃ δ : ℤ, |(δ : ℝ)| < (e.regime.v : ℝ)/10*P ∧ ((o : ℤ) = δ ∨ (o : ℤ) = δ + S.perimeter)

theorem source_lt {e : PassageCase} {r : ℝ} {y : TargetedSample} {q : Charge} (h : (targetedView e r y).charge = some q) :
    y.source < (y.offspring e r).1 := by
  unfold targetedView at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, -, E, -, h⟩ := h
  split_ifs at h with h0
  exact not_le.1 h0

theorem nums_of {e : PassageCase} (he : e.regime.Valid) (hh : e.hasHelper = true) {r P : ℝ} {y w : TargetedSample}
    (ht : Tested e r P y) (hc : IsCore e r y w) (hv : 1 ≤ (e.regime.v : ℝ)*P) : Nums e r P w.trace (coreSlot e r y) := by
  obtain ⟨hy, hR⟩ := ht
  obtain ⟨q, h⟩ := raw_of he hh hy
  have hs := source_lt h.charge
  obtain ⟨v0, vD, -, Ds, -⟩ := reals he
  have hP := h.hP
  have hS : w.trace = q.run.trace := by
    obtain ⟨x, E, -, hE, -, rfl⟩ := charge_read h.charge
    obtain ⟨E', hE', h1, h2, h3⟩ := hc
    obtain rfl := Option.some.inj (hE.symm.trans hE')
    unfold TargetedSample.trace
    rw [h1, h2, h3]
  have hp : w.trace.perimeter = (y.offspring e r).1 := by
    obtain ⟨x, E, -, -, -, rfl⟩ := charge_read h.charge
    rw [hS]; rfl
  have hcut := (cuts_le he h.hr).2.2
  have wide : ∀ u ≤ helperOuterCut e r, (e.regime.separation : ℝ)*P < (w.trace.perimeter : ℝ) - 1 + w.trace.path u 0 + w.trace.path u 1 := by
    intro u hu
    have h1 := h.helperWidth he u hu
    rw [← hS] at h1
    unfold SegmentTrace.height SegmentTrace.floor at h1
    push_cast at h1
    have h2 : (0:ℝ) ≤ recordBound e P := Nat.cast_nonneg _
    linarith
  refine ⟨hcut, hS ▸ h.long he, fun i hi a => hS ▸ h.helper he i a hi, fun a => ?_, wide, ?_⟩
  · obtain ⟨a1, a2, -⟩ := anchor_bounds h he hh hv hR a
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h2⟩ := hR
    rw [ite_eq_left hh] at h2
    obtain ⟨B, hB, -, hl, -, h2⟩ := h2
    obtain ⟨-, i, hi, h3⟩ := h2 a
    have hB' : B = q.run.trace.block (helperInner e r) (helperOuterCut e r - helperInner e r) (helperInner e r) := by
      simp only [passageRecord, hh, ite_true, h.charge, Option.map_some] at hB
      exact (Option.some.inj hB).symm
    rw [hl] at hi
    rw [a1, hB', P580.movesSum_take q.run.trace hi] at h3
    refine ⟨helperInner e r + i, by omega, ?_⟩
    rw [hS]
    push_cast at h3 ⊢
    have h5 : (seamNear e P : ℝ) < (e.regime.v : ℝ)*P + 1 := Nat.ceil_lt_add_one (by linarith)
    have h6 := mul_lt_mul_of_pos_right vD hP
    have h7 : 0 < (e.regime.v : ℝ)/10*P := by positivity
    linarith
  · have hx := slot_lt h.charge (h.intact he)
    have ho := offset_mod h.charge hs hx
    have hb := h.shift he
    refine ⟨q.offset, hb, ?_⟩
    have w0 := wide 0 (Nat.zero_le _)
    have e0 : ∀ a, w.trace.path (0:ℕ) a = 0 := fun a => by simp [SegmentTrace.path]
    rw [e0, e0] at w0
    have hsep : (e.regime.v : ℝ)/10*P ≤ (e.regime.separation : ℝ)*P := mul_le_mul_of_nonneg_right (by linarith) hP.le
    have h1 : |(q.offset : ℝ)| < w.trace.perimeter := by push_cast at w0; linarith
    have h2 : |q.offset| < (w.trace.perimeter : ℤ) := by exact_mod_cast h1
    have hsl : (y.trace.apertureSlot (y.aperture e r).step (y.trace.label y.base e.half.coordinate)).getD 0 = q.slot := by
      obtain ⟨x, E, h3, -, -, rfl⟩ := charge_read h.charge
      rw [h3]; rfl
    have h4 : coreSlot e r y = (q.slot + (w.trace.perimeter - y.source)) % w.trace.perimeter := by
      unfold coreSlot
      dsimp only
      rw [hsl, hp, Nat.mod_eq_of_lt (a := y.source) hs]
    have hpos : 0 < w.trace.perimeter := by omega
    have h5 : ((coreSlot e r y : ℕ) : ℤ) ≡ q.offset [ZMOD (w.trace.perimeter : ℤ)] := by
      rw [h4, hp]
      push_cast [Nat.cast_sub hs.le]
      refine (Int.mod_modEq _ _).trans (Int.ModEq.trans ?_ ho.symm)
      rw [show (q.slot : ℤ) + ((y.offspring e r).1 - y.source) = q.slot - y.source + (y.offspring e r).1 by ring]
      exact Int.add_modEq_right
    have h6 : coreSlot e r y < w.trace.perimeter := by rw [h4]; exact Nat.mod_lt _ hpos
    obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 h5)
    rw [abs_lt] at h2
    have hpz : (0:ℤ) < w.trace.perimeter := by exact_mod_cast hpos
    have k1 : -2 < k := by
      by_contra hcon
      have : (w.trace.perimeter : ℤ) * k ≤ w.trace.perimeter * (-2) := mul_le_mul_of_nonneg_left (by omega) hpz.le
      omega
    have k2 : k < 1 := by
      by_contra hcon
      have : (w.trace.perimeter : ℤ) * 1 ≤ w.trace.perimeter * k := mul_le_mul_of_nonneg_left (by omega) hpz.le
      omega
    obtain rfl | rfl : k = 0 ∨ k = -1 := by omega
    · left; omega
    · right; omega

/-- The distance from the label and the distance from the source. -/
theorem cyc_off {p o k : ℕ} {δ : ℤ} {κ : ℝ} (hk : k < p) (ho : o < p) (hδ : |(δ : ℝ)| ≤ κ) (h : (o : ℤ) = δ ∨ (o : ℤ) = δ + p) :
    |min (k : ℝ) (p - k) - cyc p o k| ≤ κ := by
  rw [cyc_eq hk, Nat.mod_eq_of_lt ho]
  have h1 : (k:ℝ) + 1 ≤ p := by exact_mod_cast hk
  have h2 : (o:ℝ) + 1 ≤ p := by exact_mod_cast ho
  have h3 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have h4 : (0:ℝ) ≤ o := Nat.cast_nonneg _
  have h5 := abs_le.1 hδ
  have h' : (o : ℝ) = δ ∨ (o : ℝ) = δ + p := by
    rcases h with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  rw [abs_le]
  rcases h' with h' | h' <;> rcases abs_cases ((k:ℝ) - o) with ⟨g1, b1⟩ | ⟨g1, b1⟩ <;> rw [g1, min_def, min_def] <;>
    split_ifs <;> constructor <;> linarith

end CriticalFK.P2013
