import CriticalFK.P933Plan
import CriticalFK.P474Late
import CriticalFK.P474MixtureInputs

/-! Convergent count clocks and their additive splice. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P981
open S05 S07 P230 P933

def window (d : MarkedD) (g : Geometry) (s t : ℝ≥0) (ε : ℝ) : Set ℕ :=
  {n | n ∈ posi d g ∧ rawT d g n ∈ Ioc s t ∧ size d g n ∈ Ioc ε (2 * ε)}

def counts (d : MarkedD) (g : Geometry) (s t : ℝ≥0) (ε : ℝ) : ℝ :=
  (window d g s t ε).ncard

theorem counts_eq (d : MarkedD) (g : Geometry) (t : ℝ≥0) (ε : ℝ) :
    counts d g 0 t ε = cnt (size d g) (born (posi d g) (rawT d g) t) ε := by
  unfold counts window cnt born
  congr 2
  ext n
  exact and_assoc.symm

theorem counts_raw (d : MarkedD) (g : Geometry) (t : ℝ≥0) (ε : ℝ) :
    counts d g 0 t ε = S05.positiveCount (rawCut 2 d g) 0 t ε := by
  rw [counts_eq, positiveCount_eq]

structure ClockControl (d : MarkedD) (g : Geometry) : Prop where
  limit : ∀ t, Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n *
    counts d g 0 t ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (quantumClock 2 d g t))
  finite : ∀ t, ∀ᶠ n : ℕ in atTop, (window d g 0 t ((1 / 2 : ℝ) ^ n)).Finite

theorem control_of (d : MarkedD) (g : Geometry)
    (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g)))) (hL : Late d g) :
    ClockControl d g := by
  have hk := P474.dyadicKey_of hM hI hL
  refine ⟨fun t => by simpa only [counts_eq] using hk t, ?_⟩
  intro t
  obtain ⟨k, hkpos, hkt⟩ := hL t
  obtain ⟨a, ch, _, _, _, hj, _⟩ := posi_jump hM hkpos
  have hp : 0 < quantumClock 2 d g (rawT d g k) := Real.toNNReal_pos.1 hj.1
  have hf := P474.finite_of_dyadic_tendsto hp (hk (rawT d g k))
  filter_upwards [hf] with n hn
  exact hn.subset fun j hj => ⟨⟨hj.1, hj.2.1.1, hj.2.1.2.trans hkt.le⟩, hj.2.2⟩

namespace ClockControl
variable {d : MarkedD} {g : Geometry} (H : ClockControl d g)
include H

theorem nonneg (t : ℝ≥0) : 0 ≤ quantumClock 2 d g t :=
  ge_of_tendsto (H.limit t) (Eventually.of_forall fun n => by
    unfold counts; positivity)

theorem mono : Monotone (quantumClock 2 d g) := by
  intro s t hst
  apply le_of_tendsto_of_tendsto (H.limit s) (H.limit t)
  filter_upwards [H.finite t] with n hn
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold counts
  exact_mod_cast ncard_le_ncard
    (show window d g 0 s _ ⊆ window d g 0 t _ from
      fun j hj => ⟨hj.1, ⟨hj.2.1.1, hj.2.1.2.trans hst⟩, hj.2.2⟩) hn

theorem elapsed {s t : ℝ≥0} (hst : s ≤ t) :
    Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n *
      counts d g s t ((1 / 2 : ℝ) ^ n)) atTop
      (𝓝 (quantumClock 2 d g t - quantumClock 2 d g s)) := by
  apply ((H.limit t).sub (H.limit s)).congr'
  filter_upwards [H.finite t] with n hn
  have hsub : window d g 0 s ((1 / 2 : ℝ) ^ n) ⊆ window d g 0 t _ :=
    fun j hj => ⟨hj.1, ⟨hj.2.1.1, hj.2.1.2.trans hst⟩, hj.2.2⟩
  have he : window d g s t ((1 / 2 : ℝ) ^ n) =
      window d g 0 t ((1 / 2 : ℝ) ^ n) \ window d g 0 s ((1 / 2 : ℝ) ^ n) := by
    ext j
    constructor
    · rintro ⟨hp, ⟨hs, ht⟩, hl⟩
      exact ⟨⟨hp, ⟨zero_le.trans_lt hs, ht⟩, hl⟩, fun h => hs.not_ge h.2.1.2⟩
    · rintro ⟨⟨hp, ⟨h0, ht⟩, hl⟩, hs⟩
      exact ⟨hp, ⟨lt_of_not_ge fun h => hs ⟨hp, ⟨h0, h⟩, hl⟩, ht⟩, hl⟩
  unfold counts
  rw [he, ncard_sdiff hsub (hn.subset hsub), Nat.cast_sub (ncard_le_ncard hsub hn)]
  ring

end ClockControl

theorem clock_of_limit {d : MarkedD} {g : Geometry} {t : ℝ≥0} {v : ℝ}
    (hv : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n *
      counts d g 0 t ((1 / 2 : ℝ) ^ n)) atTop (𝓝 v)) :
    quantumClock 2 d g t = v := by
  rw [clock_eq]
  exact P474.recov_eq_dyadic (by simpa only [counts_eq] using hv)

theorem forkClocks_of_counts {z : Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t)
    (H : ClockControl (redirectDisk z a u w) (redirectGeometry z c a u w))
    (hstart : quantumClock 2 (redirectDisk z a u w) (redirectGeometry z c a u w)
      D.start = t)
    (hcount : ∀ s ε, counts (redirectDisk z a u w) (redirectGeometry z c a u w)
      D.start (D.start + s) ε =
      counts (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch)
        0 (D.rate * s) ε) : ForkClocks D := by
  have htail (s : ℝ≥0) : quantumClock 2 (redirectDisk z a u w)
      (redirectGeometry z c a u w) (D.start + s) = (t : ℝ) +
      quantumClock 2 (childDisk c a u w t D.ch)
        (childGeometry c a u w t D.ch) (D.rate * s) := by
    have hl := H.elapsed (show D.start ≤ D.start + s by simp)
    simp only [hcount, hstart] at hl
    have he := clock_of_limit hl
    linarith
  refine ⟨?_, ?_, htail⟩
  · intro s
    have hl := H.elapsed (show D.start ≤ D.start + s / D.rate by simp)
    simp only [hcount, mul_div_cancel₀ _ D.rate_pos.ne'] at hl
    have he := clock_of_limit hl
    rw [he]
    exact sub_nonneg.2 (H.mono (by simp))
  · intro s hs
    exact (H.mono hs).trans_eq hstart

end CriticalFK.P981
