import CriticalFK.P914Code
import CriticalFK.P914Cells
import CriticalFK.P658Contracts
import CriticalFK.P492Probability

/-! P914: fixed thresholds for the resolution. The good set asks the resolution of countably many inputs only,
so it is an event up to null sets; the transfer lemma gives it back for all inputs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P914
open S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- Resolution at one sample, monotone in the depth, the tolerance and the perimeter. -/
theorem full_of_resolves {z : Z} (hn : Nested Φ z) (h : P658.ResolvesAt Φ z) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∃ δ > 0, ∃ N : ℕ, ∀ D' ≥ D, ∀ δ', 0 < δ' → δ' ≤ δ → ∀ x : FanInput, N ≤ x.1.1 →
      FanNear Φ none D' δ' x z → FanFull Φ d ε x z := by
  obtain ⟨D, -, δ, hδ, N, hN⟩ := h d ε hε
  refine ⟨D, δ, hδ, N, ?_⟩
  rintro D' hD δ' h0 hle ⟨B, u⟩ hx ⟨F, hF, h1, h2⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / δ')
  obtain ⟨g1, g2, g3⟩ := hN (B, u) hx F hF
    (P492.spatialNear_mono hle (spatialNear_family (hn D D' hD δ') h1))
    (callersNear_transfer h0 le_rfl (by simpa using hle) hM hD (agree_self F.cap u none D M) h2)
  exact ⟨F, hF, g1, g2, g3⟩

/-- The good set of a countable family of inputs. -/
def Good (Φ : FanSpace T Z) (S : Set FanInput) (d D N : ℕ) (ε δ : ℝ) : Set Z :=
  {z | ∀ x ∈ S, N ≤ x.1.1 → FanNear Φ none D δ x z → FanFull Φ d ε x z}

theorem good_null (hmeas : FanMeasurable) (hΦ : IsFan Φ) {S : Set FanInput} (hS : S.Countable) (d D N : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : NullMeasurableSet (Good Φ S d D N ε δ) Φ.law := by
  have e : Good Φ S d D N ε δ = ⋂ x ∈ S, {z | N ≤ x.1.1 → FanNear Φ none D δ x z → FanFull Φ d ε x z} := by
    ext z; simp [Good]
  rw [e]
  refine NullMeasurableSet.biInter hS fun x _ => ?_
  by_cases hx : N ≤ x.1.1
  · have e' : {z | N ≤ x.1.1 → FanNear Φ none D δ x z → FanFull Φ d ε x z} =
        {z | FanNear Φ none D δ x z}ᶜ ∪ {z | FanFull Φ d ε x z} := by
      ext z; simp [hx, imp_iff_not_or]
    rw [e']
    exact (hmeas Ω Z T Φ hΦ none D δ hδ x).1.compl.union (hmeas Ω Z T Φ hΦ none d ε hε x).2
  · have e' : {z | N ≤ x.1.1 → FanNear Φ none D δ x z → FanFull Φ d ε x z} = univ := by
      ext z; simp [hx]
    rw [e']
    exact MeasurableSet.univ.nullMeasurableSet

/-- The tolerances: positive, to zero, at most `ε / 4`. -/
def tol (ε : ℝ) (n : ℕ) : ℝ := ε / 4 / ((n : ℝ) + 1)

theorem tol_pos {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 0 < tol ε n := by unfold tol; positivity
theorem tol_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) : tol ε n ≤ ε / 4 :=
  div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
theorem tol_tendsto (ε : ℝ) : Tendsto (tol ε) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem uniform_of (hmeas : FanMeasurable) (hΦ : IsFan Φ) (hres : ∀ᵐ z ∂Φ.law, P658.ResolvesAt Φ z)
    (d : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ D : ℕ, d ≤ D ∧ ∃ δ > 0, δ ≤ ε / 2 ∧ ∃ N : ℕ, ∃ G : Set Z,
      MeasurableSet G ∧ Φ.law Gᶜ ≤ ENNReal.ofReal η ∧
      ∀ z ∈ G, ∀ x : FanInput, N ≤ x.1.1 → FanNear Φ none D δ x z → FanFull Φ d ε x z := by
  have := hΦ.2.2.2.1
  have hM : ∀ n, ∃ M : ℕ, 1 / tol ε n ≤ M ∧ 1 / (ε / 2) ≤ M := fun n => by
    obtain ⟨M, hM⟩ := exists_nat_ge (max (1 / tol ε n) (1 / (ε / 2)))
    exact ⟨M, (le_max_left _ _).trans hM, (le_max_right _ _).trans hM⟩
  choose M hM1 hM2 using hM
  choose S hS hrep using fun n => exists_representatives none (d + n) (M n) (tol_pos hε n)
  have hnull := fun n => good_null hmeas hΦ (hS n) d (d + n) n (half_pos hε)
    (mul_pos two_pos (tol_pos hε n))
  have hev : ∀ᵐ z ∂Φ.law, ∀ᶠ n in atTop, z ∈ Good Φ (S n) d (d + n) n (ε / 2) (2 * tol ε n) := by
    filter_upwards [hres, nested_ae hΦ] with z hz hn
    obtain ⟨D, δ, hδ, N, h⟩ := full_of_resolves hn hz d (half_pos hε)
    have ht : Tendsto (fun n => 2 * tol ε n) atTop (𝓝 0) := by simpa using (tol_tendsto ε).const_mul 2
    filter_upwards [ht.eventually_lt_const hδ, eventually_ge_atTop D, eventually_ge_atTop N] with n h1 h2 h3
    exact fun x _ hx hnear => h (d + n) (by omega) _ (mul_pos two_pos (tol_pos hε n)) h1.le x (h3.trans hx) hnear
  obtain ⟨n, hn⟩ := ((P492.measure_bad_tendsto hnull hev).eventually_lt_const (ENNReal.ofReal_pos.2 hη)).exists
  obtain ⟨G, hG, hGm, hGe⟩ := (hnull n).exists_measurable_subset_ae_eq
  refine ⟨d + n, by omega, tol ε n, tol_pos hε n, (tol_le hε n).trans (by linarith), n, G, hGm, ?_, ?_⟩
  · rw [measure_congr hGe.compl]
    exact hn.le
  · rintro z hz ⟨B, u⟩ hx hnear
    obtain ⟨u', hu, hag⟩ := hrep n B u
    have h1 : FanNear Φ none (d + n) (2 * tol ε n) (B, u') z :=
      fanNear_transfer (tol_pos hε n) (tol_pos hε n).le (by linarith) (hM1 n) hag hnear
    have h2 := hG hz (B, u') hu hx h1
    refine fanFull_transfer (half_pos hε) (tol_pos hε n).le (by linarith [tol_le hε n]) (hM2 n) (fun J hJ => ?_) h2
    exact fun a ha hl => (hag J hJ).symm a (ha.trans (Nat.le_add_right d n)) hl

/-- The contract `UniformResolution` of P658, from the two inputs of the piece. -/
theorem uniformResolution_of (hmeas : FanMeasurable) (hres : P658.Resolution) : P658.UniformResolution :=
  fun Ω Z _ _ _ _ T Φ hΦ hs hall d _ _ hε hη =>
    uniform_of hmeas hΦ (hres Ω Z T Φ hΦ hs hall) d hε hη

#print axioms uniformResolution_of
end CriticalFK.P914
