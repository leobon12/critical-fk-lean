import CriticalFK.P637Sobolev

/-! P637: the Sobolev condition is local on a finite open cover. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped Classical ENNReal NNReal ContDiff Manifold

namespace CriticalFK.P637

theorem sobolev_finite_cover {ι : Type} [Fintype ι] {U : Window}
    (V : ι → Window) (hVU : ∀ i, V i ≤ U)
    (hcover : points U ⊆ ⋃ i, points (V i))
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {h : Fld U}
    (hreg : ∀ i, NegSobolev s (restrictField (V i) h)) : NegSobolev s h := by
  intro K hKU hK
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) hK.isClosed
    (fun i => points (V i)) (fun i => (V i).isOpen) (fun z hz => hcover (hKU hz))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let χ : ContDiffBump (0 : ℂ) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  let u : ι → ℂ → ℝ := fun i z => f i z * χ z
  have hu : ∀ i, ContDiff ℝ ∞ (u i) := fun i =>
    ((f i).contMDiff.contDiff).mul χ.contDiff
  have huc : ∀ i, HasCompactSupport (u i) := fun _ => χ.hasCompactSupport.mul_left
  have hus : ∀ i, tsupport (u i) ⊆ points (V i) :=
    fun i => tsupport_mul_subset_left.trans (hf i)
  have hsum : ∀ z ∈ K, ∑ i, u i z = 1 := by
    intro z hz
    have hc : χ z = 1 := χ.one_of_mem_closedBall
      (show dist z 0 ≤ χ.rIn from (hR hz).le.trans (le_max_left _ _))
    simpa only [u, hc, mul_one, finsum_eq_sum_of_fintype] using f.sum_eq_one hz
  have hKi (i : ι) : IsCompact (K ∩ tsupport (u i)) :=
    hK.inter_right (isClosed_tsupport _)
  choose A hA hAb using fun i => hreg i (K ∩ tsupport (u i))
    (fun _ hz => hus i hz.2) (hKi i)
  have hmult (i : ι) : ∃ B : ℝ, 0 < B ∧ ∀ {v : ℂ → ℝ},
      ContDiff ℝ ∞ v → HasCompactSupport v →
      sobolevSq s (fun z => u i z * v z) ≤ B * sobolevSq s v := by
    obtain ⟨M, hM⟩ := (hu i).continuous.bounded_above_of_compact_support (huc i)
    obtain ⟨L, hL⟩ := InteractingSLE.Sobolev.exists_lipschitz_of_contDiff (hu i) (huc i)
    exact sobolev_mul_bound hs hs1 (hu i) hM hL
  choose B hB hBb using hmult
  have hAB : 0 ≤ ∑ i, A i * B i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hA i).le (hB i).le
  refine ⟨(Fintype.card ι : ℝ) * (∑ i, A i * B i) + 1, by positivity, fun φ hφ => ?_⟩
  let ψ : ∀ i, Test (V i) := fun i =>
    ⟨fun z => u i z * φ z, (hu i).mul φ.contDiff, φ.hasCompactSupport.mul_left,
      tsupport_mul_subset_left.trans (hus i)⟩
  let τ : ι → Test U := fun i =>
    ⟨fun z => u i z * φ z, (hu i).mul φ.contDiff, φ.hasCompactSupport.mul_left,
      tsupport_mul_subset_right.trans φ.tsupport_subset⟩
  have he (i : ι) : restrictField (V i) h (ψ i) = h (τ i) :=
    Lib.N21_2Fin.restrict_eval (hVU i) h (ψ i) (τ i) rfl
  have hb (i : ι) : (h (τ i)) ^ 2 ≤ A i * B i * sobolevSq s φ := by
    have hi := hAb i (ψ i) (fun z hz =>
      ⟨hφ (tsupport_mul_subset_right hz), tsupport_mul_subset_left hz⟩)
    rw [he i] at hi
    exact hi.trans (by
      change A i * sobolevSq s (fun z => u i z * φ z) ≤ _
      calc
        _ ≤ A i * (B i * sobolevSq s φ) :=
          mul_le_mul_of_nonneg_left (hBb i φ.contDiff φ.hasCompactSupport) (hA i).le
        _ = _ := by ring)
  have hsplit : φ = ∑ i, τ i := by
    ext z
    have hsum_eval (t : Finset ι) : (∑ i ∈ t, τ i) z = ∑ i ∈ t, τ i z := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hit ih => simp [Finset.sum_insert, hit, ih]
    rw [hsum_eval]
    change φ z = ∑ i, u i z * φ z
    rw [← Finset.sum_mul]
    by_cases hz : z ∈ tsupport φ
    · rw [hsum z (hφ hz), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hev : h φ = ∑ i, h (τ i) := by rw [hsplit, map_sum]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ι => (1 : ℝ)) (fun i => h (τ i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hc
  rw [hev]
  calc
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, (h (τ i)) ^ 2 := hc
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, A i * B i * sobolevSq s φ := by
      gcongr with i
      exact hb i
    _ = (Fintype.card ι : ℝ) * (∑ i, A i * B i) * sobolevSq s φ := by
      rw [← Finset.sum_mul, mul_assoc]
    _ ≤ _ := by
      have hn : 0 ≤ sobolevSq s φ := integral_nonneg fun _ => by positivity
      nlinarith

end CriticalFK.P637
