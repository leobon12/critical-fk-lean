import LQGMetric.Papers.DGo.CouplingTail

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open LQGMetric SupTail DZZ DGo

namespace CriticalFK.P05

/-- A union bound retaining the cross term in the Gaussian exponent. -/
theorem square_tail [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℂ → Ω → ℝ} (hX : IsGaussianProcess X P)
    (h0 : ∀ z, ∫ ω, X z ω ∂P = 0)
    {r A V u : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hA : 0 < A) (hV : 0 < V) (hu : 0 ≤ u)
    (hc : ∀ ω, ContinuousOn (fun z => X z ω) (ferniqueBox 0 1))
    (hv : ∀ z ∈ ferniqueBox 0 1, Var[X z; P] ≤ V)
    (hi : ∀ z ∈ ferniqueBox 0 1, ∀ w ∈ ferniqueBox 0 1, ‖z - w‖ ≤ r →
      ∫ ω, (X w ω - X z ω) ^ 2 ∂P ≤ A * ‖z - w‖ / r) :
    P.real {ω | ∃ z ∈ ferniqueBox 0 1,
      ferniqueCF * Real.sqrt A + u < X z ω} ≤
        9 * r⁻¹ ^ 2 * Real.exp (-u ^ 2 / (2 * V)) := by
  let m : ℕ := ⌈2 / r⌉₊
  have hm : 0 < m := Nat.ceil_pos.2 (by positivity)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let : NeZero m := ⟨hm.ne'⟩
  let I := Fin m × Fin m
  let y : I → ℂ := fun ij => 0 + ⟨ij.1 * (1 / m), ij.2 * (1 / m)⟩
  have hs : 0 < (1 : ℝ) / m := by positivity
  have hsmall : 2 * ((1 : ℝ) / m) ≤ r := by
    have h := Nat.le_ceil (2 / r)
    change 2 / r ≤ (m : ℝ) at h
    rw [div_le_iff₀ hr] at h
    rw [← mul_div_assoc, div_le_iff₀ hmR]
    nlinarith
  have hsub : ∀ i : I, ferniqueBox (y i) (1 / m) ⊆ ferniqueBox 0 1 :=
    fun i => subBox_subset one_pos i.1 i.2
  let E : I → Set Ω := fun i => {ω | ferniqueCF * Real.sqrt A + u ≤
    ⨆ z : ferniqueBox (y i) (1 / m), X z ω}
  have hcover : {ω | ∃ z ∈ ferniqueBox 0 1,
      ferniqueCF * Real.sqrt A + u < X z ω} ⊆ ⋃ i, E i := by
    rintro ω ⟨z, hz, hlt⟩
    obtain ⟨k, l, hkl⟩ := exists_mem_subBox one_pos hm hz
    refine mem_iUnion.2 ⟨(k, l), hlt.le.trans ?_⟩
    have hbdd : BddAbove (range fun w : ferniqueBox (y (k, l)) (1 / m) => X w ω) := by
      obtain ⟨M, hM⟩ := (isCompact_ferniqueBox (y (k, l)) (1 / m)).bddAbove_image
        ((hc ω).mono (hsub (k, l)))
      exact ⟨M, by rintro _ ⟨w, rfl⟩; exact hM ⟨w, w.2, rfl⟩⟩
    exact le_ciSup hbdd ⟨z, hkl⟩
  have htail : ∀ i, P.real (E i) ≤ Real.exp (-u ^ 2 / (2 * V)) := by
    intro i
    have hinc : ∀ z ∈ ferniqueBox (y i) (1 / m),
        ∀ w ∈ ferniqueBox (y i) (1 / m),
        ∫ ω, (X w ω - X z ω) ^ 2 ∂P ≤ (A / (1 / m)) * ‖z - w‖ := by
      intro z hz w hw
      have hd := (norm_sub_le_of_mem_ferniqueBox hz hw).trans hsmall
      calc
        _ ≤ A * ‖z - w‖ / r := hi z (hsub i hz) w (hsub i hw) hd
        _ ≤ A * ‖z - w‖ / (1 / m) :=
          div_le_div_of_nonneg_left (by positivity) hs (by linarith)
        _ = _ := by ring
    have h := box_sup_tail hX h0 hs (div_pos hA hs) (fun ω => (hc ω).mono (hsub i))
      hinc (σ := Real.sqrt V)
      (fun z hz => (hv z (hsub i hz)).trans_eq (Real.sq_sqrt hV.le).symm) hu
    simpa only [div_mul_cancel₀ A hs.ne', Real.sq_sqrt hV.le, E] using h
  have hmle : (m : ℝ) ≤ 3 * r⁻¹ := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) / r)).le
    change (m : ℝ) ≤ 2 / r + 1 at h
    have hrinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
    rw [div_eq_mul_inv] at h
    linarith
  calc
    _ ≤ ∑ i : I, P.real (E i) :=
      (measureReal_mono hcover).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _i : I, Real.exp (-u ^ 2 / (2 * V)) := Finset.sum_le_sum fun i _ => htail i
    _ = (m : ℝ) ^ 2 * Real.exp (-u ^ 2 / (2 * V)) := by
      simp [I, Fintype.card_prod, sq]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [sq_nonneg ((m : ℝ) - 3 * r⁻¹)]

end CriticalFK.P05
