import CriticalFK.P348Assem

/-! P348: the probabilities of the rare events of the big disk, added up over all codes and cells. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348.Fix
open MoT.S03S2 S10 S15
variable {g : ShellGeometry} {U : Window} {V : Type*} [MeasurableSpace V] {cat : S14.AtomCatalogue (LocalPair U) ℕ}
  {draw : ℤ → ℕ → LocalPair U → ℝ → V} {R α Rl : ℝ} (F : Fix g U cat draw R α Rl)

theorem eT : (F.e.T : ℝ) = Real.log F.M := by rw [F.e.T_eq, F.hm]

theorem T1 : 1 ≤ Real.log F.M := by
  have h := F.e.hm; rw [F.hm] at h
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem powM (j : ℕ) : ((F.M : ℝ) ^ j) ^ 2 = Real.exp (2 * (Real.log F.M * j)) := by
  have h0 : (0 : ℝ) < F.M := by exact_mod_cast (by have := F.hM2; omega : 0 < F.M)
  rw [show 2 * (Real.log F.M * j) = ((j * 2 : ℕ) : ℝ) * Real.log F.M by push_cast; ring, Real.exp_nat_mul, Real.exp_log h0, pow_mul]

/-- The size of the bad events of a cell. -/
def etaF (N r : ℕ) (b ζ A S : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(S * (F.P N r).u0))) * F.M₀ (3 * S) ^ 2 +
  ENNReal.ofReal (Real.exp (5 / 2 * b - S * (F.P N r).u0)) * ((1 + Cl.cc F.M' ((2 + 0) * 8)) * F.M₀ (3 * (2 + S + (2 + 0) * 8)) ^ 2) +
  ENNReal.ofReal (Real.exp (5 / 2 * b - A * (b / 4))) * ((1 + Cl.cc F.M' ((2 + A) * 8)) * F.M₀ (3 * (2 + 0 + (2 + A) * 8)) ^ 2) +
  ENNReal.ofReal (Real.exp (3 * b - ((F.P N r).κ * (F.P N r).w * (ζ - 1) - (F.P N r).n)) * (4 + (F.P N r).E + (F.P N r).c + (F.P N r).u0)) *
    F.M₀ (3 * (3 + (F.P N r).θ)) ^ 2

theorem badn_le {N r : ℕ} {G : Finset ℤ} {E : ℤ → Set V} (hE : ∀ i, MeasurableSet (E i))
    (hG : ∀ i ∈ G, (ShellTests.mk cat draw E).prototypeFailure R i ≤ ENNReal.ofReal F.q₀) (hu : 0 ≤ (F.P N r).u0) {b ζ A S : ℝ}
    (hA : 0 ≤ A) (hS : 0 ≤ S) (k : ℕ) (n : ℤ × ℤ) :
    omLaw F.Rb (F.badn N r G E b ζ k n) ≤ ENNReal.ofReal (Real.exp (-(2 * (Real.log F.M * k)))) * ((k + 1 + 1 : ℕ) * F.etaF N r b ζ A S) := by
  by_cases hz : ‖rep g.gridMesh F.M k n‖ + F.e.ϱ ≤ F.Rb
  · have hsub : F.badn N r G E b ζ k n ⊆ (F.cl _ hz).Bad (F.ch N r G E (rep g.gridMesh F.M k n)) k b ζ := fun s hs => hs.2
    refine (measure_mono hsub).trans (((F.cl _ hz).bad_le (F.ok N r hE hG _) hu k (b := b) (ζ := ζ) hA hS).trans (le_of_eq ?_))
    rw [F.eT, mul_assoc]; rfl
  · have : F.badn N r G E b ζ k n = ∅ := by ext s; simp only [badn, mem_setOf_eq, mem_empty_iff_false, iff_false]; exact fun ⟨h, _⟩ => hz h
    rw [this, measure_empty]; exact zero_le

/-- The number of codes per unit of scale. -/
def Cg (_ : Fix g U cat draw R α Rl) : ℝ := (4 * (Rl + 2 * g.gridMesh) / g.gridMesh + 5) ^ 2

theorem sum_cells {N r : ℕ} {G : Finset ℤ} {E : ℤ → Set V} (hE : ∀ i, MeasurableSet (E i))
    (hG : ∀ i ∈ G, (ShellTests.mk cat draw E).prototypeFailure R i ≤ ENNReal.ofReal F.q₀) (hu : 0 ≤ (F.P N r).u0) {b ζ A S : ℝ}
    (hA : 0 ≤ A) (hS : 0 ≤ S) (J : ℕ) :
    omLaw F.Rb (⋃ k ∈ Finset.range (J + 1), ⋃ n ∈ F.cells k, F.badn N r G E b ζ k n) ≤
      ((J + 1) * (J + 2) : ℕ) * (ENNReal.ofReal F.Cg * F.etaF N r b ζ A S) := by
  have hμ := F.mesh.1
  have hRl := F.hRl
  have h1 : ∀ k ∈ Finset.range (J + 1), omLaw F.Rb (⋃ n ∈ F.cells k, F.badn N r G E b ζ k n) ≤
      (J + 2 : ℕ) * (ENNReal.ofReal F.Cg * F.etaF N r b ζ A S) := fun k hk => by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun n _ => F.badn_le hE hG hu hA hS k n).trans ?_)
    rw [nsmul_eq_mul]
    set η := F.etaF N r b ζ A S
    have h2 : ((F.cells k).card : ℝ) * Real.exp (-(2 * (Real.log F.M * k))) ≤ F.Cg := by
      have h3 : ((F.cells k).card : ℝ) ≤ F.Cg * Real.exp (2 * (Real.log F.M * k)) := by
        rw [← F.powM]
        refine (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans ((card_box hμ F.hM2 hRl k).trans ?_)
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        unfold Cg
        gcongr; linarith
      calc _ ≤ F.Cg * Real.exp (2 * (Real.log F.M * k)) * Real.exp (-(2 * (Real.log F.M * k))) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = F.Cg := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h4 : ((F.cells k).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * (Real.log F.M * k)))) ≤ ENNReal.ofReal F.Cg := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h2
    have h5 : ((k + 1 + 1 : ℕ) : ℝ≥0∞) ≤ (J + 2 : ℕ) := by
      have := Finset.mem_range.1 hk; exact_mod_cast (by omega : k + 1 + 1 ≤ J + 2)
    calc _ = ((F.cells k).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * (Real.log F.M * k)))) * ((k + 1 + 1 : ℕ) * η) := by ring
      _ ≤ ENNReal.ofReal F.Cg * ((J + 2 : ℕ) * η) := mul_le_mul' h4 (mul_le_mul' h5 le_rfl)
      _ = _ := by ring
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_))
  rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The places of codes lie well inside the big disk. -/
theorem lat_in {j : ℕ} {n : ℤ × ℤ} (hn : n ∈ box F.R' g.gridMesh F.M j) : ‖lat g.gridMesh F.M j n‖ + F.e.Ro < F.Rb := by
  have hμ := F.mesh.1
  have hr := rr_pos F.hM2 j
  have hr1 : rr F.M j ≤ 1 := by rw [← rr_zero F.M]; exact rr_anti F.hM2 (Nat.zero_le j)
  have hRl := F.hRl
  have hMp : (0 : ℝ) < (F.M : ℝ) ^ j := by
    have : (0 : ℝ) < F.M := by exact_mod_cast (by have := F.hM2; omega : 0 < F.M)
    positivity
  have hrM : rr F.M j * (F.M : ℝ) ^ j = 1 := inv_mul_cancel₀ hMp.ne'
  unfold box at hn
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hn
  have h0 : 0 ≤ 2 * F.R' / g.gridMesh * (F.M : ℝ) ^ j := by have : 0 ≤ F.R' := by unfold R'; linarith
                                                            positivity
  have h3 := (Nat.ceil_lt_add_one h0).le
  have key : ∀ a : ℤ, -((⌈2 * F.R' / g.gridMesh * (F.M : ℝ) ^ j⌉₊ : ℤ) + 1) ≤ a → a ≤ ⌈2 * F.R' / g.gridMesh * (F.M : ℝ) ^ j⌉₊ + 1 →
      |g.gridMesh * rr F.M j * a| ≤ 2 * F.R' + 2 * g.gridMesh := fun a h1 h2 => by
    have h4 : |(a : ℝ)| ≤ 2 * F.R' / g.gridMesh * (F.M : ℝ) ^ j + 2 := by
      have h5 : (-((⌈2 * F.R' / g.gridMesh * (F.M : ℝ) ^ j⌉₊ : ℝ) + 1)) ≤ a := by exact_mod_cast h1
      have h6 : (a : ℝ) ≤ ⌈2 * F.R' / g.gridMesh * (F.M : ℝ) ^ j⌉₊ + 1 := by exact_mod_cast h2
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (mul_pos hμ hr)]
    calc _ ≤ g.gridMesh * rr F.M j * (2 * F.R' / g.gridMesh * (F.M : ℝ) ^ j + 2) := mul_le_mul_of_nonneg_left h4 (mul_pos hμ hr).le
      _ = 2 * F.R' * (rr F.M j * (F.M : ℝ) ^ j) + 2 * g.gridMesh * rr F.M j := by field_simp
      _ ≤ _ := by rw [hrM]; nlinarith
  have h7 : ‖lat g.gridMesh F.M j n‖ ≤ 4 * F.R' + 4 * g.gridMesh := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [lat_re, lat_im]
    linarith [key _ hn.1.1 hn.1.2, key _ hn.2.1 hn.2.2]
  have h8 := F.hRb; have h9 := F.e.hBϱ; have h10 := F.e.hB
  unfold R' at h7
  linarith

/-- The bound of the logarithm of the ratio of the radii. -/
def C1 : ℝ := max (Real.log F.Rb - Real.log F.e.Ro) 0

theorem card_box' (j : ℕ) : ((box F.R' g.gridMesh F.M j).card : ℝ) ≤ F.Cg * Real.exp (2 * (Real.log F.M * j)) := by
  have := F.mesh.1; have := F.hRl
  rw [← F.powM]; exact card_box F.mesh.1 F.hM2 (by unfold R'; linarith) j

theorem hRb0 : 0 < F.Rb := by have := F.hRb; have := F.hRl; have := F.mesh.1; have := F.e.hϱ; linarith

/-- A bound per code of one generation. -/
theorem union_box (j : ℕ) {p : ℤ × ℤ → Fld (Dk F.Rb) → Prop} {y : ℝ} (hy : 0 ≤ y)
    (h : ∀ n ∈ box F.R' g.gridMesh F.M j, S01.diskLaw 0 F.Rb {k | p n k} ≤ ENNReal.ofReal y) :
    omLaw F.Rb {s | ∃ n ∈ box F.R' g.gridMesh F.M j, p n s.1.1} ≤ ENNReal.ofReal (F.Cg * Real.exp (2 * (Real.log F.M * j)) * y) := by
  have hP := P53.disk_probability 0 F.hRb0
  have h1 : ∀ n ∈ box F.R' g.gridMesh F.M j, omLaw F.Rb {s | p n s.1.1} ≤ ENNReal.ofReal y := fun n hn => by
    have mp : MeasurePreserving (fun s : Om F.Rb => s.1.1) (omLaw F.Rb) (S01.diskLaw 0 F.Rb) := measurePreserving_fst.comp measurePreserving_fst
    refine le_trans ?_ (h n hn)
    have := Measure.le_map_apply (μ := omLaw F.Rb) mp.measurable.aemeasurable {k | p n k}
    rw [mp.map_eq] at this; exact this
  have e : {s : Om F.Rb | ∃ n ∈ box F.R' g.gridMesh F.M j, p n s.1.1} = ⋃ n ∈ box F.R' g.gridMesh F.M j, {s | p n s.1.1} := by ext s; simp
  rw [e]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (F.card_box' j) hy)

theorem low_le {J : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hJ : 0 < J) (h1 : F.C1 ≤ Real.log F.M * J) (h2 : 5 / 4 * b ≤ Real.log F.M * J) :
    omLaw F.Rb (F.low J b) ≤ ENNReal.ofReal (F.Cg * (√2 / √(Real.log F.M * J) * Real.exp (5 / 2 * b + 2 * F.C1))) := by
  have h := F.union_box J (p := fun n k => -(quantumCircle k (lat g.gridMesh F.M J n) (rr F.M J * F.e.Ro) + 2 * Real.log (rr F.M J)) < 5 / 4 * b)
    (y := √2 / √(Real.log F.M * J) * Real.exp (-(2 * (Real.log F.M * J)) + 2 * (5 / 4 * b) + 2 * F.C1)) (by positivity)
    fun n hn => low_one F.e.hRo F.hM2 (F.lat_in hn) (by positivity) (le_max_left _ _) (le_max_right _ _) h1 h2 hJ
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have e1 : Real.exp (-(2 * (Real.log F.M * J)) + 2 * (5 / 4 * b) + 2 * F.C1) =
      Real.exp (-(2 * (Real.log F.M * J))) * Real.exp (5 / 2 * b + 2 * F.C1) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (2 * (Real.log F.M * J)) * Real.exp (-(2 * (Real.log F.M * J))) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [e1]
  calc _ = F.Cg * (√2 / √(Real.log F.M * J) * Real.exp (5 / 2 * b + 2 * F.C1)) * (Real.exp (2 * (Real.log F.M * J)) * Real.exp (-(2 * (Real.log F.M * J)))) := by ring
    _ = _ := by rw [e2, mul_one]

theorem high_le {N : ℕ} {a y : ℝ} (ha1 : a ≤ 1) :
    omLaw F.Rb (F.high (Real.exp (-a * N)) y) ≤ ENNReal.ofReal (N * (F.Cg * Real.exp (F.C1 / 2 + 9 / 2 * (a * N) - y))) := by
  have hT := F.T1
  have hCg : 0 ≤ F.Cg := sq_nonneg _
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hj : ∀ j, Real.exp (-a * N) < rr F.M j → Real.log F.M * j < a * N := fun j h => by
    have h0 := Real.log_lt_log (Real.exp_pos _) h
    rw [Real.log_exp, log_rr] at h0; linarith
  have e : F.high (Real.exp (-a * N)) y ⊆ ⋃ j ∈ (Finset.range N).filter fun j : ℕ => Real.log F.M * j < a * N,
      {s | ∃ n ∈ box F.R' g.gridMesh F.M j, y ≤ -(quantumCircle s.1.1 (lat g.gridMesh F.M j n) (rr F.M j * F.e.Ro) + 2 * Real.log (rr F.M j))} := by
    rintro s ⟨j, h1, h2⟩
    have h3 := hj j h1
    refine mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h3⟩, h2⟩
    have h4 : (j : ℝ) < N := by
      have h5 : (j : ℝ) ≤ Real.log F.M * j := le_mul_of_one_le_left (Nat.cast_nonneg j) hT
      have h6 : a * N ≤ N := by nlinarith
      linarith
    exact_mod_cast h4
  have hone : ∀ j ∈ (Finset.range N).filter fun j : ℕ => Real.log F.M * j < a * N,
      omLaw F.Rb {s | ∃ n ∈ box F.R' g.gridMesh F.M j, y ≤ -(quantumCircle s.1.1 (lat g.gridMesh F.M j n) (rr F.M j * F.e.Ro) + 2 * Real.log (rr F.M j))} ≤
        ENNReal.ofReal (F.Cg * Real.exp (F.C1 / 2 + 9 / 2 * (a * N) - y)) := fun j hj' => by
    have h3 := (Finset.mem_filter.1 hj').2
    refine (F.union_box j (p := fun n k => y ≤ -(quantumCircle k (lat g.gridMesh F.M j n) (rr F.M j * F.e.Ro) + 2 * Real.log (rr F.M j)))
      (Real.exp_pos _).le fun n hn => high_one F.e.hRo F.hM2 (F.lat_in hn) j (C1 := F.C1) (le_max_left _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hCg
  refine (measure_mono e).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hone).trans ?_))
  rw [nsmul_eq_mul, ENNReal.ofReal_mul hN, ENNReal.ofReal_natCast]
  refine mul_le_mul' (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (by simp))) le_rfl

end CriticalFK.P348.Fix
