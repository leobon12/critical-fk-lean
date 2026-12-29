import CriticalFK.P583Limit
import CriticalFK.P583Valid
import CriticalFK.P412Entropy

/-! P585: the number of retained codes with a given total count (11.4), p.199, for the
actual codes, with an error which is uniform in the tags. -/
noncomputable section
open Filter Topology
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P585
open CriticalFK.I01

variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}

/-- At most `2d` entries end at one level: the bases and one link for each base. -/
theorem depth_fiber (j : ℕ) :
    (Finset.univ.filter fun e : Fin (d + w.links) => w.depth e = j).card ≤ 2 * d := by
  have h1 : ∀ e : Fin w.links, w.depth (Fin.natAdd d e) = (w.link e).1.val := fun e => by
    simp [TagTable.depth, S21.AddressLayout.depth, TagTable.layout]
  have h2 := P583.link_fiber (w := w) j
  rw [Finset.card_filter] at h2 ⊢
  rw [Fin.sum_univ_add]
  simp only [h1]
  have h3 : ∑ i : Fin d, (if w.depth (Fin.castAdd w.links i) = j then 1 else 0) ≤ d :=
    (Finset.sum_le_sum fun _ _ => by split_ifs <;> simp : _ ≤ ∑ _ : Fin d, 1).trans (by simp)
  omega

theorem depth_le (e : Fin (d + w.links)) : w.depth e ≤ f.scales.J := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) e
  · simp [TagTable.depth, S21.AddressLayout.depth]
  · simpa [TagTable.depth, S21.AddressLayout.depth, TagTable.layout] using
      Nat.lt_succ_iff.1 (w.link a).1.isLt

/-- The error of the entropy, `x` labels per unit of `N`. -/
def entErr (d R : ℕ) (x : ℝ) : ℝ :=
  24 * d * √x + x * (Real.log (2 * R + 2 : ℕ) + 6 * d)

theorem entErr_uniform (d R : ℕ) {x : ℕ → ℝ} (hx : S21.UniformError x) :
    S21.UniformError fun n => entErr d R (x n) := by
  refine ⟨fun n => ?_, ?_⟩
  · have h1 := hx.1 n
    have h2 := Real.log_natCast_nonneg (2 * R + 2)
    unfold entErr; positivity
  · have h1 := (Real.continuous_sqrt.tendsto 0).comp hx.2
    simpa [entErr] using (h1.const_mul (24 * (d:ℝ))).add
      (hx.2.mul_const (Real.log (2 * R + 2 : ℕ) + 6 * d))

/-- (11.4): the retained codes with total count `v`. -/
theorem codes_card (hd : 0 < d) (hR : 2 ≤ f.scales.R) (hN : 0 < f.scales.N) {x : ℝ}
    (hx : (d : ℝ) + w.links ≤ x * f.scales.N) (v : ℕ) :
    (((Finset.univ.filter (f.Keep w)).filter fun c => c.total w.depth = v).card : ℝ) ≤
      Real.exp (Real.log f.scales.R * v + 3 * v +
        entErr d f.scales.R x * (f.scales.N + Real.log f.scales.R * v)) := by
  have h0 : ((Finset.univ.filter (f.Keep w)).filter fun c => c.total w.depth = v).card ≤
      S21.codeCount f.scales.R f.scales.J (d + w.links) 1 (2*f.scales.R+2) w.depth v := by
    unfold S21.codeCount
    refine Finset.card_le_card fun c hc => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h1).2.1, h2⟩
  refine (Nat.cast_le.2 h0).trans ((P412.entropy (D := 2 * d) hR one_pos (by omega) (by omega)
    w.depth depth_le depth_fiber v).trans (Real.exp_le_exp.2 ?_))
  set n := d + w.links with hn
  have hnx : ((n : ℕ) : ℝ) ≤ x * f.scales.N := by rw [hn]; push_cast; exact hx
  have hV : 0 ≤ Real.log f.scales.R * v :=
    mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg v)
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hdiv : (n : ℝ) / f.scales.N ≤ x := (div_le_iff₀ hN).2 hnx
  have h1 := P412.small_order hR n v hN
  have h2 : (n:ℝ) * Real.log (1 + (v:ℝ)/n) ≤ 4 * √x * (f.scales.N + Real.log f.scales.R * v) :=
    h1.trans (by gcongr)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 6 * d)
  have hB := Real.log_natCast_nonneg (2 * f.scales.R + 2)
  have h4 : (n:ℝ) * (Real.log (2 * f.scales.R + 2 : ℕ) + 6 * d) ≤
      x * (f.scales.N + Real.log f.scales.R * v) * (Real.log (2 * f.scales.R + 2 : ℕ) + 6 * d) := by
    refine mul_le_mul_of_nonneg_right (hnx.trans ?_) (by positivity)
    have hx0 : 0 ≤ x := le_trans (by positivity) hdiv
    nlinarith [mul_nonneg hx0 hV]
  unfold S21.entropyRemainder entErr
  rw [Nat.cast_one, Real.log_one]
  push_cast at h3 h4 ⊢
  linarith

end CriticalFK.P585
