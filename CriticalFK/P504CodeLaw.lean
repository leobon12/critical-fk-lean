import CriticalFK.P504Coins
import CriticalFK.P384Words

/-! Identification of the law of the fixed reader. Normalization turns the
one-sided bound for each fiber into equality, without an arbitrary inverse. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P504
open I01 F14 S19

def codeLaw (p : ℕ) : Measure DiskCode :=
  Measure.sum fun d => diskMass p d • Measure.dirac d

theorem codeLaw_atom (p : ℕ) (d : DiskCode) : codeLaw p {d} = diskMass p d :=
  Measure.sum_smul_dirac_singleton

instance code_probability (p : ℕ) : IsProbabilityMeasure (codeLaw p) := by
  constructor
  simpa [codeLaw, Measure.sum_apply, Measure.smul_apply] using
    diskMass_sum p (ne_of_lt (partition_finite p))

theorem signed_disk_atom {p : ℕ} (D : S03.Disk p) :
    S03.criticalDisk p {D} * (1/2 : ℝ≥0∞) ^ S03.diskLoops D =
      ENNReal.ofReal criticalX ^ S03.diskVolume D / partition p := by
  rw [S03.criticalDisk, P71.boltzmann_atom, S03.diskWeight,
    P384.partition_eq, ← P384.critX]
  calc
    _ = (ENNReal.ofReal criticalX ^ S03.diskVolume D / partition p) *
        ((2 : ℝ≥0∞) ^ S03.diskLoops D * (1/2 : ℝ≥0∞) ^ S03.diskLoops D) := by
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = _ := by
      rw [← mul_pow, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
        one_pow, mul_one]

theorem code_fiber_bound (h : DiskEncoding) (p : ℕ) (c : DiskCode) :
    diskLaw p {x | diskCode x.1 x.2 = c} ≤ diskMass p c := by
  by_cases he : ∃ x : S03.Disk p × (ℕ → Bool), diskCode x.1 x.2 = c
  · obtain ⟨x0,hx0⟩ := he
    have hc := h.1 p x0.1 x0.2
    rw [hx0] at hc
    have hstat := h.2.2 c ⟨p,x0.1⟩ hc.2.1
    let b : Fin (S03.diskLoops x0.1) → Bool := fun i => x0.2 i
    have hsub : {x : S03.Disk p × (ℕ → Bool) | diskCode x.1 x.2 = c} ⊆
        {x0.1} ×ˢ prefixEvent (S03.diskLoops x0.1) b := by
      intro x hx
      have hxc := h.1 p x.1 x.2
      rw [hx] at hxc
      have hd : x.1 = x0.1 := by
        have hu := (h.2.1 c hc.1).unique hxc.2.1 hc.2.1
        exact eq_of_heq (Sigma.mk.inj hu).2
      refine ⟨hd,fun i => ?_⟩
      let j : Fin (ringSides c).length := ⟨i.val,by rw [hstat.2.2]; exact i.isLt⟩
      have hh := (hxc.2.2 j).symm.trans (hc.2.2 j)
      change x.2 i = x0.2 i
      change (if x.2 i then Side.right else Side.left) =
        (if x0.2 i then Side.right else Side.left) at hh
      cases h1 : x.2 i.val <;> cases h2 : x0.2 i.val <;> simp [h1,h2] at hh ⊢
    calc
      _ ≤ diskLaw p ({x0.1} ×ˢ prefixEvent (S03.diskLoops x0.1) b) := measure_mono hsub
      _ = _ := by
        rw [diskLaw, Measure.prod_prod, prefix_mass, signed_disk_atom]
        simp [diskMass,diskWeight,hc.1,hstat.1,hstat.2.1]
  · have hz : {x : S03.Disk p × (ℕ → Bool) | diskCode x.1 x.2 = c} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hx => he ⟨x,hx⟩
    rw [hz,measure_empty]
    exact zero_le

theorem code_law (h : DiskEncoding) (p : ℕ) :
    (diskLaw p).map (fun x => diskCode x.1 x.2) = codeLaw p := by
  have hm := code_measurable h p
  have hp : IsProbabilityMeasure ((diskLaw p).map (fun x => diskCode x.1 x.2)) := by
    constructor
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
  apply Measure.eq_of_le_of_isProbabilityMeasure
  have ha (c : DiskCode) :
      (diskLaw p).map (fun x => diskCode x.1 x.2) {c} ≤ codeLaw p {c} := by
    rw [codeLaw_atom, Measure.map_apply hm (measurableSet_singleton c)]
    exact code_fiber_bound h p c
  generalize (diskLaw p).map (fun x => diskCode x.1 x.2) = μ at ha
  rw [← Measure.sum_smul_dirac μ, ← Measure.sum_smul_dirac (codeLaw p)]
  apply Measure.le_iff.mpr
  intro A hA
  simp only [Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.tsum_le_tsum fun c => mul_le_mul_left (ha c) _

end CriticalFK.P504
