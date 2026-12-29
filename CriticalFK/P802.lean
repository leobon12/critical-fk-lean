import CriticalFK.X6Lemmas
import CriticalFK.P802Bounds
import CriticalFK.P802Rigid

/-! P802: localized extremal containment, including fat local sets on the comparison side. -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P802
open P25

/-- Localized extremal containment with the exact hypotheses of `X6.Extremal`. -/
theorem Extremal_of : CriticalFK.X6.Extremal := by
  intro Ω 𝒢 𝒢' 𝒥 mΩ P hP h A B gA gB gC vA vB vC hh hA hB hC h1 h2 K hK kA z hz zA
    G hG zB σ hσ hcmp
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσm : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hb := comparison_bounds hh.measurable hA hB hC h1 h2 kA hσa hcmp
  set s : ℝ := K⁻¹ ^ 2 / 2 with hs
  have hs0 : 0 < s := by positivity
  set C0 : ℝ := 2 * (24 / z.im) ^ s with hC0
  have hPa : ∀ r > 0, P {ω | ¬ Fr r (A ω) z} ≤ ENNReal.ofReal (C0 * r ^ s) := by
    intro r hr
    have hl : ∀ {x : ℝ}, |x| ≤ K → |K⁻¹ * x| ≤ 1 := fun {x} hx => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hK)]
      calc _ ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left hx (inv_pos.2 hK).le
        _ = 1 := by field_simp
    have hp := small_prob hh hA hz zA (l := K⁻¹)
      (fun n => (kA _ (dn_pos n) z).mono fun ω => hl) hr
    refine hp.trans_eq ?_
    rw [show 24 * r / z.im = 24 / z.im * r by ring,
      Real.mul_rpow (by positivity) hr.le, hC0, hs]
    congr 1
    ring
  let E : ℕ → ℕ → Set Ω := fun k m => {ω | ω ∈ G ∧ Fr (2 * dn k) (B ω) z ∧
    |pt (dn k) (dn_pos k) (gB ω) z| ≤ (m : ℝ)}
  have hE : ∀ k m, MeasurableSet[𝒢'] (E k m) := by
    intro k m
    have hm := (condGauss_bump hB.le hB.meas hB.rel hB.gm hB.cond (dn_pos k) z).meanM
    have hf := measurableSet_FrAt hB.meas (fun ω => (hB.rel ω).1) (2 * dn k) z
    let _ : MeasurableSpace Ω := 𝒢'
    exact hG.inter (hf.inter (measurableSet_le hm.abs measurable_const))
  have hpB : ∀ k, ∀ᵐ ω ∂P, Fr (2 * dn k) (B ω) z →
      pt (dn k) (dn_pos k) (gB ω) z = vB ω z := by
    intro k
    filter_upwards [hB.harm, hB.eq] with ω h1 h2 h3
    exact pt_eq (hB.rel ω).2 h1 h2 (dn_pos k) h3
  have hloc : ∀ k m, ∀ᵐ ω ∂P, ω ∈ E k m → z ∈ H \ (A ω ∪ B ω) →
      vC ω z = vB ω z ∧ ∀ᶠ n in atTop, rd (dn n) (dn_pos n) (B ω) (A ω ∪ B ω) z = 0 := by
    intro k m
    have hnear : ∀ᶠ n in atTop,
        P (E k m \ {ω | Fr (2 * dn n) (A ω ∪ B ω) z}) ≤
          ENNReal.ofReal (C0 * (2 * dn n) ^ s) := by
      have hn : ∀ᶠ n in atTop, dn n < dn k :=
        (tendsto_nhdsWithin_iff.1 dn_lim).1.eventually (gt_mem_nhds (dn_pos k))
      filter_upwards [hn] with n hn
      refine (measure_mono ?_).trans (hPa _ (by have := dn_pos n; positivity))
      intro ω hω hFr
      have hFrB : Fr (2 * dn n) (B ω) z :=
        ⟨lt_trans (by linarith) hω.1.2.1.1,
          hω.1.2.1.2.mono_right (ball_subset_ball (by linarith))⟩
      exact hω.2 ⟨hFr.1, disjoint_union_left.2 ⟨hFr.2, hFrB.2⟩⟩
    apply extreme_local hh hB hC h2 (fun ω => subset_union_right) (hE k m) hs0 hnear hσm
      (L := (m : ℝ) + K + 1) (by positivity)
    filter_upwards [hb, hpB k] with ω hb hp hω hzC
    have hv := hb hω.1 hzC
    have hm : |vB ω z| ≤ (m : ℝ) := by rw [← hp hω.2.1]; exact hω.2.2
    exact ⟨hv.1, by linarith [hv.2]⟩
  have hlocAll : ∀ᵐ ω ∂P, ∀ k m, ω ∈ E k m → z ∈ H \ (A ω ∪ B ω) →
      vC ω z = vB ω z ∧ ∀ᶠ n in atTop, rd (dn n) (dn_pos n) (B ω) (A ω ∪ B ω) z = 0 :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun m => hloc k m
  filter_upwards [hlocAll, zA, zB, hB.cells, hC.cells] with ω hloc hzA hzB hcB hcC hω
  have hzB : z ∈ H \ B ω := ⟨hz, hzB hω⟩
  have hzC : z ∈ H \ (A ω ∪ B ω) := ⟨hz, fun h => h.elim hzA hzB.2⟩
  obtain ⟨k, hk⟩ := (dn_lim.eventually (eventually_Fr (hB.rel ω).2 hzB)).exists
  obtain ⟨m, hm⟩ := exists_nat_ge |pt (dn k) (dn_pos k) (gB ω) z|
  have key := (hloc k m ⟨hω, hk, hm⟩ hzC).2
  obtain ⟨φ, f, hO⟩ := cell_of (hC.rel ω).2 hzC (hcC z hzC)
  obtain ⟨φ', f', hV⟩ := cell_of (hB.rel ω).2 hzB (hcB z hzB)
  refine cell_eq hO hV
    (connectedComponentIn_mono z (sdiff_subset_sdiff_right subset_union_right)) ?_
  obtain ⟨n, n1, n2, n3⟩ := (key.and ((dn_lim.eventually (vn_H (hC.rel ω).2 hO)).and
    (dn_lim.eventually (vn_H (hB.rel ω).2 hV)))).exists
  have n2 := n2 (dn_pos n)
  have n3 := n3 (dn_pos n)
  rw [rd_eq] at n1
  exact Real.log_injOn_pos (hO.cr_pos hO.mem) (hV.cr_pos hV.mem) (by linarith)

end CriticalFK.P802
