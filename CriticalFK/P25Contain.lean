import CriticalFK.P25Rigid

/-! P25: containment of local sets, from the values of the means. -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H greenH zeroGFFTestCov)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF measurable_distOn_apply)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P25
open Disc
universe u

/-- Nested cells with one base point and one radius are equal. -/
theorem cell_eq {O V : Set ℂ} {z : ℂ} {φ f φ' f' : ℂ → ℂ} (hO : Cell O z φ f) (hV : Cell V z φ' f')
    (hOV : O ⊆ V) (hr : cr φ z = cr φ' z) : O = V := by
  obtain ⟨hd, -, hm, h0, hh⟩ := hO.trans_props hV hOV
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h1 := hh 0 h00
  rw [hO.zero, hr, div_self (hV.cr_pos hV.mem).ne', hyp, h0] at h1
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_one,
    div_one] at h1
  have hs := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div (c := 0) (z₀ := 0) (R₂ := 1) hd
    (fun x hx => by
      show φ' (f x) ∈ closedBall (φ' (f 0)) 1
      rw [h0]; exact ball_subset_closedBall (hm hx)) h00 (by rw [dslope_same, h1, div_one])
  refine hOV.antisymm fun y hy => ?_
  set d := deriv (fun x => φ' (f x)) 0 with hdd
  have hd0 : d ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hw : φ' y / d ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, h1, div_one]; exact mem_ball_zero_iff.1 (hV.mφ hy)
  have h2 := hs hw
  simp only [h0, dslope_same, sub_zero, smul_eq_mul, zero_add] at h2
  rw [← hdd, div_mul_cancel₀ _ hd0] at h2
  have h3 := hV.injφ (hOV (hO.mf hw)) hy h2
  exact h3 ▸ hO.mf hw

variable {Ω : Type u} {𝒢 𝒢' 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h gA gB gC : Ω → DistOn upperHalfPlaneOpens} {A B : Ω → Set ℂ}
  {vA vB vC : Ω → ℂ → ℝ}

theorem contain_at (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) (hA : LSet 𝒢 P h A gA vA)
    (hB : LSet 𝒢' P h B gB vB) (hC : LSet 𝒥 P h (fun ω => A ω ∪ B ω) gC vC) (h1 : 𝒢 ≤ 𝒥)
    (h2 : 𝒢' ≤ 𝒥) {K : ℝ} (hK : 0 < K)
    (kA : ∀ δ (hδ : 0 < δ) z, ∀ᵐ ω ∂P, |pt δ hδ (gA ω) z| ≤ K)
    (kB : ∀ δ (hδ : 0 < δ) z, ∀ᵐ ω ∂P, |pt δ hδ (gB ω) z| ≤ K) {α β : ℝ} (hαβ : α < β)
    (rA : ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, α ≤ vA ω y ∧ vA ω y ≤ β)
    (rB : ∀ᵐ ω ∂P, ∀ y ∈ H \ B ω, vB ω y = α ∨ vB ω y = β) {z : ℂ} (hz : 0 < z.im)
    (zA : ∀ᵐ ω ∂P, z ∉ A ω) (zB : ∀ᵐ ω ∂P, z ∉ B ω) :
    ∀ᵐ ω ∂P, z ∈ H \ (A ω ∪ B ω) → vC ω z = vB ω z ∧
      connectedComponentIn (H \ (A ω ∪ B ω)) z = connectedComponentIn (H \ B ω) z := by
  have up := mean_le hh.measurable hA hB hC h1 h2 (σ := 1) (b := β) abs_one
    (by filter_upwards [rA] with ω h y hy; rw [one_mul]; exact (h y hy).2)
    (by filter_upwards [rB] with ω h y hy
        rw [one_mul]; rcases h y hy with h | h <;> rw [h]; exact hαβ.le) z
  have lo := mean_le hh.measurable hA hB hC h1 h2 (σ := -1) (b := -α) (by simp)
    (by filter_upwards [rA] with ω h y hy; linarith [(h y hy).1])
    (by filter_upwards [rB] with ω h y hy; rcases h y hy with h | h <;> rw [h] <;> linarith) z
  set s : ℝ := K⁻¹ ^ 2 / 2 with hs
  have hs0 : 0 < s := by positivity
  have hl : ∀ {x : ℝ}, |x| ≤ K → |K⁻¹ * x| ≤ 1 := fun {x} hx => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hK)]
    calc _ ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left hx (inv_pos.2 hK).le
      _ = 1 := by field_simp
  have hP : ∀ r > 0, P {ω | ¬ Fr r (A ω ∪ B ω) z} ≤
      ENNReal.ofReal (4 * (24 / z.im) ^ s * r ^ s) := fun r hr => by
    have p1 := small_prob hh hA hz zA (fun n => (kA _ (dn_pos n) z).mono fun ω => hl) hr
    have p2 := small_prob hh hB hz zB (fun n => (kB _ (dn_pos n) z).mono fun ω => hl) hr
    have hsub : {ω | ¬ Fr r (A ω ∪ B ω) z} ⊆ {ω | ¬ Fr r (A ω) z} ∪ {ω | ¬ Fr r (B ω) z} := by
      intro ω hω
      by_contra hc
      rw [mem_union, not_or] at hc
      have c1 : Fr r (A ω) z := not_not.1 hc.1
      have c2 : Fr r (B ω) z := not_not.1 hc.2
      exact hω ⟨c1.1, disjoint_union_left.2 ⟨c1.2, c2.2⟩⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add p1 p2).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show 24 * r / z.im = 24 / z.im * r by ring, Real.mul_rpow (by positivity) hr.le]
    ring
  have hBC : ∀ ω, B ω ⊆ A ω ∪ B ω := fun ω => subset_union_right
  have eu := fun k => extreme hh hB hC h2 hBC hs0 hP (σ := 1) (b := β) (L := β - α) (by norm_num)
    (sub_pos.2 hαβ) (by
      filter_upwards [up, lo] with ω a b hz
      have := a hz; have := b hz
      constructor <;> linarith) (dn_pos k)
  have el := fun k => extreme hh hB hC h2 hBC hs0 hP (σ := -1) (b := α) (L := β - α) (by norm_num)
    (sub_pos.2 hαβ) (by
      filter_upwards [up, lo] with ω a b hz
      have := a hz; have := b hz
      constructor <;> linarith) (dn_pos k)
  filter_upwards [ae_all_iff.2 eu, ae_all_iff.2 el, rB, hB.harm, hB.eq, hB.cells, hC.cells] with
    ω c1 c2 c3 b1 b2 b3 b4 hzC
  have hzB : z ∈ H \ B ω := ⟨hzC.1, fun h => hzC.2 (Or.inr h)⟩
  obtain ⟨k, hk⟩ := (dn_lim.eventually (eventually_Fr (hB.rel ω).2 hzB)).exists
  have hp := pt_eq (hB.rel ω).2 b1 b2 (dn_pos k) hk
  have key : vC ω z = vB ω z ∧ ∀ᶠ n in atTop, rd (dn n) (dn_pos n) (B ω) (A ω ∪ B ω) z = 0 := by
    rcases c3 z hzB with h | h
    · rw [h]; exact c2 k hk (hp.trans h) hzC
    · rw [h]; exact c1 k hk (hp.trans h) hzC
  refine ⟨key.1, ?_⟩
  obtain ⟨φ, f, hO⟩ := cell_of (hC.rel ω).2 hzC (b4 z hzC)
  obtain ⟨φ', f', hV⟩ := cell_of (hB.rel ω).2 hzB (b3 z hzB)
  refine cell_eq hO hV (connectedComponentIn_mono z (sdiff_subset_sdiff_right (hBC ω))) ?_
  obtain ⟨n, n1, n2, n3⟩ := (key.2.and ((dn_lim.eventually (vn_H (hC.rel ω).2 hO)).and
    (dn_lim.eventually (vn_H (hB.rel ω).2 hV)))).exists
  have n2 := n2 (dn_pos n); have n3 := n3 (dn_pos n)
  rw [rd_eq] at n1
  exact Real.log_injOn_pos (hO.cr_pos hO.mem) (hV.cr_pos hV.mem) (by linarith)

/-- A set of area zero misses almost every fixed point. -/
theorem ae_notMem (hA : Measurable[_, hittingSigma] A) (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω))
    (h0 : ∀ᵐ ω ∂P, volume (A ω) = 0) : ∀ᵐ z : ℂ, ∀ᵐ ω ∂P, z ∉ A ω := by
  have hm : MeasurableSet {p : Ω × ℂ | p.2 ∉ A p.1} := by
    have e : {p : Ω × ℂ | p.2 ∉ A p.1} = {p | p.2 ∉ H} ∪ ⋃ n : ℕ, {p | Fr (2 * dn n) (A p.1) p.2} := by
      ext p
      simp only [mem_setOf_eq, mem_union, mem_iUnion]
      constructor
      · intro hp
        by_cases hH : p.2 ∈ H
        · exact Or.inr (dn_lim.eventually (eventually_Fr (hAc p.1).2 ⟨hH, hp⟩)).exists
        · exact Or.inl hH
      · rintro (hp | ⟨n, hn⟩) hc
        · exact hp ((hAc p.1).1 hc)
        · exact (hn.sub (dn_pos n) (mem_closedBall_self (dn_pos n).le)).2 hc
    rw [e]
    exact (QuantumZipper.isOpen_H.measurableSet.compl.preimage measurable_snd).union
      (MeasurableSet.iUnion fun n => measurableSet_Fr' hA (fun ω => (hAc ω).1) _)
  have := (Measure.ae_ae_comm (μ := P) (ν := volume) (p := fun ω z => z ∉ A ω) hm).1 (by
    filter_upwards [h0] with ω hω
    exact measure_eq_zero_iff_ae_notMem.1 hω)
  exact this

theorem contain (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) (hA : LSet 𝒢 P h A gA vA)
    (hB : LSet 𝒢' P h B gB vB) (hC : LSet 𝒥 P h (fun ω => A ω ∪ B ω) gC vC) (h1 : 𝒢 ≤ 𝒥)
    (h2 : 𝒢' ≤ 𝒥) {K : ℝ} (hK : 0 < K)
    (kA : ∀ δ (hδ : 0 < δ) z, ∀ᵐ ω ∂P, |pt δ hδ (gA ω) z| ≤ K)
    (kB : ∀ δ (hδ : 0 < δ) z, ∀ᵐ ω ∂P, |pt δ hδ (gB ω) z| ≤ K) {α β : ℝ} (hαβ : α < β)
    (rA : ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, α ≤ vA ω y ∧ vA ω y ≤ β)
    (rB : ∀ᵐ ω ∂P, ∀ y ∈ H \ B ω, vB ω y = α ∨ vB ω y = β)
    (nA : ∀ᵐ ω ∂P, volume (A ω) = 0) (nB : ∀ᵐ ω ∂P, volume (B ω) = 0) :
    ∃ Z : Set ℂ, Z.Countable ∧ Dense Z ∧
      ∀ᵐ ω ∂P, A ω ⊆ B ω ∧ ∀ z ∈ Z, z ∈ H \ (A ω ∪ B ω) → vC ω z = vB ω z := by
  have mA : Measurable[mΩ, hittingSigma] A := hA.meas.mono hA.le le_rfl
  have mB : Measurable[mΩ, hittingSigma] B := hB.meas.mono hB.le le_rfl
  have hg := (ae_notMem mA hA.rel nA).and (ae_notMem mB hB.rel nB)
  have hd : Dense {z : ℂ | (∀ᵐ ω ∂P, z ∉ A ω) ∧ ∀ᵐ ω ∂P, z ∉ B ω} := Measure.dense_of_ae hg
  obtain ⟨Z, hZs, hZc, hZd⟩ := hd.exists_countable_dense_subset
  refine ⟨Z, hZc, hZd, ?_⟩
  have : ∀ᵐ ω ∂P, ∀ z ∈ Z, z ∈ H \ (A ω ∪ B ω) → vC ω z = vB ω z ∧
      connectedComponentIn (H \ (A ω ∪ B ω)) z = connectedComponentIn (H \ B ω) z := by
    refine (ae_ball_iff hZc).2 fun z hz => ?_
    by_cases hzH : 0 < z.im
    · exact contain_at hh hA hB hC h1 h2 hK kA kB hαβ rA rB hzH (hZs hz).1 (hZs hz).2
    · exact Eventually.of_forall fun ω h => absurd h.1 hzH
  have hZA : ∀ᵐ ω ∂P, ∀ z ∈ Z, z ∉ A ω := (ae_ball_iff hZc).2 fun z hz => (hZs hz).1
  filter_upwards [this, hZA] with ω c1 c2
  refine ⟨fun p hp => ?_, fun z hz h => (c1 z hz h).1⟩
  by_contra hpB
  have hpH : p ∈ H \ B ω := ⟨(hA.rel ω).1 hp, hpB⟩
  obtain ⟨r, hr, hr2⟩ := Metric.isOpen_iff.1 (hB.rel ω).2 p hpH
  obtain ⟨z, hzZ, hzb⟩ := hZd.exists_mem_open isOpen_ball ⟨p, mem_ball_self hr⟩
  have hzC : z ∈ H \ (A ω ∪ B ω) := ⟨(hr2 hzb).1, fun h => h.elim (c2 z hzZ) (hr2 hzb).2⟩
  have h3 := (c1 z hzZ hzC).2
  have h4 : p ∈ connectedComponentIn (H \ B ω) z :=
    (convex_ball p r).isPreconnected.subset_connectedComponentIn hzb hr2 (mem_ball_self hr)
  rw [← h3] at h4
  exact (connectedComponentIn_subset _ _ h4).2 (Or.inl hp)

end CriticalFK.P25
