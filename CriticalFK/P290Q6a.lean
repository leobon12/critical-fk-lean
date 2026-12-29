import CriticalFK.P290Two

/-! P290, 35: `Q6_pieces`, the convergence of the integrals of the test. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open MoT.S13V (PieceOn sumOf)

/-- Not to tend to zero. -/
theorem freq_of {f : ℕ → ℝ≥0∞} (h : ¬ Tendsto f atTop (𝓝 0)) : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ⊤ ∧ ∃ᶠ n in atTop, δ ≤ f n := by
  rw [ENNReal.tendsto_nhds_zero] at h
  push Not at h
  obtain ⟨ε, h0, h1⟩ := h
  refine ⟨min ε 1, (lt_min h0 one_pos).ne', (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne, ?_⟩
  exact h1.mono fun n hn => (min_le_left _ _).trans hn.le

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℕ → ℝ} {X : ℕ → Ω → Curve} {Y : Ω → Curve} {M : ∀ n, NSet (θ n)} {M₂ : NSet 2}

/-- The test along a good sample. -/
theorem Smpl.uR_tendsto {γ : ℕ → ℝ} {M : ∀ n, NSet (γ n)} {p : ℕ → Cut} {p₀ : Cut} (S : Smpl γ M M₂ p p₀) (φ χ : Window1) (g g' : BeadTest) :
    Tendsto (fun n => uR (γ n) φ χ g g' (p n)) atTop (𝓝 (uR 2 φ χ g g' p₀)) := by
  have hl : ∀ s, Tendsto (fun n => (S41.len (γ n) s (p n).1).toReal) atTop (𝓝 (S41.len 2 s p₀.1).toReal) := fun s =>
    (ENNReal.tendsto_toReal (S.tr.good₀ s).2.ne).comp (S.tr.len s)
  exact (((φ.cont.tendsto _).comp (hl .left)).mul ((χ.cont.tendsto _).comp (hl .right))).mul ((S.laplace_tendsto .left .right g).mul (S.laplace_tendsto .right .left g'))

/-- **Convergence in measure of the test.** -/
theorem Fam.uR_meas (F : Fam P θ X Y M M₂) (I : Inp) {α₀ β₀ α β B : ℝ} (hα : 0 < α) (hαβ : α < β) (h1 : α < α₀) (h2 : β₀ < β) {φ χ : Window1}
    (hB : ∀ x, φ.fn x ≤ B ∧ χ.fn x ≤ B) (hz : ∀ x, x ∉ Icc α₀ β₀ → φ.fn x = 0 ∧ χ.fn x = 0) (g g' : BeadTest)
    (hm : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (uR (θ n) φ χ g g' (smp (θ n) (X n) x))) (Qm α β P))
    (hm₀ : AEMeasurable (fun x => ENNReal.ofReal (uR 2 φ χ g g' (smp 2 Y x))) (Qm α β P)) :
    TendstoInMeasure (Qm α β P) (fun n x => uR (θ n) φ χ g g' (smp (θ n) (X n) x)) atTop (fun x => uR 2 φ χ g g' (smp 2 Y x)) := by
  have := F.prob
  have mr : ∀ {f : Smp Ω → ℝ}, (∀ x, 0 ≤ f x) → AEMeasurable (fun x => ENNReal.ofReal (f x)) (Qm α β P) → AEMeasurable f (Qm α β P) := fun {f} h0 h => by
    have := h.ennreal_toReal
    simpa only [ENNReal.toReal_ofReal (h0 _)] using this
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  by_contra hn
  obtain ⟨δ, d0, d1, d2⟩ := freq_of hn
  have mB : ∀ n, NullMeasurableSet {x | ε ≤ dist (uR (θ n) φ χ g g' (smp (θ n) (X n) x)) (uR 2 φ χ g g' (smp 2 Y x))} (Qm α β P) := fun n =>
    ((mr (fun _ => uR_nonneg _ _ _ _ _) (hm n)).dist (mr (fun _ => uR_nonneg _ _ _ _ _) hm₀)).nullMeasurable measurableSet_Ici
  obtain ⟨x, -, S, ψ, hψ, k1, k2⟩ := F.extract I hα hαβ (w := ENNReal.ofReal (β⁻¹ / 2)) (ENNReal.ofReal_pos.2 (half_pos (inv_pos.2 (hα.trans hαβ)))).ne' ENNReal.ofReal_ne_top
    mB (Z := ∅) measure_empty d0 d1 d2
  have k1 : ∀ m, ε ≤ dist (uR (θ (ψ m)) φ χ g g' (smp (θ (ψ m)) (X (ψ m)) x)) (uR 2 φ χ g g' (smp 2 Y x)) := k1
  have fin : ∀ N, ¬ Tendsto (fun m => uR (θ (ψ (m + N))) φ χ g g' (smp (θ (ψ (m + N))) (X (ψ (m + N))) x)) atTop (𝓝 (uR 2 φ χ g g' (smp 2 Y x))) := fun N h => by
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.1 h ε hε).exists
    exact absurd (k1 _) (not_le.2 hm)
  by_cases hr : (S41.len 2 .right (smp 2 Y x).1).toReal ∈ Icc α₀ β₀
  · obtain ⟨N, H⟩ := k2 (hψ.tendsto_atTop.eventually (S.ev_An F hα ⟨h1.trans_le hr.1, hr.2.trans_lt h2⟩))
    exact fin N (H.uR_tendsto φ χ g g')
  · have e : χ.fn (S41.len 2 .right (smp 2 Y x).1).toReal = 0 := (hz _ hr).2
    have e1 : uR 2 φ χ g g' (smp 2 Y x) = 0 := by
      unfold uR; rw [show χ.fn (sideLens 2 (smp 2 Y x).1).2 = 0 from e]; ring
    have h3 := (χ.cont.tendsto _).comp ((S.lens F hα .right).comp hψ.tendsto_atTop)
    rw [e] at h3
    refine fin 0 ?_
    rw [e1]
    have h4 := h3.const_mul B
    rw [mul_zero] at h4
    refine squeeze_zero (fun m => uR_nonneg _ _ _ _ _) (fun m => ?_) h4
    have hB0 : 0 ≤ B := (φ.nonneg 0).trans (hB 0).1
    have a1 : φ.fn (sideLens (θ (ψ m)) (smp (θ (ψ m)) (X (ψ m)) x).1).1 * χ.fn (sideLens (θ (ψ m)) (smp (θ (ψ m)) (X (ψ m)) x).1).2 ≤
      B * χ.fn (sideLens (θ (ψ m)) (smp (θ (ψ m)) (X (ψ m)) x).1).2 := mul_le_mul_of_nonneg_right (hB _).1 (χ.nonneg _)
    have a2 := mul_le_one₀ (lap_mem (θ (ψ m)) .right g (pieceList (θ (ψ m)) .left (smp (θ (ψ m)) (X (ψ m)) x))).2
      (lap_mem (θ (ψ m)) .left g' (pieceList (θ (ψ m)) .right (smp (θ (ψ m)) (X (ψ m)) x))).1 (lap_mem (θ (ψ m)) .left g' (pieceList (θ (ψ m)) .right (smp (θ (ψ m)) (X (ψ m)) x))).2
    exact (mul_le_of_le_one_right (mul_nonneg (φ.nonneg _) (χ.nonneg _)) a2).trans a1

/-- **The integrals converge along a subsequence of the family.** -/
theorem Fam.int_sub (F : Fam P θ X Y M M₂) (I : Inp) (φ χ : Window1) (g g' : BeadTest) :
    ∃ ks : ℕ → ℕ, StrictMono ks ∧ Tendsto (fun n => ∫⁻ p, uB (M (ks n)) φ χ g g' p ∂(beadLaw (θ (ks n)) 2).prod (trunkLaw (θ (ks n)))) atTop
      (𝓝 (∫⁻ p, uB M₂ φ χ g g' p ∂(beadLaw 2 2).prod (trunkLaw 2))) ∧ ∫⁻ p, uB M₂ φ χ g g' p ∂(beadLaw 2 2).prod (trunkLaw 2) ≠ ⊤ := by
  have := F.prob
  obtain ⟨α₀, β₀, B, a0, a1, hB, b1, b2⟩ := windows φ χ
  set α := α₀ / 2 with hα'
  set β := β₀ + 1 with hβ'
  have hα : 0 < α := half_pos a0
  have h1 : α < α₀ := half_lt_self a0
  have h2 : β₀ < β := lt_add_one _
  have hαβ : α < β := h1.trans (a1.trans h2)
  have hz : ∀ x, x ∉ Icc α β → φ.fn x = 0 := fun x hx => (b2 x fun h => hx ⟨h1.le.trans h.1, h.2.trans h2.le⟩).1
  have hn : ∀ n, Near (θ n) := fun n => below_near (F.below n)
  have e := fun n => smp_uB (P := P) I.hL (hn n) (F.lv I n) hα (β := β) (F.lawX n) hz (χ := χ) g g'
  have e₀ := smp_uB (P := P) I.hL P285.near_two (F.lv₂ I) hα (β := β) F.lawY hz (χ := χ) g g'
  obtain ⟨ks, hks, hc⟩ := (F.uR_meas I hα hαβ h1 h2 b1 b2 g g' (fun n => (e n).2) e₀.2).exists_seq_tendsto_ae
  refine ⟨ks, hks, ?_, ?_⟩
  · rw [e₀.1]; simp only [fun n => (e n).1]
    obtain ⟨A, hA, evA⟩ := wgt_le (Ω := Ω) hn F.lim hα (β := β)
    obtain ⟨C, γ₀, c1, c2⟩ := (I.hQ _ bw2).1
    have S := F.sure I (β := β) hα
    have hr : Tendsto (fun n => rate (θ n) 2) atTop (𝓝 0) := P287.rate_two_tendsto.comp F.to_lim2
    have mZ : ∀ n, AEMeasurable (fun x : Smp Ω => S41.len (θ n) .left (beadShape (θ n) 2 x.1.2) ^ (3 / 4 : ℝ)) (Qm α β P) := fun n =>
      (((P283.aem_len (θ n) .left 2).pow_const (3 / 4 : ℝ)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Icc α β)) (ν := noise))).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have zi : ∀ n, ∫⁻ x : Smp Ω, S41.len (θ n) .left (beadShape (θ n) 2 x.1.2) ^ (3 / 4 : ℝ) ∂Qm α β P =
        ENNReal.ofReal (β - α) * ∫⁻ ω, S41.len (θ n) .left (beadShape (θ n) 2 ω) ^ (3 / 4 : ℝ) ∂noise := fun n => by
      have k1 := (P283.aem_len (θ n) .left 2).pow_const (3 / 4 : ℝ)
      have k2 := k1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Icc α β)) (ν := noise))
      unfold Qm
      refine (lintegral_prod _ (k2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).trans ?_
      simp only [Function.comp_def, lintegral_const, measure_univ, mul_one]
      refine (lintegral_prod _ k2).trans ?_
      simp only [Function.comp_def, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      exact mul_comm _ _
    refine lint_lim (K := ENNReal.ofReal (B * B) * (A + ENNReal.ofReal α⁻¹)) (C := ENNReal.ofReal (β - α) * ENNReal.ofReal C) (r := fun n => ENNReal.ofReal (B * B) * (ENNReal.ofReal (4 * rate (θ (ks n)) 2 / 3) * A))
      (Z := fun n x => S41.len (θ (ks n)) .left (beadShape (θ (ks n)) 2 x.1.2) ^ (3 / 4 : ℝ))
      (fun n => (aem_wgt α β P).mul (e _).2) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hA, ENNReal.ofReal_ne_top⟩)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_ ?_ ?_ (fun n => mZ _) ?_ ?_
    · filter_upwards [S] with x Sx
      rw [wgt_two (hα.trans_le Sx.len.1), mul_comm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (uR_le hB b1 g g' _)) ((ENNReal.ofReal_le_ofReal (inv_anti₀ hα Sx.len.1)).trans (self_le_add_left _ _))
    · filter_upwards [hks.tendsto_atTop.eventually evA] with j hn
      generalize ks j = n at hn ⊢
      filter_upwards [S] with x Sx
      calc _ ≤ (A + ENNReal.ofReal (4 * rate (θ n) 2 / 3) * (A * S41.len (θ n) .left (beadShape (θ n) 2 x.1.2) ^ (3 / 4 : ℝ))) * ENNReal.ofReal (B * B) :=
            mul_le_mul' (hn.2.2 x Sx.len) (ENNReal.ofReal_le_ofReal (uR_le hB b1 g g' _))
        _ ≤ (A + ENNReal.ofReal α⁻¹ + ENNReal.ofReal (4 * rate (θ n) 2 / 3) * (A * S41.len (θ n) .left (beadShape (θ n) 2 x.1.2) ^ (3 / 4 : ℝ))) * ENNReal.ofReal (B * B) :=
            mul_le_mul' (add_le_add (self_le_add_right _ _) le_rfl) le_rfl
        _ = _ := by ring
    · filter_upwards [hks.tendsto_atTop.eventually (F.lim.eventually (lt_mem_nhds c1))] with j hn'
      generalize ks j = n at hn' ⊢
      show ∫⁻ x : Smp Ω, S41.len (θ n) .left (beadShape (θ n) 2 x.1.2) ^ (3 / 4 : ℝ) ∂Qm α β P ≤ _
      rw [zi]; exact mul_le_mul' le_rfl (c2 _ hn' (hn n) .left)
    · have h3 : Tendsto (fun n => ENNReal.ofReal (4 * rate (θ n) 2 / 3)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal ((hr.const_mul 4).div_const 3)
        simpa using this
      have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (B * B)) (ENNReal.Tendsto.mul_const (b := A) h3 (Or.inr hA)) (Or.inr ENNReal.ofReal_ne_top)
      simp only [zero_mul, mul_zero] at h4
      exact h4.comp hks.tendsto_atTop
    · filter_upwards [S, hc] with x Sx hx
      have h0 : 0 < x.1.1 := hα.trans_le Sx.len.1
      have h3 := wgt_tendsto hn F.lim h0 Sx.disks
      exact ENNReal.Tendsto.mul (h3.comp hks.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top) (ENNReal.tendsto_ofReal hx)
        (Or.inr (by rw [wgt_two h0]; exact ENNReal.ofReal_ne_top))
  · rw [e₀.1]
    have hle : ∀ᵐ x ∂Qm α β P, wgt 2 x * ENNReal.ofReal (uR 2 φ χ g g' (smp 2 Y x)) ≤ ENNReal.ofReal α⁻¹ * ENNReal.ofReal (B * B) := by
      filter_upwards [F.sure I (β := β) hα] with x Sx
      rw [wgt_two (hα.trans_le Sx.len.1)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ hα Sx.len.1)) (ENNReal.ofReal_le_ofReal (uR_le hB b1 g g' _))
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)
end

/-- The numbers of `Q6_pieces`. -/
def Iq (φ χ : Window1) (g g' : BeadTest) (η : ℝ) : ℝ := ∫ p, uR η φ χ g g' p ∂(beadLaw η 2).prod (trunkLaw η)

/-- **`Q6_pieces`** from the steps of the first part. -/
theorem q6_pieces (I : Inp) (hc : Q5_curves) : Q6_pieces := by
  intro γ hγ lim φ χ g g'
  show Tendsto (fun n => Iq φ χ g g' (γ n)) atTop (𝓝 (Iq φ χ g g' 2))
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, hms, Ω, _, P, X, Y, M, M₂, F⟩ := exists_fam I.hL (fun n => hγ (ns n)) (lim.comp hns) hc
  obtain ⟨ks, hks, h1, h2⟩ := F.int_sub I φ χ g g'
  refine ⟨fun n => ms (ks n), ?_⟩
  have h3 := (ENNReal.tendsto_toReal h2).comp h1
  have e₀ : Iq φ χ g g' 2 = _ := int_uR P285.near_two (F.lv₂ I) φ χ g g'
  have e : ∀ n, Iq φ χ g g' (γ (ns (ms n))) = _ := fun n => int_uR (below_near (F.below n)) (F.lv I n) φ χ g g'
  rw [e₀]; simp only [e]
  exact h3

end CriticalFK.P290
