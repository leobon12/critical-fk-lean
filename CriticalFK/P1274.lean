import CriticalFK.P1274Read
import CriticalFK.P653Plan

/-! P1274: the one-cell inequalities, summed over one generation of a fan (`P653.Gap6`). -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1274
open S07 S48 P653
open CriticalFK.P485 (wt measurable_wt)
open CriticalFK.P908 (rankM Coord toCoord)

/-- A sum over the addresses of length `d+1`, by the last step. -/
theorem gen_succ (F : List ℕ → ℝ≥0∞) (d : ℕ) :
    ∑' b : {b : List ℕ // b.length = d + 1}, F b.1 = ∑' b : {b : List ℕ // b.length = d}, ∑' i : ℕ, F (b.1 ++ [i]) := by
  let e : {b : List ℕ // b.length = d} × ℕ → {b : List ℕ // b.length = d + 1} := fun x => ⟨x.1.1 ++ [x.2], by simp [x.1.2]⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨⟨b, hb⟩, i⟩ ⟨⟨c, hc⟩, j⟩ h
      have h1 : b ++ [i] = c ++ [j] := congrArg Subtype.val h
      obtain ⟨h2, h3⟩ := List.append_inj' h1 rfl
      obtain rfl := h2
      obtain rfl : i = j := by simpa using h3
      rfl
    · rintro ⟨b, hb⟩
      rcases List.eq_nil_or_concat b with rfl | ⟨c, i, rfl⟩
      · simp at hb
      · exact ⟨(⟨c, by simpa using hb⟩, i), Subtype.ext (by simp [e])⟩
  rw [← (Equiv.ofBijective e he).tsum_eq, ENNReal.tsum_prod']
  rfl

/-- Paths above `u`, continued by `v₀`. -/
def fill (v₀ : CornerPath) (u : List ℕ) (h : History u) : Paths :=
  fun b => if hb : b <+: u ∧ b ≠ u then h ⟨b, hb⟩ else v₀

theorem measurable_fill (v₀ : CornerPath) (u : List ℕ) : Measurable (fill v₀ u) := by
  refine Measurable.of_eval fun b => ?_
  unfold fill
  by_cases hb : b <+: u ∧ b ≠ u
  · simp only [hb, ne_eq, not_false_eq_true, and_self, dite_true]; exact measurable_pi_apply _
  · simp only [hb, dite_false]; exact measurable_const

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- `PathLaw` for tests which are written with all paths, but use those above `u` only. -/
theorem node_lint (hP : PathLaw) (hΦ : IsFan Φ) (u : List ℕ) {H : Paths × CornerPath → ℝ≥0∞} (mH : Measurable H)
    (hH : ∀ q q' v, (∀ d, d <+: u → d ≠ u → q d = q' d) → H (q, v) = H (q', v)) :
    ∫⁻ z, H (Φ.path z, Φ.path z u) ∂Φ.law =
      ∫⁻ z, ∫⁻ θ, ∫⁻ v, H (Φ.path z, v) ∂cornerLaw (θ, 1 - θ) ∂windowLaw (ownWindow Φ z u) ∂Φ.law := by
  have hpr : IsProbabilityMeasure Φ.law := hΦ.2.2.2.1
  obtain ⟨z₀⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure Φ.law
  have h := (hP Ω Z T Φ hΦ u).2 (fun x => H (fill (Φ.path z₀ []) u x.1, x.2))
    (mH.comp (((measurable_fill _ u).comp measurable_fst).prodMk measurable_snd))
  have e (z : Z) (v : CornerPath) : H (fill (Φ.path z₀ []) u (history Φ u z), v) = H (Φ.path z, v) :=
    hH _ _ _ fun d hd hd' => by simp only [fill, dite_eq_left (And.intro hd hd')]; rfl
  simpa only [e] using h

theorem measurable_paths (hΦ : IsFan Φ) : Measurable Φ.path :=
  Measurable.of_eval fun a => hΦ.1.2.2.1.comp (hΦ.2.2.2.2.1 a)

theorem below {a b : List ℕ} {q q' : Paths} (h : ∀ d, d <+: a ++ b → d ≠ a ++ b → q d = q' d) :
    ∀ c, c <+: b → c ≠ b → q (a ++ c) = q' (a ++ c) := fun _ hc hc' =>
  h _ ((List.prefix_append_right_inj a).2 hc) fun e => hc' (List.append_cancel_left e)

/-- The means over a valid window: a probability, on targets inside `(0,1)`. -/
theorem window_prob {w : Window} (hw : ValidWindow w) : IsProbabilityMeasure (windowLaw w) := by
  refine ⟨?_⟩
  have h0 : volume (Ioo w.1 w.2) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hw.2.1)).ne'
  have h1 : volume (Ioo w.1 w.2) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  simp only [windowLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 h1

theorem window_ae {w : Window} (hw : ValidWindow w) : ∀ᵐ θ ∂windowLaw w, θ ∈ Ioo (0 : ℝ) 1 := by
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ h
  exact ⟨hw.1.trans_lt h.1, h.2.trans_le hw.2.2⟩

theorem one_window (hL : L5_1) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) (hc : 0 < contractionDrift p) {w : Window} (hw : ValidWindow w) :
    (∫⁻ θ, ∫⁻ v, offspringPower false p v ∂cornerLaw (θ, 1 - θ) ∂windowLaw w) +
      ENNReal.ofReal (contractionDrift p) * windowCost p w ≤ 1 := by
  have := window_prob hw
  unfold windowCost
  rw [← lintegral_const_mul _ (measurable_tau hL p), ← lintegral_add_right _ ((measurable_tau hL p).const_mul _)]
  calc _ ≤ ∫⁻ _, 1 ∂windowLaw w := lintegral_mono_ae ((window_ae hw).mono fun θ hθ => (one_cell hL hp₁ hp₂ hc hθ).2)
    _ = 1 := by simp

theorem measurable_offspring (p : ℝ) : Measurable (offspringPower false p) := by
  have : offspringPower false p = fun v => ∑' n, wt p n v := by
    funext v; refine tsum_congr fun n => ?_
    simp only [wt, Bool.false_eq_true, ite_false]; rfl
  rw [this]
  exact Measurable.tsum fun n => measurable_wt p n

theorem measurable_step (hΦ : IsFan Φ) (p : ℝ) (u : List ℕ) (i : ℕ) :
    Measurable fun z => wt p (rankM (Φ.path z u) i) (Φ.path z u) := by
  have h : Measurable fun z => Φ.path z u := (measurable_pi_apply u).comp (measurable_paths hΦ)
  exact P564.measurable_varying (f := fun z n => wt p n (Φ.path z u)) (fun n => (measurable_wt p n).comp h)
    ((P908.measurable_rankM i).comp h)

/-- **Loss at one node.** -/
theorem node_loss (hL : L5_1) (hP : PathLaw) (hΦ : IsFan Φ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) (hc : 0 < contractionDrift p)
    (a b : List ℕ) :
    (∑' i, ∫⁻ z, mass p Φ a (b ++ [i]) z ∂Φ.law) +
      ENNReal.ofReal (contractionDrift p) * ∫⁻ z, mass p Φ a b z * windowCost p (ownWindow Φ z (a ++ b)) ∂Φ.law ≤
        ∫⁻ z, mass p Φ a b z ∂Φ.law := by
  have hp : 0 < p := by linarith
  have mq := measurable_paths hΦ
  have hn := nice_ae hΦ
  have e1 (b : List ℕ) : ∀ᵐ z ∂Φ.law, mass p Φ a b z = wgt p (Φ.path z) a b := hn.mono fun z hz => mass_eq hp Φ hz b a
  have mw : Measurable fun z => wgt p (Φ.path z) a b := (measurable_wgt p b a).comp mq
  have e2 : ∑' i, ∫⁻ z, mass p Φ a (b ++ [i]) z ∂Φ.law =
      ∫⁻ z, ∫⁻ θ, ∫⁻ v, wgt p (Φ.path z) a b * offspringPower false p v ∂cornerLaw (θ, 1 - θ)
        ∂windowLaw (ownWindow Φ z (a ++ b)) ∂Φ.law := by
    rw [← node_lint hP hΦ (a ++ b) (H := fun x => wgt p x.1 a b * offspringPower false p x.2)
      (((measurable_wgt p b a).comp measurable_fst).mul ((measurable_offspring p).comp measurable_snd))
      fun q q' v h => by simp only [wgt_congr p b a (below h)]]
    simp_rw [fun i => lintegral_congr_ae (e1 (b ++ [i])), wgt_snoc]
    refine (lintegral_tsum (f := fun i z => wgt p (Φ.path z) a b * wt p (rankM (Φ.path z (a ++ b)) i) (Φ.path z (a ++ b)))
      fun i => (mw.mul (measurable_step hΦ p _ i)).aemeasurable).symm.trans ?_
    refine lintegral_congr_ae (hn.mono fun z hz => ?_)
    simp only [ENNReal.tsum_mul_left, sum_offspring p (hz _)]
  rw [e2]
  refine (add_le_add_right (lintegral_const_mul_le _ _) _).trans ((le_lintegral_add _ _).trans (lintegral_mono_ae ?_))
  filter_upwards [e1 b, (hP Ω Z T Φ hΦ (a ++ b)).1] with z h1 h2
  rw [h1]
  simp_rw [lintegral_const_mul _ (measurable_offspring p)]
  have mo : Measurable fun θ : ℝ => ∫⁻ v, offspringPower false p v ∂cornerLaw (θ, 1 - θ) :=
    (Measure.measurable_lintegral (measurable_offspring p)).comp ((P165.measurable_cornerLaw hL).comp (by fun_prop))
  rw [lintegral_const_mul _ mo, mul_left_comm, ← mul_add]
  exact mul_le_of_le_one_right' (one_window hL hp₁ hp₂ hc h2)

/-- **Fresh mass below an endpoint window.** -/
theorem node_escape (hP : PathLaw) (hΦ : IsFan Φ) {p : ℝ} (hp : 0 < p) {ρ : ℝ≥0∞} (hE : EscapeBound p ρ) (a b : List ℕ) :
    ρ * ∫⁻ z, mass p Φ a b z * (if AtEnd (ownWindow Φ z (a ++ b)) then 1 else 0) ∂Φ.law ≤
      ∑' i, ∫⁻ z, mass p Φ a (b ++ [i]) z * (if ownWindow Φ z (a ++ (b ++ [i])) = (0, 1) then 1 else 0) ∂Φ.law := by
  have mq := measurable_paths hΦ
  have hn := nice_ae hΦ
  let c := toCoord (startRim Φ.start)
  have mE : MeasurableSet {w : Window | AtEnd w} :=
    (measurableSet_le measurable_snd measurable_const).union (measurableSet_le measurable_const measurable_fst)
  let H : Paths × CornerPath → ℝ≥0∞ := fun x =>
    wgt p x.1 a b * (if AtEnd (win c (a ++ b) x.1) then 1 else 0) * escapePower p (win c (a ++ b) x.1) x.2
  have mW : Measurable fun x : Paths × CornerPath => win c (a ++ b) x.1 := (measurable_win c _).comp measurable_fst
  have mH : Measurable H := (((measurable_wgt p b a).comp measurable_fst).mul
    (Measurable.ite (mW mE) measurable_const measurable_const)).mul ((measurable_escapePower p).comp (mW.prodMk measurable_snd))
  have h1 := node_lint hP hΦ (a ++ b) mH fun q q' v h => by
    simp only [H, wgt_congr p b a (below h), win_congr c h]
  have mF (i : ℕ) : Measurable fun z => wgt p (Φ.path z) a (b ++ [i]) *
      (if win c (a ++ (b ++ [i])) (Φ.path z) = (0, 1) then (1 : ℝ≥0∞) else 0) :=
    ((measurable_wgt p _ a).comp mq).mul (Measurable.ite
      (((measurable_win c _).comp mq) (measurableSet_singleton _)) measurable_const measurable_const)
  calc _ ≤ ∫⁻ z, ρ * (mass p Φ a b z * (if AtEnd (ownWindow Φ z (a ++ b)) then 1 else 0)) ∂Φ.law := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ z, ∫⁻ θ, ∫⁻ v, H (Φ.path z, v) ∂cornerLaw (θ, 1 - θ) ∂windowLaw (ownWindow Φ z (a ++ b)) ∂Φ.law := by
      refine lintegral_mono_ae ?_
      filter_upwards [hn, (hP Ω Z T Φ hΦ (a ++ b)).1] with z hz h2
      simp only [H, c, ← window_eq Φ hz, mass_eq hp Φ hz b a]
      by_cases h3 : AtEnd (ownWindow Φ z (a ++ b))
      · simp only [h3, ite_true, mul_one]
        have h4 := hE _ h2 h3
        rw [mul_comm]
        refine (mul_le_mul_right h4 _).trans ((lintegral_const_mul_le _ _).trans (lintegral_mono fun θ => lintegral_const_mul_le _ _))
      · simp [h3]
    _ = ∫⁻ z, H (Φ.path z, Φ.path z (a ++ b)) ∂Φ.law := h1.symm
    _ ≤ ∫⁻ z, ∑' i, wgt p (Φ.path z) a (b ++ [i]) * (if win c (a ++ (b ++ [i])) (Φ.path z) = (0, 1) then 1 else 0) ∂Φ.law := by
      refine lintegral_mono_ae ?_
      filter_upwards [hn, (hP Ω Z T Φ hΦ (a ++ b)).1] with z hz h2
      simp only [H, c, ← window_eq Φ hz, wgt_snoc, mul_assoc, ENNReal.tsum_mul_left]
      refine mul_le_mul_right ?_ _
      have h5 := escape_le p Φ hz h2
      simp only [List.append_assoc] at h5
      split_ifs
      · rw [one_mul]; exact h5
      · rw [zero_mul]; exact zero_le
    _ = ∑' i, ∫⁻ z, wgt p (Φ.path z) a (b ++ [i]) * (if win c (a ++ (b ++ [i])) (Φ.path z) = (0, 1) then 1 else 0) ∂Φ.law :=
      lintegral_tsum fun i => (mF i).aemeasurable
    _ = _ := tsum_congr fun i => lintegral_congr_ae (hn.mono fun z hz => by
      simp only [c, ← window_eq Φ hz, mass_eq hp Φ hz (b ++ [i]) a])

/-- The part of the mass of a generation which sits on windows with a property. -/
def part (p : ℝ) (Φ : FanSpace T Z) (a : List ℕ) (g : Window → ℝ≥0∞) (d : ℕ) : ℝ≥0∞ :=
  ∑' b : {b : List ℕ // b.length = d}, ∫⁻ z, mass p Φ a b.1 z * g (ownWindow Φ z (a ++ b.1)) ∂Φ.law

theorem Gap6_of : CriticalFK.P653.Gap6 := by
  intro hL hP p hp₁ hp₂ hc η ρ _ _ _ _ hI hE Ω Z _ _ T Φ hΦ a
  have hp : 0 < p := by linarith
  have hpr : IsProbabilityMeasure Φ.law := hΦ.2.2.2.1
  have mE : MeasurableSet {w : Window | AtEnd w} :=
    (measurableSet_le measurable_snd measurable_const).union (measurableSet_le measurable_const measurable_fst)
  refine ⟨part p Φ a (windowCost p), part p Φ a (fun w => if w = (0, 1) then 1 else 0),
    part p Φ a (fun w => if AtEnd w then 1 else 0), part p Φ a (fun w => if AtEnd w then 0 else 1), ?_, fun d => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold generationMass
    rw [tsum_eq_single (⟨[], rfl⟩ : {b : List ℕ // b.length = 0}) fun b hb =>
      absurd (Subtype.ext (List.length_eq_zero_iff.1 b.2)) hb]
    have h : ∀ z, mass p Φ a [] z = 1 := fun z => by
      have h : Negative Φ z a [] := fun c hc hb => absurd (List.prefix_nil.1 hb) hc
      simp [mass, h, FanSpace.sizeFrom]
    simp [h]
  · unfold generationMass part
    rw [gen_succ (fun b => ∫⁻ z, mass p Φ a b z ∂Φ.law), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun b => node_loss hL hP hΦ hp₁ hp₂ hc a b.1
  · unfold generationMass part
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun b => ?_
    have mq := measurable_paths hΦ
    have mm : AEMeasurable (fun z => mass p Φ a b.1 z * if AtEnd (ownWindow Φ z (a ++ b.1)) then 1 else 0) Φ.law := by
      refine ⟨fun z => wgt p (Φ.path z) a b.1 * if AtEnd (win (toCoord (startRim Φ.start)) (a ++ b.1) (Φ.path z)) then 1 else 0,
        ((measurable_wgt p _ a).comp mq).mul (Measurable.ite (((measurable_win _ _).comp mq) mE) measurable_const measurable_const),
        (nice_ae hΦ).mono fun z hz => ?_⟩
      simp only [← window_eq Φ hz, mass_eq hp Φ hz b.1 a]
    rw [← lintegral_add_left' mm]
    refine lintegral_congr fun z => ?_
    by_cases h : AtEnd (ownWindow Φ z (a ++ b.1)) <;> simp [h]
  · unfold part
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun b => (lintegral_const_mul_le _ _).trans (lintegral_mono_ae ?_)
    filter_upwards [(hP Ω Z T Φ hΦ (a ++ b.1)).1] with z hz
    split_ifs with h
    · simp
    · rw [mul_one, mul_comm]; exact mul_le_mul_right (hI.2.2 _ hz h) _
  · unfold part
    rw [gen_succ (fun b => ∫⁻ z, mass p Φ a b z * (if ownWindow Φ z (a ++ b) = (0, 1) then 1 else 0) ∂Φ.law), ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun b => node_escape hP hΦ hp hE a b.1
  · unfold part
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun b => (lintegral_const_mul_le _ _).trans (lintegral_mono fun z => ?_)
    by_cases h : ownWindow Φ z (a ++ b.1) = (0, 1)
    · simp only [h, ite_true, mul_one]; rw [mul_comm]
    · simp [h]

end CriticalFK.P1274
#print axioms CriticalFK.P1274.Gap6_of
