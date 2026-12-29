import CriticalFK.P769Law
import CriticalFK.P469PlanDefs

/-! P769, part 5: `RootedCellLaw` for almost every split. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P769
open S41 S44 P469
open P467 (nrm G0 Ad)

section
variable {G : Set HField}

theorem link_test (hL : Q14_link) (c : ℝ) (hG : MeasurableSet G) (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h)
    (hi : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G) {B : Duo → ℝ≥0∞} (hB : Measurable B) :
    ∫⁻ z, ∫⁻ w, B (gaugeDuo G (borelDuo c w)) ∂S07.signedInputLaw z c ∂splitMix = ∫⁻ x, B (gaugeDuo G x) ∂duoLaw := by
  have hlink := (hL c).2 (B ∘ gaugeDuo G) (hB.comp (measurable_gaugeDuo hG)) (invariant_gauge_test hg hi B)
  rw [splitMix, lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_splitWeight (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ hlink.symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_quadrant] with z hz
  dsimp only [Pi.mul_apply, splitWeight]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [borelDuo_ae_eq hz c] with w he
  show B (gaugeDuo G (borelDuo c w)) = B (gaugeDuo G (duoOf c w))
  rw [he]

end

/-- The split read from the nested lengths. -/
def zN (N : NN) : ℝ × ℝ := (((N .right []).map fun p => p.2.1).getD 0, ((N .left []).map fun p => p.2.1).getD 0)
theorem measurable_zN : Measurable zN := ((measurable_nodeOld []).comp (measurable_pi_apply _)).prodMk ((measurable_nodeOld []).comp (measurable_pi_apply _))
theorem zN_Dt (x : Duo) : zN (Dt x).1 = sidePair (rootLengths x) := by
  simp [zN, Dt, nestLens, rootLengths, sidePair, ofSide7]

theorem countable_side : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩

/-- **Conditional independence at almost every split**, all tests at once. -/
theorem input_ci (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (h12 : S42.Q12_pair) (hC : Q14_cells) (c2 : CriticalFK.S41.C2) (c : ℝ) :
    ∀ᵐ z ∂splitBase, ∀ (n : ℕ) (addr : Fin n → Ad), Function.Injective addr → (∀ i, (addr i).2 ≠ []) → ∀ g : NN → ℝ≥0∞, Measurable g →
      ∀ φ : Fin n → Option HField → ℝ≥0∞, (∀ i, Measurable (φ i)) →
      ∫⁻ w, g (Dt (duoOf c w)).1 * ∏ i, φ i ((Dt (duoOf c w)).2 (addr i)) ∂S07.signedInputLaw z c =
        ∫⁻ w, g (Dt (duoOf c w)).1 * ∏ i, ∫⁻ o, φ i o ∂ka (addr i) (Dt (duoOf c w)).1 ∂S07.signedInputLaw z c := by
  have := countable_side
  let i1 : StandardBorelSpace HField := S15O3.stdFld hWin
  let i2 : StandardBorelSpace (Option HField) := Lib.N79_1Std.option_standard
  let i3 : StandardBorelSpace (Option (ℝ × (ℝ × ℝ))) := Lib.N79_1Std.option_standard
  let i4 : StandardBorelSpace S42.Nest := inferInstanceAs (StandardBorelSpace (List ℕ → Option (ℝ × (ℝ × ℝ))))
  obtain ⟨G, hG, hg, hGa, hi⟩ := exists_gauge_set
  have hgD := ae_gauge_Dt hB hF h12 hg hGa
  obtain ⟨q, mq, hq⟩ := exists_ae_measurable_factor (ψ := Dt) (measurable_gaugeDuo hG) (aem_Dt c2) (hgD.mono fun x hx => hx.symm)
  let Q : DiskInput → NN × (Ad → Option HField) := fun w => q (gaugeDuo G (borelDuo c w))
  have mQ : Measurable Q := mq.comp ((measurable_gaugeDuo hG).comp (measurable_borelDuo c))
  have hpos : ∀ᵐ z ∂splitMix, z ∈ F04.positiveQuadrant := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_quadrant)
  have hroot : ∀ᵐ z ∂splitMix, ∀ᵐ w ∂S07.signedInputLaw z c, sidePair (rootLengths (gaugeDuo G (borelDuo c w))) = z :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_input_gauge_roots hL c hG hg hGa hi)
  have main : ∀ (n : ℕ) (addr : Fin n → Ad), Function.Injective addr → (∀ i, (addr i).2 ≠ []) → ∀ᵐ z ∂splitMix, ∀ g : NN → ℝ≥0∞, Measurable g →
      ∀ φ : Fin n → Option HField → ℝ≥0∞, (∀ i, Measurable (φ i)) →
      ∫⁻ w, g (Q w).1 * ∏ i, φ i ((Q w).2 (addr i)) ∂inputKernel c z =
        ∫⁻ w, g (Q w).1 * ∏ i, ∫⁻ o, φ i o ∂ka (addr i) (Q w).1 ∂inputKernel c z := by
    intro n addr hinj hne
    refine ae_ci (inputKernel c) (Λ := fun w => (Q w).1) mQ.fst (R := fun i w => (Q w).2 (addr i)) (fun i => (measurable_pi_apply _).comp mQ.snd)
      (fun i => ka (addr i)) splitMix ?_
    intro g mg φ hφ
    have mζ : Measurable fun y : Duo => sidePair (rootLengths y) := measurable_sidePair.comp measurable_rootLengths
    have step : ∀ C : NN × (Ad → Option HField) → ℝ≥0∞, Measurable C → ∫⁻ z, ∫⁻ w, g (z, (Q w).1) * C (Q w) ∂inputKernel c z ∂splitMix =
        ∫⁻ x, g (zN (Dt x).1, (Dt x).1) * C (Dt x) ∂duoLaw := fun C hC' => by
      have h1 := link_test hL c hG hg hi (B := fun y => g (sidePair (rootLengths y), (q y).1) * C (q y))
        ((mg.comp (mζ.prodMk mq.fst)).mul (hC'.comp mq))
      refine Eq.trans (lintegral_congr_ae ?_) (h1.trans (lintegral_congr_ae ?_))
      · filter_upwards [hpos, hroot] with z hz hr
        rw [inputKernel_eq c hz]
        exact lintegral_congr_ae (hr.mono fun w hw => by simp only [hw]; rfl)
      · filter_upwards [hq, ae_gauge_roots hg hGa] with x h1 h2
        simp only [zN_Dt, h2, ← h1]
    refine (step (fun p => ∏ i, φ i (p.2 (addr i))) (Finset.measurable_fun_prod _ fun i _ => (hφ i).comp ((measurable_pi_apply _).comp measurable_snd))).trans ?_
    refine Eq.trans ?_ (step (fun p => ∏ i, ∫⁻ o, φ i o ∂ka (addr i) p.1) (Finset.measurable_fun_prod _ fun i _ =>
      ((Measure.measurable_lintegral (hφ i)).comp (ka (addr i)).measurable).comp measurable_fst)).symm
    exact duo_tests hC hinj hne (ae_Ok hB c2) (g := fun N => g (zN N, N)) (mg.comp (measurable_zN.prodMk measurable_id)) hφ
  have all : ∀ᵐ z ∂splitMix, ∀ (n : ℕ) (addr : Fin n → Ad), Function.Injective addr → (∀ i, (addr i).2 ≠ []) → ∀ g : NN → ℝ≥0∞, Measurable g →
      ∀ φ : Fin n → Option HField → ℝ≥0∞, (∀ i, Measurable (φ i)) →
      ∫⁻ w, g (Q w).1 * ∏ i, φ i ((Q w).2 (addr i)) ∂inputKernel c z =
        ∫⁻ w, g (Q w).1 * ∏ i, ∫⁻ o, φ i o ∂ka (addr i) (Q w).1 ∂inputKernel c z := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun addr => ?_
    by_cases h : Function.Injective addr ∧ ∀ i, (addr i).2 ≠ []
    · exact (main n addr h.1 h.2).mono fun z hz _ _ => hz
    · exact ae_of_all _ fun z h1 h2 => absurd ⟨h1, h2⟩ h
  have hQ : ∀ᵐ z ∂splitBase, ∀ᵐ w ∂S07.signedInputLaw z c, Q w = Dt (duoOf c w) := by
    have h1 : ∀ᵐ x ∂duoLaw, Dt (gaugeDuo G x) = q (gaugeDuo G x) := by filter_upwards [hgD, hq] with x h1 h2; rw [h1, h2]
    filter_upwards [link_ae_gauge hL c hG hg hi (P := fun y => Dt y = q y) h1, input_Dt_gauge hL hB hF h12 c hG hg hGa hi,
      ae_restrict_mem measurableSet_quadrant] with z h1 h2 hz
    filter_upwards [h1, h2, borelDuo_ae_eq hz c] with w h1 h2 h3
    show q (gaugeDuo G (borelDuo c w)) = _
    rw [h3, ← h1, h2]
  filter_upwards [splitBase_ac_mix.ae_le all, hQ, ae_restrict_mem measurableSet_quadrant] with z h1 h2 hz n addr hinj hne g mg φ hφ
  have h := h1 n addr hinj hne g mg φ hφ
  rw [inputKernel_eq c hz] at h
  refine Eq.trans (lintegral_congr_ae (h2.mono fun w hw => ?_)) (h.trans (lintegral_congr_ae (h2.mono fun w hw => ?_)))
  · simp only [hw]
  · simp only [hw]

/-! ### The rooted tests -/

theorem elim_cf {j : Ad} {x : Duo} {a : ℝ≥0∞} (F : HField → ℝ≥0∞) : (cell j.1 x j.2).elim a (fun v => F v.duo.1) = (cf j x).elim a F := by
  unfold cf; cases cell j.1 x j.2 <;> rfl

theorem elim_cf' {j : Ad} {x : Duo} {a b : ℝ≥0∞} : (cell j.1 x j.2).elim a (fun _ => b) = (cf j x).elim a fun _ => b := elim_cf fun _ => b

/-- **`RootedCellLaw` at almost every split.** -/
theorem law_ae (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (h12 : S42.Q12_pair) (hC : Q14_cells) (c2 : CriticalFK.S41.C2) (c : ℝ) :
    ∀ᵐ z ∂splitBase, RootedCellLaw c z := by
  filter_upwards [input_ci hL hB hF h12 hC c2 c, input_Ok hL hB hF h12 c2 c] with z h ho n addr hinj hne f mf hf _ G mG
  let φ : Fin n → Option HField → ℝ≥0∞ := fun i o => o.elim 1 fun h => f i (rootedDisk h (decide (Even (addr i).2.length)))
  have mφ : ∀ i, Measurable (φ i) := fun i => S04J0.measurable_elim 1 ((mf i).comp (P468.measurable_rootedDisk _))
  refine Eq.trans (lintegral_congr fun w => ?_) ((h n addr hinj hne G mG φ mφ).trans (lintegral_congr_ae (ho.mono fun w hw => ?_)))
  · show G _ * _ = G _ * _
    congr 1
    exact Finset.prod_congr rfl fun i _ => elim_cf (j := addr i) fun h => f i (rootedDisk h (decide (Even (addr i).2.length)))
  · show G _ * _ = G _ * _
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (elim_cf' (j := addr i)).symm
    have h1 := hw.occ (addr i) (hne i)
    have h2 := hw.len (addr i)
    change ((cf (addr i) (duoOf c w)).isSome ↔ _) at h1
    change ∀ h, cf (addr i) (duoOf c w) = some h → _ at h2
    cases hc : cf (addr i) (duoOf c w) with
    | none =>
      rw [hc] at h1
      rw [ka_out (fun h => by simpa using h1.2 h.1) (mφ i)]; rfl
    | some v =>
      rw [hc] at h1
      have h4 := h2 _ hc
      rw [ka_in ⟨h1.1 rfl, h4.1⟩ (mφ i)]
      exact (nJ_int (p := (_, _)) ⟨h4.1.2, h4.1.1⟩ h4.2 _ (mf i) (hf i)).trans (by rw [add_comm]; rfl)

end CriticalFK.P769
