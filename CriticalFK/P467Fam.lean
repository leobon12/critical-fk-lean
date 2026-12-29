import CriticalFK.P467Weld
import CriticalFK.P291Masses
import CriticalFK.P281Chain

/-! P467, part 8: the chains `D_1` and the single disks are families in the sense of `P467Weld`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41

theorem len_atom (t : Side) (a : ℝ) : D3 {h | (len 2 t h).toReal = a} = 0 := by
  have h3 : W23 3 := Or.inr rfl
  have e : {h : HField | (len 2 t h).toReal = a} = sideLens 2 ⁻¹' (co t ⁻¹' {a}) := by ext h; show _ ↔ co t (sideLens 2 h) = a; rw [co_sl]; rfl
  have mA : MeasurableSet (co t ⁻¹' {a}) := measurable_co t (measurableSet_singleton a)
  rw [e, ← Measure.map_apply measurable_sl mA, map_sl h3]
  refine (withDensity_absolutelyContinuous _ _) (Measure.absolutelyContinuous_of_le Measure.restrict_le_self ?_)
  rw [Measure.volume_eq_prod]
  cases t
  · have : (co .left ⁻¹' {a} : Set (ℝ × ℝ)) = {a} ×ˢ univ := by ext p; simp [co, Side.select]
    rw [this, Measure.prod_prod, Real.volume_singleton, zero_mul]
  · have : (co .right ⁻¹' {a} : Set (ℝ × ℝ)) = univ ×ˢ {a} := by ext p; simp [co, Side.select]
    rw [this, Measure.prod_prod, Real.volume_singleton, mul_zero]

theorem up_some {u : ℝ} {r : RawChain HField} {n : ℕ} {p : ℝ × HField} (h : upTo u r n = some p) : r n = some p := by
  unfold upTo at h; split_ifs at h; exact h

/-- Almost every chain of `D_1` is good. -/
theorem D1_good (t : Side) : ∀ᵐ r ∂D1, plainBeads 2 r ∈ T0 t := by
  have := P430.sigmaFinite_D3
  have hS := (P434.q3_chain 2 P291.near_two).1
  rw [P291.weight_two] at hS
  have mA : MeasurableSet {r : RawChain HField | (∀ n p, r n = some p → p.2 ∈ G0) ∧ dup t (plainBeads 2 r) = 0} := by
    refine MeasurableSet.inter (s₁ := {r : RawChain HField | ∀ n p, r n = some p → p.2 ∈ G0}) ?_ ((measurable_dupC t).comp (measurable_plainBeads 2) (measurableSet_singleton _))
    have : {r : RawChain HField | ∀ n p, r n = some p → p.2 ∈ G0} = plainBeads 2 ⁻¹' P291.allIn G0 := by ext r; exact (P291.mem_allIn inv_G0 r).symm
    exact this ▸ measurable_plainBeads 2 (P291.measurable_allIn inv_G0)
  have h1 : ∀ᵐ r ∂D1, (∀ n p, r n = some p → p.2 ∈ G0) ∧ dup t (plainBeads 2 r) = 0 := by
    have a : ∀ᵐ r ∂poissonSeq (P430.inten D3), ∀ n q, r n = some q → q.2 ∈ G0 := S08L.ae_poissonSeq (Measure.quasiMeasurePreserving_snd.ae ae_G3)
    have b := S04J0.ae_label_injective (P430.inten D3) (f := fun q => (len 2 t q.2).toReal) (((P291.measurable_len t).comp measurable_snd).ennreal_toReal) fun a => by
      have e : ((fun q : ℝ × HField => (len 2 t q.2).toReal) ⁻¹' {a}) = univ ×ˢ {h | (len 2 t h).toReal = a} := by ext q; simp
      rw [e, P430.inten, Measure.prod_prod, len_atom, mul_zero]
    have c : ∀ᵐ r ∂poissonSeq (P430.inten D3), ∀ u, upTo u r ∈ {r : RawChain HField | (∀ n p, r n = some p → p.2 ∈ G0) ∧ dup t (plainBeads 2 r) = 0} := by
      filter_upwards [a, b] with r ha hb u
      have hu : ∀ n p, upTo u r n = some p → p.2 ∈ G0 := fun n p hp => ha n p (up_some hp)
      refine ⟨hu, ?_⟩
      refine (dup_map (ℓ := len 2 t) (ℓ' := fun b => len 2 t (nrmB b)) (g := Bead.of 2) fun n p hp => len_nrm (hu n p hp) t).trans ((dup_zero _).2 ?_)
      exact fun m n p q hm hn e => hb m n p q (up_some hm) (up_some hn) (congrArg ENNReal.toReal e)
    have h0 := P430.lintegral_D1 (f := {r : RawChain HField | (∀ n p, r n = some p → p.2 ∈ G0) ∧ dup t (plainBeads 2 r) = 0}ᶜ.indicator 1) (measurable_one.indicator mA.compl)
    rw [lintegral_indicator_one mA.compl] at h0
    refine ae_iff.2 (Eq.trans h0 ?_)
    refine (lintegral_congr fun u => (lintegral_congr_ae (c.mono fun r hr => ?_)).trans lintegral_zero).trans lintegral_zero
    exact indicator_of_notMem (notMem_compl_iff.2 (hr u)) _
  filter_upwards [h1, hS] with r a b
  refine ⟨(P291.mem_allIn inv_G0 r).2 a.1, ?_, a.2⟩
  rw [P291.tot_eq inv_G0 t a.1]; exact b.1.2.1 t

/-- **The chains.** -/
theorem fam_chain (s t : Side) : Fam (chainBy 2 1 s) D1 s t 3 := by
  have hQ := P434.q3_chain 2 P291.near_two
  simp only [P291.weight_two] at hQ
  refine ⟨⟨RawChain HField, _, chainLaw 2 1, inferInstance, fun q => setChainLen 2 s q.1 (upTo 1 q.2),
      fun q => ENNReal.ofReal (rate 2 (2 ^ 2 - 1) * q.1 ^ (rate 2 (2 ^ 2 - 1) - 1)) * P281.upLen 2 s q.2 ^ (-rate 2 (2 ^ 2 - 1)),
      P291.measurable_scaled₂ s, ?_, fun T hT G hG => ?_⟩,
    fun T hT => by have := (hQ.2.2.1 s T hT).1; infer_instance, P291.trunk_one P434.q3_chain inv_G0 ae_G3 s, hQ.2.2.2.1 s, D1_good t, fun H hH S f hf => D1_ci t hH S hf⟩
  · exact ((measurable_fst.pow_const _).const_mul _).ennreal_ofReal.mul (((P281.measurable_upLen 2 s).pow_const _).comp measurable_snd)
  · rw [P281.lintegral_chainBy 2 1 s T hG]
    refine (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm.trans (lintegral_congr fun r => (mul_assoc _ _ _).symm)

theorem measurable_single : Measurable (RawChain.single : HField → RawChain HField) := measurable_pi_iff.2 fun n => by
  unfold RawChain.single
  by_cases hn : n = 0
  · subst hn; simp only [ite_true]; exact measurable_some.comp (measurable_const.prodMk measurable_id)
  · simp only [hn, ite_false]; exact measurable_const

/-- **The single disks.** -/
theorem fam_disk (s t : Side) : Fam (diskBy 2 2 s) (D2.map RawChain.single) s t 2 := by
  have hQ := P434.q3_lengths (fun _ => 2) (Or.inl rfl) 2 P291.near_two s
  have ms := measurable_single
  have hS : ∀ (x : HField) n p, (RawChain.single x : RawChain HField) n = some p → n = 0 ∧ p.2 = x := fun x n p hp => by
    unfold RawChain.single at hp
    split_ifs at hp with h
    exact ⟨h, by rw [← Option.some_injective _ hp]⟩
  have mc : ∀ f : ℕ → HField → ℝ≥0∞, (∀ k, Measurable (f k)) → ∀ H : Lns → ℝ≥0∞, Measurable H → ∀ S : Finset ℕ, Measurable fun r : RawChain HField =>
      H (lns (can t (plainBeads 2 r))) * tst f S (can t (plainBeads 2 r)) := fun f hf H hH S => by
    have m : Measurable fun r : RawChain HField => can t (plainBeads 2 r) := (measurable_can t).comp (measurable_plainBeads 2)
    exact (hH.comp (measurable_lns.comp m)).mul ((measurable_tst hf S).comp m)
  refine ⟨⟨HField, _, noise.map (beadShape 2 2), inferInstance, fun q => RawChain.single (setLen 2 s q.1 q.2),
      fun q => ENNReal.ofReal (2 / 2 * q.1 ^ (-1 - rate 2 2)) * len 2 s q.2 ^ rate 2 2, ?_, ?_, fun T hT G hG => ?_⟩,
    fun T hT => ?_, P434.trunk_disk inv_G0 ae_G2 s, fun F hF => ?_, ?_, fun H hH S f hf => ?_⟩
  · exact ms.comp ((P280.measurable_setLen₂ 2 s).comp (measurable_snd.prodMk measurable_fst))
  · exact ((measurable_fst.pow_const _).const_mul _).ennreal_ofReal.mul (((P291.measurable_len s).pow_const _).comp measurable_snd)
  · have m1 : Measurable fun x : HField => G (RawChain.single (setLen 2 s T x)) := hG.comp (ms.comp (P280.measurable_setLen 2 s T))
    have m2 : Measurable fun x : HField => ENNReal.ofReal (2 / 2 * T ^ (-1 - rate 2 2)) * len 2 s x ^ rate 2 2 * G (RawChain.single (setLen 2 s T x)) :=
      (((P291.measurable_len s).pow_const _).const_mul _).mul m1
    unfold diskBy
    rw [lintegral_map hG ms]
    refine (P280.lint_beadBy 2 2 s T (F := fun x => G (RawChain.single x)) (hG.comp ms)).trans ?_
    refine Eq.trans ?_ (lintegral_map' (μ := noise) (f := fun x : HField => ENNReal.ofReal (2 / 2 * T ^ (-1 - rate 2 2)) * len 2 s x ^ rate 2 2 * G (RawChain.single (setLen 2 s T x)))
      m2.aemeasurable (P280.aem_shape 2 2)).symm
    simp only [mul_assoc]
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  · have := (hQ.2.2.2.2.1 T hT).2.1
    unfold diskBy; infer_instance
  · have m := hF.comp (measurable_plainBeads 2)
    rw [lintegral_map (f := fun r => F (plainBeads 2 r)) m ms]
    refine (hQ.2.2.2.2.2 (fun x => F (plainBeads 2 (RawChain.single x))) (m.comp ms)).trans (lintegral_congr fun T => ?_)
    unfold diskBy
    exact (lintegral_map (f := fun r => F (plainBeads 2 r)) m ms).symm
  · refine (ae_map_iff ms.aemeasurable (measurable_plainBeads 2 (meas_T0 t))).2 (ae_G2.mono fun x hx => (mem_T0 t _).2 ⟨fun n p hp => ?_, fun n p hp => ?_, ?_, ?_⟩)
    · rw [(hS x n p hp).2]; exact hx
    · rw [(hS x n p hp).2]; exact ((fit hx).2 t).1
    · rw [tsum_eq_single 0 fun n hn => by simp [RawChain.single, hn]]
      simpa [RawChain.single] using ((fit hx).2 t).2
    · exact fun m n p q hm hn _ => (hS x m p hm).1.trans (hS x n q hn).1.symm
  · rw [lintegral_map (mc f hf H hH S) ms, lintegral_map (mc _ (measurable_kf 2 hf) H hH S) ms]
    exact D2_ci t hH S hf

end CriticalFK.P467
