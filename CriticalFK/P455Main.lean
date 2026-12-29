import CriticalFK.S42Statements
import CriticalFK.P455Pair
import CriticalFK.P455Bridge

/-! # P455, part 10. The two theorems: `S42.Q11_bridge`, `S42.Q11_pair` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P455

variable {n1 : ℝ → ℝ → ℝ≥0∞} {μ : Measure SP} {M : ℝ × ℝ → Measure SP}

/-- **`S42.Q11_bridge`** from the product formula. -/
theorem Q11_bridge_of (h1 : CriticalFK.S42.Q11_product) : CriticalFK.S42.Q11_bridge := by
  intro n1 n3 c μ hM hμ hH
  obtain ⟨k, -, hkt, hk⟩ := h1 n1 n3 c hM
  exact ⟨bridge n1, bridge_isBridge hM.meas1 hμ hH hk hkt⟩

/-- The two measures are equal. -/
theorem AA_eq_BB (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) (hkt : k < ⊤) (hM : S42.IsBridge n1 μ M) :
    AA k = BB n1 M := by
  have hbox : ∀ (C : Set Zz) (I : Finset ℝ≥0) (S1 S2 : ℝ≥0 → Set ℝ), MeasurableSet C → (0 : ℝ≥0) ∈ I →
      (∀ r, MeasurableSet (S1 r)) → (∀ r, MeasurableSet (S2 r)) →
      AA k (C ×ˢ Cyl I S1 ×ˢ Cyl I S2) = BB n1 M (C ×ˢ Cyl I S1 ×ˢ Cyl I S2) := fun C I S1 S2 hC h0 hS1 hS2 => by
    rw [AA_box hn hμ hH hk hkt hC h0 hS1 hS2, BB_box hn hμ hM hC h0 hS1 hS2]
  have := AA_finite hkt
  have : IsFiniteMeasure (BB n1 M) := by
    refine ⟨?_⟩
    have h := hbox univ {0} (fun _ => univ) (fun _ => univ) .univ (by simp) (fun _ => .univ) fun _ => .univ
    have e : Cyl {0} (fun _ => univ) = univ := by ext x; simp [Cyl]
    rw [e, univ_prod_univ, univ_prod_univ] at h
    rw [← h]; exact measure_lt_top _ _
  exact triple_ext hbox

/-- The weights cancel. -/
lemma wC_cancel {z : ℝ × ℝ} (hz : z ∈ S41.quadrant) :
    wt z * (wC z)⁻¹ = ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ)) ∧ wC z * (wC z)⁻¹ = 1 := by
  have h1 : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have h2 : wt z ≠ ⊤ := ENNReal.ofReal_ne_top
  have h3 : 0 < (z.1 + z.2) ^ 2 := by positivity
  have h4 : ENNReal.ofReal ((z.1 + z.2) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 h3).ne'
  have h5 : ENNReal.ofReal ((z.1 + z.2) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · rw [wC, ENNReal.mul_inv (.inl (wt_ne z)) (.inl h2), ← mul_assoc, ENNReal.mul_inv_cancel (wt_ne z) h2, one_mul,
      ← ENNReal.ofReal_inv_of_pos h3, Real.rpow_neg h1.le]
    norm_cast
  · exact ENNReal.mul_inv_cancel (mul_ne_zero (wt_ne z) h4) (ENNReal.mul_ne_top h2 h5)

/-- **The pair as a pair of bridges**, starts in `ℝ × ℝ`. -/
theorem pair_formula (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) (hkt : k < ⊤) (hM : S42.IsBridge n1 μ M)
    {G : Zz → ℝ≥0∞} {F1 F2 : SP → ℝ≥0∞} (hG : Measurable G) (hF1 : Measurable F1) (hF2 : Measurable F2) :
    k * ∫⁻ z in S41.quadrant, ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ)) *
        ∫⁻ v, G (z, len v) * (F1 (sl v.2) * F2 (sr v.2)) ∂S07.cornerLaw z =
      ∫⁻ z in S41.quadrant, ∫⁻ T in Ioi (0 : ℝ),
        G (z, T) * ((n1 z.1 T * ∫⁻ x, F1 x ∂M (z.1, T)) * (n1 z.2 T * ∫⁻ x, F2 x ∂M (z.2, T))) := by
  have hG' : Measurable fun q : Zz => (wC q.1)⁻¹ * G q := (measurable_wC.comp measurable_fst).inv.mul hG
  have hΦ : Measurable fun q : Zz × SP × SP => ((wC q.1.1)⁻¹ * G q.1) * (F1 q.2.1 * F2 q.2.2) :=
    (hG'.comp measurable_fst).mul ((hF1.comp measurable_snd.fst).mul (hF2.comp measurable_snd.snd))
  have h := lintegral_AA k hΦ
  rw [AA_eq_BB hn hμ hH hk hkt hM, lintegral_BB hn hM.meas hM.prob hG' hF1 hF2] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · congr 1
    refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_quadrant).2 (.of_forall fun z hz => ?_))
    have hm : Measurable fun v : S07.CornerPath => G (z, len v) * (F1 (sl v.2) * F2 (sr v.2)) :=
      (hG.comp (measurable_const.prodMk measurable_len)).mul
        ((hF1.comp (measurable_sl.comp measurable_snd)).mul (hF2.comp (measurable_sr.comp measurable_snd)))
    dsimp only
    simp only [mul_assoc (wC z)⁻¹]
    rw [lintegral_const_mul _ hm, ← mul_assoc, (wC_cancel hz).1]
  · refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_quadrant).2 (.of_forall fun z hz => ?_))
    refine lintegral_congr fun T => ?_
    dsimp only [rB]
    calc _ = (wC z * (wC z)⁻¹) * (G (z, T) * ((n1 z.1 T * ∫⁻ x, F1 x ∂M (z.1, T)) *
          (n1 z.2 T * ∫⁻ x, F2 x ∂M (z.2, T)))) := by ring
      _ = _ := by rw [(wC_cancel hz).2, one_mul]

/-! ## From `ℝ × ℝ` to functions on the two sides -/

def two (z : S07.Side → ℝ) : ℝ × ℝ := (z .left, z .right)
def back (p : ℝ × ℝ) (s : S07.Side) : ℝ := S07.coordinate s p

lemma back_two (z : S07.Side → ℝ) : back (two z) = z := by funext s; cases s <;> rfl

lemma measurable_two : Measurable two := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
lemma measurable_back : Measurable back := Measurable.of_eval fun s => by
  cases s
  · exact measurable_fst
  · exact measurable_snd

lemma prod_side {A : Type*} [CommMonoid A] (f : S07.Side → A) : ∏ s, f s = f .left * f .right := by
  have : (Finset.univ : Finset S07.Side) = {.left, .right} := rfl
  rw [this, Finset.prod_pair (by simp)]

lemma two_preserving : MeasurePreserving two volume volume := by
  refine ⟨measurable_two, ?_⟩
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply measurable_two (hs.prod ht)]
  have e : two ⁻¹' (s ×ˢ t) = univ.pi fun a : S07.Side => match a with | .left => s | .right => t := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩ a -
      cases a
      · exact h1
      · exact h2
    · intro h
      exact ⟨h .left (mem_univ _), h .right (mem_univ _)⟩
  rw [e, volume_pi_pi, prod_side]

lemma two_quadrant : two ⁻¹' S41.quadrant = univ.pi fun _ : S07.Side => Ioi (0 : ℝ) := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩ a -
    cases a
    · exact h1
    · exact h2
  · intro h
    exact ⟨h .left (mem_univ _), h .right (mem_univ _)⟩

lemma lintegral_two {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in univ.pi fun _ : S07.Side => Ioi (0 : ℝ), f (two z) = ∫⁻ p in S41.quadrant, f p := by
  rw [← two_quadrant]
  exact two_preserving.setLIntegral_comp_preimage measurableSet_quadrant hf

lemma lintegral_mix {Ψ : (S07.Side → ℝ) × S07.CornerPath → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ q, Ψ q ∂S42.cornerMix = ∫⁻ z in S41.quadrant, ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ)) *
      ∫⁻ v, Ψ (back z, v) ∂S07.cornerLaw z := by
  have hk : Measurable fun z : S07.Side → ℝ => (S07.cornerLaw (z .left, z .right)).map fun v => (z, v) :=
    measurable_mapk (κ := fun z : S07.Side → ℝ => S07.cornerLaw (two z)) (measurable_corner.comp measurable_two)
      (fun z => P165.cornerLaw_mass P149.L5_1_of _) (f := id) measurable_id
  have hw : Measurable fun z : S07.Side → ℝ => ENNReal.ofReal ((z .left + z .right) ^ (-2 : ℝ)) := by
    have h : Measurable fun z : S07.Side → ℝ => z .left + z .right :=
      (measurable_pi_apply S07.Side.left).add (measurable_pi_apply S07.Side.right)
    exact ENNReal.measurable_ofReal.comp (h.pow_const _)
  have hi : Measurable fun z : S07.Side → ℝ =>
      ∫⁻ q, Ψ q ∂(S07.cornerLaw (z .left, z .right)).map fun v => (z, v) :=
    (Measure.measurable_lintegral hΨ).comp hk
  rw [S42.cornerMix, Measure.lintegral_bind hk.aemeasurable hΨ.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw hi]
  have hf : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ)) *
      ∫⁻ v, Ψ (back z, v) ∂S07.cornerLaw z := by
    refine Measurable.mul (ENNReal.measurable_ofReal.comp ((measurable_fst.add measurable_snd).pow_const _)) ?_
    have h1 : Measurable fun z : ℝ × ℝ => (S07.cornerLaw z).map fun v => (back z, v) :=
      measurable_mapk measurable_corner (P165.cornerLaw_mass P149.L5_1_of)
        (f := fun p : (ℝ × ℝ) × S07.CornerPath => (back p.1, p.2))
        ((measurable_back.comp measurable_fst).prodMk measurable_snd)
    have h2 := (Measure.measurable_lintegral hΨ).comp h1
    have e : (fun z : ℝ × ℝ => ∫⁻ v, Ψ (back z, v) ∂S07.cornerLaw z) =
        fun z => ∫⁻ q, Ψ q ∂(S07.cornerLaw z).map fun v => (back z, v) :=
      funext fun z => (lintegral_map hΨ measurable_prodMk_left).symm
    rw [e]; exact h2
  rw [← lintegral_two hf]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, back_two]
  congr 1
  exact lintegral_map hΨ measurable_prodMk_left

lemma measurable_onLine : Measurable fun x : SP => S42.onLine x.val :=
  Measurable.of_eval fun u => measurable_ev u.toNNReal

lemma rt_toNNReal (u : ℝ) : (2 / Real.pi * u).toNNReal = rt u.toNNReal := by
  apply NNReal.coe_injective
  rw [rt_coe, Real.coe_toNNReal', Real.coe_toNNReal', mul_max_of_nonneg _ _ (by positivity), mul_zero]

lemma trunk_left (v : S07.CornerPath) : S42.trunkPath v .left = S42.onLine (sl v.2).val := by
  funext u
  change S07.sidePath v .left (2 / Real.pi * u).toNNReal = (v.2.val (rt u.toNNReal)).1
  rw [rt_toNNReal]; rfl

lemma trunk_right (v : S07.CornerPath) : S42.trunkPath v .right = S42.onLine (sr v.2).val := by
  funext u
  change S07.sidePath v .right (2 / Real.pi * u).toNNReal = (v.2.val (rt u.toNNReal)).2
  rw [rt_toNNReal]; rfl

/-- **`S42.Q11_pair`** from the product formula. -/
theorem Q11_pair_of (h1 : CriticalFK.S42.Q11_product) : CriticalFK.S42.Q11_pair := by
  intro n1 n3 c μ M hMa hμ hH hM
  obtain ⟨k, hk0, hkt, hk⟩ := h1 n1 n3 c hMa
  refine ⟨k⁻¹, ENNReal.inv_pos.2 hkt.ne, ENNReal.inv_lt_top.2 hk0, fun G F hG hF => ?_⟩
  have hn := hMa.meas1
  let F1 : SP → ℝ≥0∞ := fun x => F .left (S42.onLine x.val)
  let F2 : SP → ℝ≥0∞ := fun x => F .right (S42.onLine x.val)
  have hF1 : Measurable F1 := (hF .left).comp measurable_onLine
  have hF2 : Measurable F2 := (hF .right).comp measurable_onLine
  have hG' : Measurable fun q : Zz => G (back q.1, q.2) :=
    hG.comp ((measurable_back.comp measurable_fst).prodMk measurable_snd)
  have hpf := pair_formula hn hμ hH hk hkt hM hG' hF1 hF2
  have hΨ : Measurable fun q : (S07.Side → ℝ) × S07.CornerPath =>
      G (q.1, len q.2) * (F1 (sl q.2.2) * F2 (sr q.2.2)) :=
    (hG.comp (measurable_fst.prodMk (measurable_len.comp measurable_snd))).mul
      ((hF1.comp (measurable_sl.comp measurable_snd.snd)).mul (hF2.comp (measurable_sr.comp measurable_snd.snd)))
  have e1 : ∫⁻ q, G (q.1, (Real.pi / 2) * q.2.1.toReal) * ∏ s, F s (S42.trunkPath q.2 s) ∂S42.cornerMix =
      ∫⁻ z in S41.quadrant, ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ)) *
        ∫⁻ v, G (back z, len v) * (F1 (sl v.2) * F2 (sr v.2)) ∂S07.cornerLaw z := by
    rw [← lintegral_mix hΨ]
    refine lintegral_congr fun q => ?_
    rw [prod_side, trunk_left, trunk_right]
    rfl
  have hi : ∀ F : SP → ℝ≥0∞, Measurable F → Measurable fun p => ∫⁻ x, F x ∂M p := fun F hF =>
    (Measure.measurable_lintegral hF).comp hM.meas
  have hin : Measurable fun q : Zz => G (back q.1, q.2) * ((n1 q.1.1 q.2 * ∫⁻ x, F1 x ∂M (q.1.1, q.2)) *
      (n1 q.1.2 q.2 * ∫⁻ x, F2 x ∂M (q.1.2, q.2))) := by
    have m1 : Measurable fun q : Zz => (q.1.1, q.2) := measurable_fst.fst.prodMk measurable_snd
    have m2 : Measurable fun q : Zz => (q.1.2, q.2) := measurable_fst.snd.prodMk measurable_snd
    exact hG'.mul (((hn.comp m1).mul ((hi F1 hF1).comp m1)).mul ((hn.comp m2).mul ((hi F2 hF2).comp m2)))
  have e2 : ∫⁻ z in univ.pi fun _ : S07.Side => Ioi (0 : ℝ), ∫⁻ T in Ioi 0,
        G (z, T) * ∏ s, (n1 (z s) T * ∫⁻ x, F s (S42.onLine x.val) ∂M (z s, T)) =
      ∫⁻ z in S41.quadrant, ∫⁻ T in Ioi (0 : ℝ), G (back z, T) * ((n1 z.1 T * ∫⁻ x, F1 x ∂M (z.1, T)) *
        (n1 z.2 T * ∫⁻ x, F2 x ∂M (z.2, T))) := by
    rw [← lintegral_two hin.lintegral_prod_right']
    refine lintegral_congr fun z => lintegral_congr fun T => ?_
    rw [prod_side, back_two]
    rfl
  rw [e1, e2, ← hpf, ← mul_assoc, ENNReal.inv_mul_cancel hk0.ne' hkt.ne, one_mul]

end CriticalFK.P455

#print axioms CriticalFK.P455.Q11_bridge_of
#print axioms CriticalFK.P455.Q11_pair_of
