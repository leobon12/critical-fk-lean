import CriticalFK.P32HeightClock

/-! Cauchy scaling induces half-stable scaling of the ladder heights. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.HeightClock
open MoT.Lev
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
  {ℓ : ℝ≥0 → Ω → ℝ≥0} {𝓕 : Filtration ℝ≥0 mΩ}

def height (X : ℝ≥0 → Ω → ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (v : ℝ≥0) (ω : Ω) : ℝ :=
  -X (invR (path ℓ ω) v) ω

lemma height_levy (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path X ω)) X (1 / 2) ℓ P) :
    IsLevy (height X ℓ) P := by
  have hp : Measurable (fun z : ℝ × ℝ => -z.2) := measurable_snd.neg
  refine ⟨fun t => (hℓ.levy.meas t).snd.neg, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hℓ.levy.zero] with ω h
    have h2 := congrArg Prod.snd h
    simpa only [height, Prod.snd_zero, neg_eq_zero] using h2
  · intro n t ht
    exact ((hℓ.levy.indep n t ht).comp (fun _ z => -z.2) fun _ => hp).congr
      fun i => .of_forall fun ω => by simp [height]; ring
  · intro s t hst
    refine MoT.S32L1A.ident_congr ((hℓ.levy.stat s t hst).comp hp) ?_ ?_
    · exact .of_forall fun ω => by simp only [Function.comp_def, Prod.snd_sub, height]; ring
    · exact .of_forall fun ω => rfl
  · filter_upwards [hℓ.levy.cadlag] with ω h
    exact h.continuous_comp (continuous_snd.neg)

lemma heightCode_ae (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path X ω)) X (1 / 2) ℓ P) (v : ℝ≥0) :
    (fun ω => heightCode (1 / 2) v (path X ω)) =ᵐ[P] height X ℓ v := by
  filter_upwards [RecordPath.ae_good hX hm hLaw, CauchyRecords.ae_unbounded hX hm hLaw,
    hℓ.clock, hℓ.gaps (by norm_num), MoT.Pf.S02_B6b.ae_invR_zero hℓ] with ω hx hb hc hg h0
  exact heightCode_eq (by norm_num) hx hb hc hg h0 v

lemma height_scale (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path X ω)) X (1 / 2) ℓ P)
    {d : ℝ≥0} (hd : 0 < d) (v : ℝ≥0) :
    IdentDistrib (fun ω => (d : ℝ) ^ 2 * height X ℓ (v / d) ω) (height X ℓ v) P P := by
  have hc : 0 < d ^ 2 := pow_pos hd _
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => (d ^ 2 : ℝ≥0) * X ((d ^ 2)⁻¹ * t) ω
  have hY := CauchyRegularity.levy_rescale hX (d ^ 2 : ℝ≥0) (inv_pos.2 hc)
  have hmY : ∀ t, Measurable (Y t) := fun t => (hm _).const_mul _
  have hYL := CauchyRegularity.scale_law hLaw hc
  have hid := (CauchyRegularity.scale_ident hX hLaw hc).comp (measurable_heightCode (1 / 2) v)
  refine MoT.S32L1A.ident_congr hid ?_ (heightCode_ae hX hm hLaw hℓ v)
  filter_upwards [RecordPath.ae_good hX hm hLaw, RecordPath.ae_good hY hmY hYL,
    CauchyRecords.ae_unbounded hY hmY hYL, hℓ.clock, hℓ.gaps (by norm_num),
    MoT.Pf.S02_B6b.ae_invR_zero hℓ] with ω hx hy hb hclk hgap h0
  have hF : ((fun t => (d ^ 2)⁻¹ * t) ⁻¹' infSet (path X ω)) = infSet (path Y ω) := by
    rw [show infSet (path Y ω) = (fun t => d ^ 2 * t) '' infSet (path X ω) from
      (CauchyRegularity.scale_record_set hx.cadlag hc hc).symm]
    ext t
    constructor
    · intro ht
      exact ⟨(d ^ 2)⁻¹ * t, ht, mul_inv_cancel_left₀ hc.ne' t⟩
    · rintro ⟨u, hu, rfl⟩
      simpa only [mem_preimage, inv_mul_cancel_left₀ hc.ne'] using hu
  let k : ℝ≥0 → ℝ≥0 := fun t => d * ℓ ((d ^ 2)⁻¹ * t) ω
  have hk : IsClock (infSet (path Y ω)) k := by
    rw [← hF]
    exact clock_scale hclk hd (inv_pos.2 hc)
  have hfactor : ((((d ^ 2)⁻¹) ^ (1 / 2 : ℝ))⁻¹ : ℝ≥0) = d := by
    rw [NNReal.inv_rpow, inv_inv, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    norm_num
  have hkg : GapClock (1 / 2) (infSet (path Y ω)) k := by
    have hh := MoT.S15A1.gapClock_dil (inv_pos.2 hc) hgap
    rwa [hF, hfactor] at hh
  have hki (u : ℝ≥0) : invR k u = d ^ 2 * invR (path ℓ ω) (u / d) := by
    rw [show k = (fun t => d * path ℓ ω ((d ^ 2)⁻¹ * t)) from rfl,
      invR_scale hclk.top hd (inv_pos.2 hc), inv_inv]
  have hk0 : invR k 0 = 0 := by rw [hki, zero_div, h0, mul_zero]
  change heightCode (1 / 2) v (path Y ω) = _
  rw [heightCode_eq (by norm_num) hy hb hk hkg hk0, hki]
  simp only [path, Y, height, inv_mul_cancel_left₀ hc.ne', NNReal.coe_pow]
  ring

lemma height_stable (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path X ω)) X (1 / 2) ℓ P) :
    IsStable (1 / 2) (height X ℓ) P := by
  refine ⟨height_levy hℓ, fun t ht => ?_⟩
  have hh := height_scale hX hm hLaw hℓ (inv_pos.2 ht) 1
  norm_num only [show (-1 / (1 / 2 : ℝ)) = (-2 : ℝ) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ (t : ℝ)), Real.rpow_two]
  simpa only [one_div, inv_inv, NNReal.coe_inv, inv_pow] using hh

#print axioms height_stable
end CriticalFK.P32.HeightClock
