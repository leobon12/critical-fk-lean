import CriticalFK.P288Rise
import CriticalFK.P288Tail
import IGBlueprint.Lib.N7_2FinDT
import IGBlueprint.Lib.ExtWangWuLevelPath
import InteractingSLE.Spec.ZhanGT4.A1DualComap

/-! P288, 13: a space on which every sample is good, and the two gaps on it. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CriticalFK.P288

open IGBlueprint IGBlueprint.Lib InteractingSLE Geo Ito

/-- Everything which is used of the samples, for every sample. -/
structure Smp (k ρ : ℝ) {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (X : Ω → Stage) : Prop where
  hB : IsFilteredBrownianReal 𝓕 B P
  hBc : ∀ ω, Continuous (B · ω)
  mW : ∀ t, Measurable[𝓕 t] fun ω => (X ω).W t
  mV : ∀ s t, Measurable[𝓕 t] fun ω => (X ω).V s 0 t
  path : ∀ ω, IsIntegratedSLEPath k (Word.adjacent ρ ρ).xL (Word.adjacent ρ ρ).xR (Word.adjacent ρ ρ).ρL (Word.adjacent ρ ρ).ρR (fun t => (X ω).W t)
    (fun i t => (X ω).toDrive.left (Word.adjacent ρ ρ) i t) (fun i t => (X ω).toDrive.right (Word.adjacent ρ ρ) i t) (fun t => B t ω) ⊤
  fro : ∀ ω, (X ω).toDrive.frozen (.adjacent ρ ρ)
  gen : ∀ ω, (X ω).generated
  sim : ∀ ω, N2_8.SimpleStage (X ω)
  tr : ∀ ω, (X ω).toDrive.transports (.adjacent ρ ρ)
  top : ∀ ω, (X ω).life = ⊤

variable {k ρ : ℝ}

theorem exists_smp (hk : ordinary k) (hρ : -2 < ρ) : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (X : Ω → Stage),
    IsProbabilityMeasure P ∧ Measurable X ∧ P.map X = stageLaw k (.adjacent ρ ρ) ∧ Smp k ρ P 𝓕 B X := by
  have hl : (Word.adjacent ρ ρ).legal := ExtWangWuLevel.legal_adjacent hρ hρ
  have hr : (Word.adjacent ρ ρ).ready := N5_2.ready_of_legal hl
  have hS : IsStageLaw k (.adjacent ρ ρ) (stageLaw k (.adjacent ρ ρ)) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hl.1)
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hP, hB, haW, haL, haR, hpath⟩, hfg⟩, -, hlaw⟩ := hS
  have hae := N7_2Fin.ae_facts hk hr
  rw [← hlaw] at hae
  have hae' := ae_of_ae_map hXm.aemeasurable hae
  have hBc : ∀ᵐ ω ∂e.law, Continuous (B · ω) := hB.1.cont
  have hall := hpath.and (hae'.and hBc)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  let G : Set e.space := Nᶜ
  have hGm : MeasurableSet G := hNm.compl
  have hG : ∀ ω ∈ G, _ := fun ω hω => by_contra fun h => hω (hN h)
  have hG1 : e.law.restrict G = e.law := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]; simpa [G] using hN0
  let P' : Measure G := e.law.comap Subtype.val
  have hmap : P'.map Subtype.val = e.law := by
    rw [map_comap_subtype_coe hGm, hG1]
  have hval : Measurable (Subtype.val : G → e.space) := measurable_subtype_coe
  have hB' := InteractingSLE.ZhanGT4.A1Dual.isFilteredBrownianReal_comap hval hmap hB
  have hP' : IsProbabilityMeasure P' := by
    have : IsProbabilityMeasure (P'.map Subtype.val) := by rw [hmap]; exact hP
    exact (Measure.isProbabilityMeasure_map_iff hval.aemeasurable).1 this
  refine ⟨G, inferInstance, P', InteractingSLE.Coupling.filtrationComap F hval, fun t ω => B t ω.1, fun ω => X ω.1, hP', hXm.comp hval, ?_, ?_⟩
  · rw [← hlaw, ← hmap]; exact (Measure.map_map hXm hval).symm
  have had : ∀ Z : ℝ≥0 → e.space → ℝ, AdaptedBefore F (Drive.life ∘ (Stage.toDrive ∘ X)) Z → ∀ t : ℝ≥0, Measurable[(F t).comap (Subtype.val : G → e.space)] fun ω : G => Z t ω.1 := by
    intro Z hZ t A hA
    refine ⟨_, hZ t A hA, ?_⟩
    ext ω
    have h1 : (X ω.1).life = ⊤ := (hG ω.1 ω.2).2.1.2.2.2.2.2 hl
    show ((t : ℝ≥0∞) < (X ω.1).life ∧ Z t ω.1 ∈ A) ↔ Z t ω.1 ∈ A
    rw [h1]; simp
  exact {
    hB := hB'
    hBc := fun ω => (hG ω.1 ω.2).2.2
    mW := had _ haW
    mV := fun s t => by
      cases s
      · exact had _ (haL ⟨0, by simp [Word.adjacent]⟩) t
      · exact had _ (haR ⟨0, by simp [Word.adjacent]⟩) t
    path := fun ω => by
      have h1 : (X ω.1).life = ⊤ := (hG ω.1 ω.2).2.1.2.2.2.2.2 hl
      have h2 := (hG ω.1 ω.2).1
      change IsIntegratedSLEPath _ _ _ _ _ _ _ _ _ (X ω.1).life at h2
      rw [h1] at h2
      exact h2
    fro := fun ω => (hG ω.1 ω.2).2.1.1
    gen := fun ω => (hG ω.1 ω.2).2.1.2.1
    sim := fun ω => (hG ω.1 ω.2).2.1.2.2.1
    tr := fun ω => (hG ω.1 ω.2).2.1.2.2.2.2.1
    top := fun ω => (hG ω.1 ω.2).2.1.2.2.2.2.2 hl }

section
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {X : Ω → Stage}

/-- The equations of one sample. -/
theorem Smp.eqs (H : Smp k ρ P 𝓕 B X) (ω : Ω) : Eqs ρ ρ (X ω) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20⟩ := H.path ω
  have hf := H.fro ω
  let i0 : Fin (Word.adjacent ρ ρ).left.length := ⟨0, by simp [Word.adjacent]⟩
  let i1 : Fin (Word.adjacent ρ ρ).right.length := ⟨0, by simp [Word.adjacent]⟩
  have tt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ⊤ := fun t => ENNReal.coe_lt_top
  refine ⟨⟨H.gen ω, H.sim ω, H.top ω, hf.1, p1, H.tr ω, fun s => hf.2.1 s 0, fun s t => ?_⟩, fun s t ht => ?_, fun s t => ?_⟩
  · cases s
    · have : (X ω).V .left 0 t ≤ (X ω).W t := p8 t (tt t) i0
      simp only [Side.sign]; linarith
    · have : (X ω).W t ≤ (X ω).V .right 0 t := p9 t (tt t) i1
      simp only [Side.sign]; linarith
  · lift t to ℝ≥0 using ht
    cases s
    · have h1 : IntervalIntegrable (fun s : ℝ => ((X ω).W s.toNNReal - (X ω).V .left 0 s.toNNReal)⁻¹) volume 0 t := p11 t (tt t) i0
      refine (h1.const_mul (-2)).congr fun x _ => ?_
      show -2 * ((X ω).W x.toNNReal - (X ω).V .left 0 x.toNNReal)⁻¹ = 2 / ((X ω).V .left 0 x.toNNReal - (X ω).W x.toNNReal)
      rw [← neg_sub ((X ω).W x.toNNReal), div_neg, neg_mul, div_eq_mul_inv]
    · have h1 : IntervalIntegrable (fun s : ℝ => ((X ω).W s.toNNReal - (X ω).V .right 0 s.toNNReal)⁻¹) volume 0 t := p12 t (tt t) i1
      refine (h1.const_mul (-2)).congr fun x _ => ?_
      show -2 * ((X ω).W x.toNNReal - (X ω).V .right 0 x.toNNReal)⁻¹ = 2 / ((X ω).V .right 0 x.toNNReal - (X ω).W x.toNNReal)
      rw [← neg_sub ((X ω).W x.toNNReal), div_neg, neg_mul, div_eq_mul_inv]
  · cases s
    · have h1 : (X ω).V .left 0 t = 0 + ∫ s in (0 : ℝ)..t, 2 / ((X ω).V .left 0 s.toNNReal - (X ω).W s.toNNReal) := p14 t (tt t) i0
      rw [h1, zero_add]
    · have h1 : (X ω).V .right 0 t = 0 + ∫ s in (0 : ℝ)..t, 2 / ((X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal) := p15 t (tt t) i1
      rw [h1, zero_add]

/-- The gaps are positive at almost all times. -/
theorem Smp.pos_ae (H : Smp k ρ P 𝓕 B X) (ω : Ω) (s : Side) : ∀ᵐ u : ℝ, 0 < u → 0 < gap (X ω) s u.toNNReal := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20⟩ := H.path ω
  let i0 : Fin (Word.adjacent ρ ρ).left.length := ⟨0, by simp [Word.adjacent]⟩
  let i1 : Fin (Word.adjacent ρ ρ).right.length := ⟨0, by simp [Word.adjacent]⟩
  have hs := (H.eqs ω).sgn s
  have h0 : volume {u : ℝ | 0 ≤ u ∧ (u.toNNReal : ℝ≥0∞) < ⊤ ∧ (X ω).W u.toNNReal = (X ω).V s 0 u.toNNReal} = 0 := by
    cases s
    · exact p16 i0
    · exact p17 i1
  rw [ae_iff]
  refine measure_mono_null (fun u hu => ?_) h0
  simp only [mem_ofPred_eq, Classical.not_imp, not_lt] at hu
  refine ⟨hu.1.le, ENNReal.coe_lt_top, ?_⟩
  have h1 : gap (X ω) s u.toNNReal = 0 := le_antisymm hu.2 (hs _)
  rw [gap, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 fun e => by simpa [e] using sign_sq s
  · linarith

/-- The driving equation in terms of the gaps. -/
theorem Smp.gap_eq (H : Smp k ρ P 𝓕 B X) (ω : Ω) (s : Side) (t : ℝ≥0) : gap (X ω) s t = -s.sign * Real.sqrt k * B t ω +
    (∫ u in (0 : ℝ)..t, (2 + ρ) / gap (X ω) s u.toNNReal) + ∫ u in (0 : ℝ)..t, -ρ / gap (X ω) s.opp u.toNNReal := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20⟩ := H.path ω
  have hE := H.eqs ω
  have hW : (X ω).W t = Real.sqrt k * B t ω + (∫ s in (0 : ℝ)..t, ρ / ((X ω).W s.toNNReal - (X ω).V .left 0 s.toNNReal)) +
      ∫ s in (0 : ℝ)..t, ρ / ((X ω).W s.toNNReal - (X ω).V .right 0 s.toNNReal) := by
    have h1 := p13 t ENNReal.coe_lt_top
    have e1 : (∑ i : Fin (Word.adjacent ρ ρ).left.length, ∫ s in (0 : ℝ)..t, (Word.adjacent ρ ρ).ρL i / ((X ω).W s.toNNReal - (X ω).toDrive.left (Word.adjacent ρ ρ) i s.toNNReal)) =
        ∫ s in (0 : ℝ)..t, ρ / ((X ω).W s.toNNReal - (X ω).V .left 0 s.toNNReal) := Fin.sum_univ_one _
    have e2 : (∑ i : Fin (Word.adjacent ρ ρ).right.length, ∫ s in (0 : ℝ)..t, (Word.adjacent ρ ρ).ρR i / ((X ω).W s.toNNReal - (X ω).toDrive.right (Word.adjacent ρ ρ) i s.toNNReal)) =
        ∫ s in (0 : ℝ)..t, ρ / ((X ω).W s.toNNReal - (X ω).V .right 0 s.toNNReal) := Fin.sum_univ_one _
    rw [e1, e2] at h1
    exact h1
  have hV := hE.eqV s t
  -- all integrals in terms of `2 / (V - W)`
  have c : ∀ (s : Side) (c : ℝ), (∫ u in (0 : ℝ)..t, c / gap (X ω) s u.toNNReal) = c * s.sign / 2 * (X ω).V s 0 t := fun s c => by
    rw [hE.eqV s t, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hσ := sign_sq s
    have hσ0 : s.sign ≠ 0 := fun e => by simpa [e] using hσ
    simp only [gap]
    by_cases h0 : (X ω).V s 0 u.toNNReal - (X ω).W u.toNNReal = 0
    · simp [h0]
    · field_simp
      linear_combination (-c) * hσ
  have c' : ∀ s : Side, (∫ u in (0 : ℝ)..t, ρ / ((X ω).W u.toNNReal - (X ω).V s 0 u.toNNReal)) = -(ρ / 2) * (X ω).V s 0 t := fun s => by
    rw [hE.eqV s t, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    show ρ / ((X ω).W u.toNNReal - (X ω).V s 0 u.toNNReal) = -(ρ / 2) * (2 / ((X ω).V s 0 u.toNNReal - (X ω).W u.toNNReal))
    rw [← neg_sub ((X ω).V s 0 u.toNNReal), div_neg]; ring
  rw [c, c, gap, hW, c', c']
  cases s <;> simp only [Side.sign, Side.opp] <;> ring

/-- **Each gap has the uniform bound.** -/
theorem Smp.bes (H : Smp k ρ P 𝓕 B X) (hk3 : 3 < k) (hk4 : k ≤ 4) (hρ : ρ = (k - 6) / 2) (s : Side) :
    Bes P 𝓕 B (fun t ω => gap (X ω) s t) (fun t ω => gap (X ω) s.opp t) (-s.sign * Real.sqrt k) (2 + ρ) (-ρ) := by
  have mg : ∀ s t, Measurable[𝓕 t] fun ω => gap (X ω) s t := fun s t => ((H.mV s t).sub (H.mW t)).const_mul _
  have ig : ∀ ω (s : Side) (c : ℝ) (t : ℝ), 0 ≤ t → IntervalIntegrable (fun u : ℝ => c / gap (X ω) s u.toNNReal) volume 0 t := fun ω s c t ht => by
    refine (((H.eqs ω).int s t ht).const_mul (c * s.sign / 2)).congr fun u _ => ?_
    have hσ := sign_sq s
    have hσ0 : s.sign ≠ 0 := fun e => by simpa [e] using hσ
    simp only [gap]
    by_cases h0 : (X ω).V s 0 u.toNNReal - (X ω).W u.toNNReal = 0
    · simp [h0]
    · field_simp
      linear_combination c * hσ
  refine ⟨H.hB, H.hBc, fun ω => (H.eqs ω).toReg.cgap s, fun ω => (H.eqs ω).toReg.cgap _, mg s, mg _, fun t ω => (H.eqs ω).sgn s t, fun t ω => (H.eqs ω).sgn _ t,
    fun ω => H.pos_ae ω _, by linarith, by linarith, fun ω => ig ω s _, fun ω => ig ω _ _, fun t => ?_, fun ω t => H.gap_eq ω s t, fun θ h1 h2 => ?_⟩
  · have e1 : (fun ω => ∫ u in (0 : ℝ)..t, -ρ / gap (X ω) s.opp u.toNNReal) = fun ω => -ρ * s.opp.sign / 2 * (X ω).V s.opp 0 t := by
      funext ω
      rw [(H.eqs ω).eqV s.opp t, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hσ := sign_sq s.opp
      have hσ0 : s.opp.sign ≠ 0 := fun e => by simpa [e] using hσ
      simp only [gap]
      by_cases h0 : (X ω).V s.opp 0 u.toNNReal - (X ω).W u.toNNReal = 0
      · simp [h0]
      · field_simp
        linear_combination ρ * hσ
    rw [e1]
    exact (H.mV s.opp t).const_mul _
  · rw [mul_pow, neg_sq, pow_two s.sign, sign_sq, one_mul, Real.sq_sqrt (by linarith), hρ]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4 - k) (by linarith : 0 ≤ 1 - θ), mul_nonneg (by linarith : 0 ≤ θ - 20 / 21) (by linarith : (0 : ℝ) ≤ θ - 20 / 21)]

end

end CriticalFK.P288
