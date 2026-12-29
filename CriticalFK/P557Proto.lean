import CriticalFK.P557Test

/-! P557: the bad event of a ring. Not bad at a shell gives a good ring; at the prototype it has probability at most ε. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P557
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P571

/-- The lower length profile of the test q is at most 1/4. -/
def badSet (q : ℕ) : Set LocalProfiles := {v | (v q).2.1 ≤ 1/4}

theorem badSet_measurable (q : ℕ) : MeasurableSet (badSet q) :=
  measurableSet_le ((measurable_pi_apply q).snd.fst) measurable_const

variable {c₀ c₁ c : RegionCode} {k₀ : ℕ}

theorem moved_component {z a : ℂ} {v : ℕ → (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞)} {q : ℕ} {t : ℝ≥0∞}
    (h : t < (movedTest z a v q).2.1) : ∃ q', TestInto z a (testCode q) (testCode q') ∧ t < (v q').2.1 := by
  unfold movedTest at h
  simp only [Prod.snd_iSup, Prod.fst_iSup] at h
  obtain ⟨q', h1⟩ := lt_iSup_iff.1 h
  obtain ⟨h2, h3⟩ := lt_iSup_iff.1 h1
  exact ⟨q', h2, h3⟩

section
variable {Ω : Type} [MeasurableSpace Ω]

theorem RingTest.good (h : RingTest c₀ c₁ c k₀) {x : RawSurfaceData Ω} {T : CostUnits} {d : GridCode}
    (hr : 0 < (ringAt d).radius) {ω : Ω} (hs : movedProfiles ((ringAt d).center - (ringAt d).radius * 10)
      (ringAt d).radius protoBand (surfaceProfiles .sphere x T ω) 0 ∉ badSet (portTest c₀ c₁ c)) :
    GoodRing x T ω (ringAt d).center (ringAt d).radius := by
  have h1 : 1/4 < (movedProfiles ((ringAt d).center - (ringAt d).radius * 10)
      (ringAt d).radius protoBand (surfaceProfiles .sphere x T ω) 0 (portTest c₀ c₁ c)).2.1 := not_le.1 hs
  unfold movedProfiles at h1
  rw [supportCoordinate_exact _ _ h.support] at h1
  obtain ⟨q, h2, h3⟩ := moved_component h1
  exact ⟨q, h.moved hr h2, h3⟩

/-- Extremal length for a multiple of the area. -/
theorem extremalLength_smul {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (A : Measure X) {b : ℝ}
    (hb : 0 < b) (Γ : Set (S15.Curve X)) :
    S15.extremalLength A Γ ≤ ENNReal.ofReal b * S15.extremalLength (ENNReal.ofReal b • A) Γ := by
  have h0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
  have ht : ENNReal.ofReal b ≠ ∞ := ENNReal.ofReal_ne_top
  have he : ∀ ρ : X → ℝ≥0∞, S15.energy (ENNReal.ofReal b • A) ρ = ENNReal.ofReal b * S15.energy A ρ := fun ρ => by
    simp only [S15.energy, lintegral_smul_measure, smul_eq_mul]
  refine iSup₂_le fun ρ hρ => ?_
  have h1 : AdmissibleDensity (ENNReal.ofReal b • A) ρ :=
    ⟨hρ.1, by rw [he]; exact ENNReal.mul_pos h0 hρ.2.1.ne', by rw [he]; exact ENNReal.mul_lt_top ht.lt_top hρ.2.2⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (le_iSup₂ (f := fun (ρ : X → ℝ≥0∞)
    (_ : AdmissibleDensity (ENNReal.ofReal b • A) ρ) => (⨅ γ ∈ Γ, lineIntegral ρ γ)^2 /
      S15.energy (ENNReal.ofReal b • A) ρ) ρ h1) (ENNReal.ofReal b))
  rw [he, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ h0 ht]

/-- Values of the test are at least the extremal length of the prototype annulus divided by the unit. -/
theorem RingTest.value_ge (h : RingTest c₀ c₁ c k₀) (x : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) (j : ℕ)
    (hT : 0 < T.length 0 j) :
    (rawPrototype x).measurement j ω ≤
      ENNReal.ofReal (T.length 0 j) * (surfaceValues .sphere x T j ω 0 (portTest c₀ c₁ c) k₀).2 := by
  rw [P515.rawPrototype_measurement]
  refine le_trans ?_ (extremalLength_smul S15.roundArea hT _)
  refine P30.comparison' _ fun γ hγ => ?_
  exact h.crosses x ω j hγ

theorem liminf_measure_le {μ : Measure Ω} {A : ℕ → Set Ω} {t : ℝ≥0∞} (h : ∀ᶠ j in atTop, μ (A j) ≤ t) :
    μ {ω | ∀ᶠ j in atTop, ω ∈ A j} ≤ t := by
  have h1 : {ω | ∀ᶠ j in atTop, ω ∈ A j} = ⋃ n : ℕ, ⋂ j ≥ n, A j := by
    ext ω; simp [eventually_atTop]
  have hm : Monotone fun n : ℕ => ⋂ j ≥ n, A j := fun m n hmn =>
    iInter₂_mono' fun j hj => ⟨j, hmn.trans hj, Subset.rfl⟩
  rw [h1, hm.measure_iUnion]
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine iSup_le fun n => ?_
  exact (measure_mono (iInter₂_subset (max n N) (le_max_left _ _))).trans (hN _ (le_max_right _ _))

/-- Failure at the prototype. -/
theorem RingTest.proto_bad (h : RingTest c₀ c₁ c k₀) {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x)
    {T : CostUnits} (hT : ∀ j, 0 < T.length 0 j) (hl : HasSurfaceLimits x T) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hq : ∀ᶠ j in atTop, T.length 0 j ≤ (rawPrototype x).quantile ε j) :
    x.primary.law {ω | (surfaceProfiles .sphere x T ω 0 (portTest c₀ c₁ c)).2.1 ≤ 1/4} ≤ ENNReal.ofReal ε := by
  set q := portTest c₀ c₁ c
  let A : ℕ → Set Ω := fun j => {ω | (rawPrototype x).measurement j ω ≤ ENNReal.ofReal (T.length 0 j / 2)}
  have hA : ∀ᶠ j in atTop, x.primary.law (A j) ≤ ENNReal.ofReal ε := by
    filter_upwards [hq] with j hj
    obtain ⟨hP, hm, -⟩ := P515.D8_3_prototype_realized_of Ω x hx
    have h2 := P345.lowerQuantile_le_iff (P := (rawPrototype x).law) (hm j).1 (hm j).2 h0 h1 (T.length 0 j / 2)
    by_contra h3
    rw [P515.rawPrototype_law hx] at h2
    have h4 := h2.2 (not_le.1 h3).le
    have h5 : (rawPrototype x).quantile ε j = lowerQuantile x.primary.law ((rawPrototype x).measurement j) ε := by
      rw [S15.Prototype.quantile, P515.rawPrototype_law hx]
    have := hT j
    rw [h5] at hj; linarith
  refine le_trans (measure_mono_ae ?_) (liminf_measure_le hA)
  filter_upwards [(hl .sphere).2.2.1 (by decide)] with ω ⟨v, hv⟩ hω
  have h2 : Tendsto (fun j => (surfaceValues .sphere x T j ω 0 q k₀).2) atTop (𝓝 (v 0 q k₀).2) :=
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hv 0) q) k₀).snd_nhds
  have h3 : (v 0 q k₀).2 ≤ 1/4 := by
    rw [← h2.liminf_eq]
    exact (le_iSup (fun k => liminf (fun j => (surfaceValues .sphere x T j ω 0 q k).2) atTop) k₀).trans hω
  have h4 : (1/4 : ℝ≥0∞) < 1/2 := by
    rw [one_div, one_div]; exact ENNReal.inv_lt_inv.2 (by norm_num)
  filter_upwards [h2.eventually (gt_mem_nhds (h3.trans_lt h4))] with j hj
  refine (h.value_ge x T ω j (hT j)).trans ?_
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (hT j).le, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← one_div]
  gcongr

end
end CriticalFK.P557
