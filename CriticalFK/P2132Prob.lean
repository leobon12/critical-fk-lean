import CriticalFK.P2132Defs
import CriticalFK.P2046Late

/-! P2132: from almost every sample to most charts of one large size. `up_to`: general; `sep_likely`: the distance of the rows; the bad event is read from the raw block. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2132
open I01 P1856 P2051

/-- **From samples to charts**, with a constant N which depends on the sample. -/
theorem up_to (C : Case) (bound : ℕ) {B : ℕ → ℕ → Set (C.Ω × MosaicMarks)} (hm : ∀ N j, MeasurableSet (B N j)) (hanti : ∀ j, Antitone fun N => B N j)
    (hz : ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∃ N, ∀ᶠ j in atTop, s ∉ B N j) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∃ N, ∀ᶠ j in atTop, C.stage bound j (B N j) ≤ θ := by
  have hS := P2046.case_stable C bound
  set S := stableChartEvent C.x.primary C.c bound
  set ν := C.law
  have h3 : θ / 3 ≠ 0 := (ENNReal.div_pos hθ (by norm_num)).ne'
  let A : ℕ → Set (C.Ω × MosaicMarks) := fun N => ⋂ J : ℕ, ⋃ j ≥ J, B N j
  have hA : ∀ N s, s ∈ A N ↔ ¬ ∀ᶠ j in atTop, s ∉ B N j := fun N s => by
    simp only [A, mem_iInter, mem_iUnion, eventually_atTop, exists_prop]
    push Not; rfl
  have mA : ∀ N, MeasurableSet (A N) := fun N => .iInter fun J => .iUnion fun j => .iUnion fun _ => hm N j
  have aA : Antitone A := fun N N' h s hs => by
    rw [hA] at hs ⊢
    exact fun h1 => hs (h1.mono fun j hj hs' => hj (hanti j h hs'))
  have hfin : ν.restrict S univ ≠ ∞ := by rw [Measure.restrict_apply_univ]; exact hS.fin
  have hnull : ν.restrict S (⋂ N, A N) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (hz.mono fun s ⟨N, hN⟩ hs => ?_)
    exact (hA N s).1 (mem_iInter.1 hs N) hN
  have hlim := tendsto_measure_iInter_atTop (μ := ν.restrict S) (fun N => (mA N).nullMeasurableSet) aA
    ⟨0, ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))⟩
  rw [hnull] at hlim
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hlim).2 _ (pos_iff_ne_zero.2 h3)).exists
  refine ⟨N, ?_⟩
  have v := hS.vanish (C := fun j => B N j \ A N) (fun j => ((hm N j).diff (mA N)).nullMeasurableSet) (.of_forall fun s => by
    by_cases hs : s ∈ A N
    · exact .of_forall fun j hj => hj.2 hs
    · have := hs
      rw [hA, not_not] at this
      exact this.mono fun j hj h => hj h.1) h3
  filter_upwards [v, (tendsto_order.1 hS.outside).2 _ (pos_iff_ne_zero.2 h3)] with j a b
  have e : θ / 3 + (θ / 3 + θ / 3) = θ := by rw [← add_assoc]; exact ENNReal.add_thirds θ
  rw [← e]
  refine (measure_mono (t := (B N j \ A N) ∪ A N) fun s hs => ?_).trans ((measure_union_le _ _).trans (add_le_add a ((hS.stage_le j (A N)).trans (add_le_add hN.le b.le))))
  by_cases h : s ∈ A N
  exacts [.inr h, .inl ⟨hs, h⟩]

/-- A scene of the case is `Fit` on the event of its chart, up to a null set. -/
theorem fit_ae (C : Case) (bound : ℕ) : ∀ᵐ s ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∀ᶠ j in atTop, (C.scene j s).Fit :=
  (ae_allCharts C.x.primary C.c _).1 (P2046.fit_ae C) bound

theorem SepLines.mono {S : Scene} {ρ ρ' : ℝ} (h : ρ' ≤ ρ) (hP : 0 ≤ S.real.scale) (H : SepLines S ρ) : SepLines S ρ' := fun k y q σ w w' h1 h2 h3 =>
  (mul_le_mul_of_nonneg_right h hP).trans (H k y q σ w w' h1 h2 h3)

/-- The distance of the rows is seen in the data. -/
theorem SepLines.of_data {S S' : Scene} {ρ : ℝ} (hF : S.Fit) (hF' : S'.Fit) (hP : Plain S) (hP' : Plain S') (hd : S.data = S'.data)
    (hs : S.real.scale = S'.real.scale) (H : SepLines S ρ) : SepLines S' ρ := fun k y q σ w w' h1 h2 h3 => by
  rw [← hs]
  exact H k y q σ w w' ((line_iff hF hF' hP hP' hd k y q σ w).2 h1) ((line_iff hF hF' hP hP' hd k y q σ w').2 h2) h3

/-- **The rows of most charts of one large size are apart**, if they are at almost every sample. -/
theorem sep_likely (C : Case) (hC : PlainCase C) (bound : ℕ)
    (H : ∀ᵐ s ∂C.law, s ∈ stableChartEvent C.x.primary C.c bound → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, SepLines (C.scene j s) ρ) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, C.stage bound j {s | (C.scene j s).Fit ∧ ¬ SepLines (C.scene j s) ρ} ≤ θ := by
  let ρ : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1)
  have hρ : ∀ N, 0 < ρ N := fun N => Nat.one_div_pos_of_nat
  have hsc : ∀ᶠ j in atTop, 0 ≤ C.x.primary.scale j := (scale_tendsto C).eventually_ge_atTop 0
  let D : ℕ → ℕ → Set Data := fun N j => {d | 0 ≤ C.x.primary.scale j ∧ ∃ S : Scene, S.Fit ∧ Plain S ∧ S.data = d ∧ S.real.scale = C.x.primary.scale j ∧ ¬ SepLines S (ρ N)}
  let B : ℕ → ℕ → Set (C.Ω × MosaicMarks) := fun N j => {s | (C.scene j s).data ∈ D N j}
  have hd : ∀ j, Measurable fun s => (C.scene j s).data := fun j => measurable_fst.comp (P2046.raw_measurable C j)
  have hS := P2046.case_stable C bound
  have anti : ∀ j, Antitone fun N => B N j := fun j N N' hle s hs => by
    obtain ⟨h0, S, h1, h2, h3, h4, h5⟩ : (C.scene j s).data ∈ D N' j := hs
    have : (C.scene j s).data ∈ D N j := ⟨h0, S, h1, h2, h3, h4, fun h6 => h5 (h6.mono (Nat.one_div_le_one_div hle) (h4 ▸ h0))⟩
    exact this
  obtain ⟨N, hN⟩ := up_to C bound (B := B) (fun N j => hd j (MeasurableSet.of_discrete)) anti (by
    filter_upwards [fit_ae C bound, ae_restrict_of_ae H, ae_restrict_mem₀ hS.null] with s h1 h2 h3
    obtain ⟨r, hr, h4⟩ := h2 h3
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, ?_⟩
    filter_upwards [h1, h4] with j a b
    rintro ⟨h0, S, h1, h2, h3, h4, h5⟩
    exact h5 ((b.mono hN.le h0).of_data a h1 hC h2 h3.symm h4.symm)) hθ
  refine ⟨ρ N, hρ N, ?_⟩
  filter_upwards [hN, hsc] with j a b
  refine (measure_mono (t := B N j) fun s hs => ?_).trans a
  have : (C.scene j s).data ∈ D N j := ⟨b, C.scene j s, hs.1, hC, rfl, rfl, hs.2⟩
  exact this

end CriticalFK.P2132
