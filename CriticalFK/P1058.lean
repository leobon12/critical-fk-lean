import CriticalFK.P1058Lift
import CriticalFK.P1058Thin
import CriticalFK.P1058Sob
import CriticalFK.P615Plan
import CriticalFK.P615Bound

/-! P1058: `P615.Gap8`, from depth `n` to depth `n+1`. Everything which the deterministic statement `E2_next` asks for holds on Borel sets of
cores which have full measure for all perimeters at once. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1058
open S49 ST3 P615

theorem measurable_per : Measurable per :=
  ((Measure.measurable_coe MeasurableSet.univ).comp (P601.measurable_circleLen.comp measurable_fst)).ennreal_toReal

theorem ae_per : ∀ᵐ y ∂coreLaw 1, per y = 1 := by
  have hs : SFinite (discLaw 2 1) := (P601.E1_marks_of 1 one_pos).1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (P601.E1_marks_of 1 one_pos).2.1] with y hy
  show (circleLen 2 y.1 univ).toReal = 1
  rw [hy.1.2.1]; simp

/-- **One Borel set for all perimeters**, for a property which does not see constants. -/
theorem exists_full {P : Core → Prop} (hP : ∀ c y, P y → P (shiftCore c y)) (h1 : ∀ᵐ y ∂coreLaw 1, P y) :
    ∃ E, Full E ∧ ∀ y ∈ E, P y := by
  obtain ⟨N, hN, mN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  let F : Core → Core := fun y => shiftCore (-Real.log (per y)) y
  have mF : Measurable F := measurable_shiftCore_pair.comp ((Real.measurable_log.comp measurable_per).neg.prodMk measurable_id)
  have mE : MeasurableSet (F ⁻¹' Nᶜ) := mF mN.compl
  refine ⟨F ⁻¹' Nᶜ, ⟨mE, fun l hl => ?_⟩, fun y hy => ?_⟩
  · have e := coreLaw_scale one_pos hl
    rw [mul_one] at e
    rw [e]
    refine Measure.ae_smul_measure ((ae_map_iff (measurable_shiftCore _).aemeasurable mE).2 ?_) _
    have h2 : ∀ᵐ y ∂coreLaw 1, y ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [h2, ae_per] with y hy hp
    show shiftCore (-Real.log (per (shiftCore (Real.log l) y))) (shiftCore (Real.log l) y) ∈ Nᶜ
    rw [per_shift, hp, mul_one, Real.log_exp, shiftCore_back]; exact hy
  · have h3 : P (F y) := not_not.1 fun hh => hy (hN hh)
    have h4 := hP (-(-Real.log (per y))) _ h3
    rwa [show shiftCore (-(-Real.log (per y))) (F y) = y from shiftCore_back _ _] at h4

/-- All loops around the mark can be cut at all their points. -/
def Cuts (y : Core) : Prop := ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) →
  ∀ p ∈ flat (occurrenceLoop i).trace, ∃ O I, LoopHole pWin (pt 1) y.1 y.2 (occurrenceLoop i) p O I

theorem cuts_shift {y : Core} (H : Cuts y) (c : ℝ) (hd : ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) →
    ∃ n : ℕ, (y.2, occurrenceLoop i) ∈ aroundAt n) : Cuts (shiftCore c y) := by
  intro i hi p hp
  obtain ⟨O, I, h⟩ := H i hi p hp
  obtain ⟨n, hn⟩ := hd i hi
  have h1 : Hole n y (occurrenceLoop i) p O I := ⟨⟨i, rfl⟩, hn, h⟩
  exact ⟨_, _, (hole_shift h1 c).2.2⟩

/-- What is needed of the surface. -/
structure Fine (𝒞 : Set (Set ℂ)) (y : Core) : Prop where
  disj : y.2.IsSimpleDisjoint
  fin : ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) → ∃ n : ℕ, (y.2, occurrenceLoop i) ∈ aroundAt n
  cuts : Cuts y
  rem : ∀ i : Occurrence y.2, flat (occurrenceLoop i).trace ∈ 𝒞
  thin : ∀ i : Occurrence y.2, S15O1.IsThin pWin (flat (occurrenceLoop i).trace)
  sob : NegSobolev (1 / 8) y.1

theorem Fine.shift {𝒞 : Set (Set ℂ)} (c : ℝ) (y : Core) (h : Fine 𝒞 y) : Fine 𝒞 (shiftCore c y) :=
  ⟨h.disj, h.fin, cuts_shift h.cuts c h.fin, h.rem, h.thin, sob_shift h.sob c⟩

/-- Every loop around the mark is counted at some depth. -/
theorem finite_depth {Γ : LoopCollection} (h : counting around Γ = Measure.sum fun n => counting (aroundAt n) Γ)
    (i : Occurrence Γ) (hi : S08.surroundsZero (occurrenceLoop i)) : ∃ n : ℕ, (Γ, occurrenceLoop i) ∈ aroundAt n := by
  have : PolishSpace Loop := loop_polish
  by_contra hn
  push Not at hn
  set L := occurrenceLoop i
  have mS : MeasurableSet ({L} : Set Loop) := measurableSet_singleton L
  have h1 := congrArg (fun μ : Measure Loop => μ {L}) h
  simp only [Measure.sum_apply _ mS] at h1
  have h2 : ∀ n, counting (aroundAt n) Γ {L} = 0 := fun n => by
    rw [counting, Measure.restrict_apply mS]
    have : ({L} : Set Loop) ∩ {K | (Γ, K) ∈ aroundAt n} = ∅ := by
      ext K; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hK⟩; exact hn n hK
    rw [this, measure_empty]
  simp only [h2, tsum_zero] at h1
  rw [counting, Measure.restrict_apply mS, inter_eq_left.2 (by rintro K rfl; exact hi), S08.loopCounting, Measure.sum_apply _ mS,
    ENNReal.tsum_eq_zero] at h1
  have h3 := h1 i
  rw [Measure.dirac_apply' _ mS, indicator_of_mem (show occurrenceLoop i ∈ ({L} : Set Loop) from rfl)] at h3
  exact one_ne_zero h3

theorem ae_fine (hn : S43.NestedDisk) (hh : HoleAll) (hc : E2_count) {𝒞 : Set (Set ℂ)}
    (hC : ∀ᵐ Γ ∂nest, ∀ i : Occurrence Γ, flat (occurrenceLoop i).trace ∈ 𝒞) : ∀ᵐ y ∂coreLaw 1, Fine 𝒞 y := by
  have hs : SFinite (discLaw 2 1) := (P601.E1_marks_of 1 one_pos).1
  have q2 := Measure.quasiMeasurePreserving_snd (μ := discLaw 2 1) (ν := nest)
  filter_upwards [hh 1 one_pos, q2.ae hc.2.2.1, q2.ae hC, q2.ae (ae_thin hn pWin),
    (Measure.quasiMeasurePreserving_fst (μ := discLaw 2 1) (ν := nest)).ae (ae_sob one_pos)] with y h1 h2 h3 h4 h5
  exact ⟨h2.1, fun i hi => finite_depth h2.2 i hi, h1, h3, h4, h5⟩

theorem ae_charted (hc : E1_charted) : ∀ᵐ y ∂coreLaw 1, Charted y.1 := by
  have hs : SFinite (discLaw 2 1) := (P601.E1_marks_of 1 one_pos).1
  exact (Measure.quasiMeasurePreserving_fst (μ := discLaw 2 1) (ν := nest)).ae (hc 1 one_pos)

/-- Two loops with a common point are equal. -/
theorem same_loop {Γ : LoopCollection} (h : Γ.IsSimpleDisjoint) {L M : Loop} (hL : ∃ i : Occurrence Γ, occurrenceLoop i = L)
    (hM : ∃ i : Occurrence Γ, occurrenceLoop i = M) {p : ℂ} (h1 : p ∈ flat L.trace) (h2 : p ∈ flat M.trace) : L = M := by
  obtain ⟨i, rfl⟩ := hL
  obtain ⟨j, rfl⟩ := hM
  by_cases e : i = j
  · rw [e]
  · exact (disjoint_left.1 (h.2 i j e) h1 h2).elim

theorem hole_root {n : ℕ} {y : Core} {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : Hole n y L z O I) : z ∈ flat L.trace := by
  obtain ⟨d, hd, -⟩ := H.2.2.inner
  exact P613.chart_root_mem hd

theorem Fine.trace {𝒞 : Set (Set ℂ)} {n : ℕ} {y I : Core} {L M M₁ : Loop} {z ζ : ℂ} {O U U₁ : Rim} {V V₁ : Core} {a : ℂ → ℂ} (h : Fine 𝒞 y)
    (H : Hole n y L z O I) (ha : RingChart 0 (inside L) (flat L.trace) z a) (J : Hole 0 I M ζ U V) (K : Hole (n + 1) y M₁ (a ζ) U₁ V₁) :
    M₁.trace = pt '' (a '' flat M.trace) := by
  obtain ⟨M₂, U₂, K₂, e, -⟩ := lift h.disj h.cuts H ha J
  rw [same_loop h.disj K.1 K₂.1 (hole_root K) (hole_root K₂), e]

/-- **One loop deeper.** -/
theorem Gap8_of (hn : CriticalFK.S43.NestedDisk) : CriticalFK.P615.Gap8 := by
  intro hh hch hnext hrem hc _ n
  obtain ⟨𝒞, h𝒞, -, hC, -⟩ := hrem
  obtain ⟨E, hE, hE1⟩ := exists_full (Fine.shift (𝒞 := 𝒞)) (ae_fine hn hh hc hC)
  obtain ⟨E', hE', hE1'⟩ := exists_full (P := fun y => Charted y.1) (fun c y h => charted_shift h c) (ae_charted hch)
  refine ⟨E, E', hE, hE', ?_, ?_⟩
  · intro y hy L z O I a M ζ U V H ha _ J
    obtain ⟨M₁, U₁, h1, -, h2⟩ := lift (hE1 y hy).disj (hE1 y hy).cuts H ha J
    exact ⟨M₁, U₁, h1, h2⟩
  · intro y hy y' hy' L L' z z' O I I' a a' M M' ζ ζ' U V V' M₁ M₁' U₁ U₁' V₁ V₁' H H' ha ha' hI hI' J J' K K'
    have F := hE1 y hy
    have F' := hE1 y' hy'
    obtain ⟨i, rfl⟩ := H.1
    obtain ⟨i', rfl⟩ := H'.1
    exact hnext pWin (pt 1) (Or.inl ⟨rfl, rfl⟩) y.1 y'.1 y.2 y'.2 _ _ M M' M₁ M₁' z z' ζ ζ' O U U₁ U₁' I I' V V' V₁ V₁' a a'
      H.2.2 H'.2.2 J.2.2 J'.2.2 (hE1' I hI) (hE1' I' hI') ⟨i, rfl⟩ ⟨i', rfl⟩ F.disj F'.disj
      (h𝒞 _ (F.rem i) _ (F'.rem i')) (F.thin i) (F'.thin i') F.sob F'.sob ha ha'
      (F.trace H ha J K) (F'.trace H' ha' J' K') K.2.2 K'.2.2

#print axioms Gap8_of
end CriticalFK.P1058
