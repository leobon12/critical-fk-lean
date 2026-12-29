import CriticalFK.P494CellBase
import CriticalFK.P494Attach
import CriticalFK.P494Seen

/-! P494: the masses of one cell: what is lost in the exact law and in the limit law. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S48 S03

variable {Ω : Type} [MeasurableSpace Ω]

theorem filled_fst {X : Type} [MeasurableSpace X] (ρ : Measure X) [SFinite ρ] {p : X → ℕ} (hp : Measurable p) {A : Set X} (hA : MeasurableSet A) :
    filled ρ p {q | q.1 ∈ A} = ρ A := by
  have e := Measure.fst_compProd ρ (fillK.comap p hp)
  rw [filled_eq ρ hp]
  conv_rhs => rw [← e]
  rw [Measure.fst_apply hA]; rfl

/-- Small areas have positive probability. -/
theorem small_area {T : TreeSpace Ω} (hD : Measurable T.disk) (hT : T.law.map T.disk = unitLaw) {r : ℝ} (hr : 0 < r) :
    T.law {ω | (T.disk ω).totalArea < r} ≠ 0 := by
  have e : T.law {ω | (T.disk ω).totalArea < r} = unitArea (Iio r) := by
    rw [← unit_area, ← hT, Measure.map_map measurable_totalArea hD, Measure.map_apply (measurable_totalArea.comp hD) measurableSet_Iio]
    rfl
  rw [e, unitArea, Ne, withDensity_apply_eq_zero (measurable_d1 1).ennreal_ofReal]
  refine (lt_of_lt_of_le ?_ (measure_mono (show Ioo 0 r ⊆ {v | ENNReal.ofReal (S03.d 1 v) ≠ 0} ∩ Iio r from fun v hv => ⟨?_, hv.2⟩))).ne'
  · rw [Real.volume_Ioo]; simpa using hr
  · have hv0 : 0 < v := hv.1
    refine (ENNReal.ofReal_pos.2 ?_).ne'
    rw [S03.d, ite_eq_left hv0]; positivity

/-- The area outside of the hole is not negative. -/
theorem outside_nonneg {O : Outside Ω} [IsProbabilityMeasure O.law] {T : TreeSpace Ω} [IsProbabilityMeasure T.law] (hD : Measurable T.disk)
    (hT : T.law.map T.disk = unitLaw)
    (h : ∀ᵐ z ∂O.law.prod T.law, (O.limit z.1 z.2).totalArea = O.a z.1 + O.s z.1 ^ 2 * (T.disk z.2).totalArea) : ∀ᵐ o ∂O.law, 0 ≤ O.a o := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with o ho
  by_contra ha
  push Not at ha
  have h0 : ∀ ω, 0 ≤ (O.limit o ω).totalArea := fun _ => ENNReal.toReal_nonneg
  have hr : 0 < -O.a o / (O.s o ^ 2 + 1) := by have := neg_pos.2 ha; positivity
  refine small_area hD hT hr (measure_mono_null (fun ω hω => ?_) (ae_iff.1 ho))
  intro (e : (O.limit o ω).totalArea = O.a o + O.s o ^ 2 * (T.disk ω).totalArea)
  have hω' : (T.disk ω).totalArea < -O.a o / (O.s o ^ 2 + 1) := hω
  rw [lt_div_iff₀ (by positivity)] at hω'
  have h1 : 0 ≤ (T.disk ω).totalArea := ENNReal.toReal_nonneg
  have h2 := h0 ω
  rw [e] at h2
  nlinarith

variable {O : Outside Ω} [IsProbabilityMeasure O.law] {T : TreeSpace Ω} [IsProbabilityMeasure T.law] {Q : Measure (FDisk × Ω)} [IsProbabilityMeasure Q]
  {J : Set ℝ} {n k l : ℕ}

/-- The good points of the base. -/
def goodSet (Wd : Set (RingWord k l)) (G : Set O.Out) (Bad : Set (FDisk × Ω)) : Set (CellPt O k l) := {x | x.2.1 ∈ Wd ∧ x.2.2.1 ∈ G ∧ x.2.2.2 ∉ Bad}

omit [IsProbabilityMeasure O.law] in
theorem measurable_good {Wd : Set (RingWord k l)} {G : Set O.Out} {Bad : Set (FDisk × Ω)} (hG : MeasurableSet G) (hB : MeasurableSet Bad) :
    MeasurableSet (goodSet Wd G Bad) :=
  (measurable_snd.fst (MeasurableSet.of_discrete (s := Wd))).inter ((measurable_snd.snd.fst hG).inter (measurable_snd.snd.snd hB).compl)

/-- A bounded density on the bad words and bad second disks. -/
theorem bad_part {Wd : Set (RingWord k l)} {G : Set O.Out} {Bad : Set (FDisk × Ω)} {g : CellPt O k l → ℝ≥0∞} {K e₁ e₂ : ℝ≥0∞} (hG : MeasurableSet G)
    (hB : MeasurableSet Bad) (h1 : ringWordLaw k l Wdᶜ ≤ e₁) (h2 : Q Bad ≤ e₂) (hg : ∀ᵐ x ∂cellBase J O Q k l, x.2.2.1 ∈ G → g x ≤ K) :
    ∫⁻ x in {x | x.2.2.1 ∈ G} ∩ (goodSet Wd G Bad)ᶜ, g x ∂cellBase J O Q k l ≤ scaleLaw J univ * (K * (e₁ + e₂)) := by
  have mG : MeasurableSet {x : CellPt O k l | x.2.2.1 ∈ G} := measurable_snd.snd.fst hG
  have mS := mG.inter (measurable_good (Wd := Wd) hG hB).compl
  calc _ ≤ ∫⁻ _ in {x : CellPt O k l | x.2.2.1 ∈ G} ∩ (goodSet Wd G Bad)ᶜ, K ∂cellBase J O Q k l := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hg, ae_restrict_mem mS] with x hx hm using hx hm.1
    _ = K * cellBase J O Q k l ({x | x.2.2.1 ∈ G} ∩ (goodSet Wd G Bad)ᶜ) := by rw [setLIntegral_const]
    _ ≤ K * (cellBase J O Q k l {x | x.2.1 ∈ Wdᶜ} + cellBase J O Q k l {x | x.2.2.2 ∈ Bad}) := by
        gcongr
        refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
        by_cases hw : x.2.1 ∈ Wd
        · right
          by_contra hb
          exact hx.2 ⟨hw, hx.1, hb⟩
        · exact Or.inl hw
    _ ≤ K * (scaleLaw J univ * e₁ + scaleLaw J univ * e₂) := by
        gcongr
        · exact (cellBase_word _).trans (by gcongr)
        · exact (cellBase_second _).trans (by gcongr)
    _ = _ := by ring

/-- The finite half over the scale. -/
theorem fin_density (hp : Measurable O.p) (hN : Measurable O.N) (hQ : Q.map Prod.fst = finiteLaw l) :
    ((cellBase J O Q k l).map toFin).withDensity (finDensity O n k l) = (scaleLaw J univ • finHalf O hp n k l).map Prod.fst := by
  rw [cellBase_fin hQ, withDensity_smul_measure, Measure.map_smul _ measurable_fst.aemeasurable, finHalf_fst O hp hN]

omit [MeasurableSpace Ω] [IsProbabilityMeasure O.law] in
theorem measurable_finDensity {O : Outside Ω} (hp : Measurable O.p) (hN : Measurable O.N) : Measurable (finDensity O n k l) := by
  have m2 : Measurable fun x : FinBase O k l => (O.p x.2.1, k + l + O.N x.2.1 + vol x.2.2.1) :=
    (hp.comp measurable_snd.fst).prodMk (((hN.comp measurable_snd.fst).const_add (k + l)).add (measurable_vol.comp measurable_snd.snd.fst))
  have key : ∀ F : ℕ → ℤ → ℝ≥0∞, Measurable fun x : FinBase O k l => F (O.p x.2.1) (2 * (n : ℤ) - (k + l + O.N x.2.1 + vol x.2.2.1 : ℕ)) := fun F =>
    (Measurable.of_discrete (f := fun q : ℕ × ℕ => F q.1 (2 * (n : ℤ) - (q.2 : ℕ)))).comp m2
  exact key fun p j => ENNReal.ofReal ((n : ℝ) * volumeMass p j)

/-- **What the exact law loses.** -/
theorem fin_loss (hp : Measurable O.p) (hN : Measurable O.N) (hQ : Q.map Prod.fst = finiteLaw l) {K₁ : ℝ}
    (hK : ∀ out : ℕ, (n : ℝ) * volumeMass l (2 * (n : ℤ) - out) ≤ K₁) {Wd : Set (RingWord k l)} {G : Set O.Out} {Bad : Set (FDisk × Ω)}
    {K e₀ e₁ e₂ η : ℝ≥0∞} (hG : MeasurableSet G) (hB : MeasurableSet Bad) (h0 : O.law Gᶜ ≤ e₀) (h1 : ringWordLaw k l Wdᶜ ≤ e₁) (h2 : Q Bad ≤ e₂)
    (hg : ∀ᵐ x ∂cellBase J O Q k l, x.2.2.1 ∈ G → finDensity O n k l (toFin x) ≤ K) {g : CellPt O k l → ℝ≥0∞}
    (hη : ∀ᵐ x ∂(cellBase J O Q k l).restrict (goodSet Wd G Bad), finDensity O n k l (toFin x) ≤ g x + η) :
    scaleLaw J univ * finHalf O hp n k l univ ≤
      ((cellBase J O Q k l).restrict (goodSet Wd G Bad)).withDensity (fun x => min (finDensity O n k l (toFin x)) (g x)) univ +
        scaleLaw J univ * (η + (ENNReal.ofReal K₁ * e₀ + K * (e₁ + e₂))) := by
  have mD := measurable_finDensity (O := O) (n := n) (k := k) (l := l) hp hN
  have mG : MeasurableSet {x : CellPt O k l | x.2.2.1 ∈ G} := measurable_snd.snd.fst hG
  have mg := measurable_good (O := O) (Wd := Wd) hG hB
  have e : ∀ A : Set (FinBase O k l), MeasurableSet A → ∫⁻ x in toFin ⁻¹' A, finDensity O n k l (toFin x) ∂cellBase J O Q k l =
      scaleLaw J univ * finHalf O hp n k l (Prod.fst ⁻¹' A) := fun A hA => by
    rw [← setLIntegral_map hA mD measurable_toFin, ← withDensity_apply _ hA, fin_density hp hN hQ, Measure.map_apply measurable_fst hA,
      Measure.smul_apply, smul_eq_mul]
  have e0 := e univ .univ
  rw [preimage_univ, preimage_univ, Measure.restrict_univ] at e0
  rw [← e0]
  refine (lost_mass mg hη (e := scaleLaw J univ * (ENNReal.ofReal K₁ * e₀ + K * (e₁ + e₂))) ?_).trans (le_of_eq ?_)
  · calc _ ≤ ∫⁻ x in {x | x.2.2.1 ∈ G}ᶜ ∪ ({x | x.2.2.1 ∈ G} ∩ (goodSet Wd G Bad)ᶜ), finDensity O n k l (toFin x) ∂cellBase J O Q k l := by
          refine lintegral_mono_set fun x hx => ?_
          by_cases h : x.2.2.1 ∈ G
          · exact Or.inr ⟨h, hx⟩
          · exact Or.inl h
      _ ≤ _ := lintegral_union_le _ _ _
      _ ≤ scaleLaw J univ * (ENNReal.ofReal K₁ * e₀) + scaleLaw J univ * (K * (e₁ + e₂)) := by
          refine add_le_add ?_ (bad_part hG hB h1 h2 hg)
          have mA : MeasurableSet {x : FinBase O k l | x.2.1 ∈ Gᶜ} := measurable_snd.fst hG.compl
          refine (le_of_eq (e _ mA)).trans ?_
          gcongr
          refine (finHalf_bad hp hN n k l hK (measurable_fst hG.compl)).trans ?_
          gcongr
          exact (le_of_eq (filled_fst O.law hp hG.compl)).trans h0
      _ = _ := by ring
  · rw [cellBase_univ]; ring

/-- **What the limit law loses.** -/
theorem lim_loss (hD₁ : Measurable (Function.uncurry O.limit)) (hD : Measurable T.disk) (ha : Measurable O.a) (hs : Measurable O.s)
    (h₁ : (O.law.prod T.law).map (Function.uncurry O.limit) = unitLaw) (h₂ : T.law.map T.disk = unitLaw)
    (harea : ∀ᵐ z ∂O.law.prod T.law, (O.limit z.1 z.2).totalArea = O.a z.1 + O.s z.1 ^ 2 * (T.disk z.2).totalArea)
    (hQ : Q.map Prod.snd = T.law) (hJ : MeasurableSet J) {a₀ : ℝ} (ha0 : 0 < a₀) (hJ0 : ∀ t ∈ J, a₀ ≤ t)
    {Wd : Set (RingWord k l)} {G : Set O.Out} {Bad : Set (FDisk × Ω)}
    {K e₀ e₁ e₂ η : ℝ≥0∞} (hG : MeasurableSet G) (hGs : ∀ o ∈ G, 0 < O.s o ∧ 0 ≤ O.a o) (hB : MeasurableSet Bad) (h0 : O.law Gᶜ ≤ e₀)
    (h1 : ringWordLaw k l Wdᶜ ≤ e₁) (h2 : Q Bad ≤ e₂)
    (hg : ∀ᵐ x ∂cellBase J O Q k l, x.2.2.1 ∈ G → limDensity T.disk O.a O.s (toLim x) ≤ K) {g : CellPt O k l → ℝ≥0∞}
    (hη : ∀ᵐ x ∂(cellBase J O Q k l).restrict (goodSet Wd G Bad), limDensity T.disk O.a O.s (toLim x) ≤ g x + η) :
    limitLaw J univ ≤
      ((cellBase J O Q k l).restrict (goodSet Wd G Bad)).withDensity (fun x => min (g x) (limDensity T.disk O.a O.s (toLim x))) univ +
        scaleLaw J univ * (η + (ENNReal.ofReal (4 * Real.exp (-2) / a₀ ^ 2) * e₀ + K * (e₁ + e₂))) := by
  have mD := measurable_limDensity (D₂ := T.disk) hD ha hs
  have mG : MeasurableSet {x : CellPt O k l | x.2.2.1 ∈ G} := measurable_snd.snd.fst hG
  have mS : MeasurableSet {x : ℝ × (O.Out × Ω) | x.2.1 ∈ G} := measurable_snd.fst hG
  have mg := measurable_good (O := O) (Wd := Wd) hG hB
  set HB := limHalf J O.law T.law (Function.uncurry O.limit) T.disk with hHB
  have e1 : limitLaw J univ = HB univ := by rw [← limHalf_seen hD₁ hD hJ h₁ h₂, map_mass (measurable_seenOf hD₁ hD)]
  have e2 : HB (Prod.fst ⁻¹' {x | x.2.1 ∈ G}) = ∫⁻ x in {x | x.2.2.1 ∈ G}, limDensity T.disk O.a O.s (toLim x) ∂cellBase J O Q k l := by
    have h3 := congrArg (fun m : Measure (ℝ × (O.Out × Ω)) => m univ) (limHalf_fst hD₁ hD hJ h₂ (fun t ht => ha0.trans_le (hJ0 t ht)) ha hs harea hG hGs)
    simp only [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h3
    rw [← Measure.map_apply measurable_fst mS, ← h3, ← cellBase_lim (k := k) (l := l) hQ, setLIntegral_map mS mD measurable_toLim]
    rfl
  have e3 : HB (Prod.fst ⁻¹' {x | x.2.1 ∈ G})ᶜ ≤ scaleLaw J univ * (ENNReal.ofReal (4 * Real.exp (-2) / a₀ ^ 2) * e₀) := by
    refine (limHalf_bad hD₁ hD hJ h₂ ha0 hJ0 (U := Prod.fst ⁻¹' Gᶜ) (measurable_fst hG.compl)).trans ?_
    have : (O.law.prod T.law) (Prod.fst ⁻¹' Gᶜ) ≤ e₀ := by
      rw [← Measure.map_apply measurable_fst hG.compl, Measure.map_fst_prod, measure_univ, one_smul]; exact h0
    calc _ ≤ ENNReal.ofReal (4 * Real.exp (-2) / a₀ ^ 2) * scaleLaw J univ * e₀ := by gcongr
      _ = _ := by ring
  have hsub : goodSet Wd G Bad ⊆ {x : CellPt O k l | x.2.2.1 ∈ G} := fun x hx => hx.2.1
  have e4 : ((cellBase J O Q k l).restrict {x | x.2.2.1 ∈ G}).restrict (goodSet Wd G Bad) = (cellBase J O Q k l).restrict (goodSet Wd G Bad) := by
    rw [Measure.restrict_restrict mg, inter_eq_left.2 hsub]
  have e5 := lost_mass (Λ := (cellBase J O Q k l).restrict {x | x.2.2.1 ∈ G}) (g₁ := fun x => limDensity T.disk O.a O.s (toLim x)) (g₂ := g) mg
    (by rw [e4]; exact hη) (e := scaleLaw J univ * (K * (e₁ + e₂))) (by
      rw [Measure.restrict_restrict mg.compl, inter_comm]; exact bad_part hG hB h1 h2 hg)
  rw [e4] at e5
  have e6 : (fun x : CellPt O k l => min (limDensity T.disk O.a O.s (toLim x)) (g x)) = fun x => min (g x) (limDensity T.disk O.a O.s (toLim x)) :=
    funext fun x => min_comm _ _
  rw [e6] at e5
  rw [e1, ← measure_add_measure_compl (measurable_fst mS), e2]
  refine (add_le_add e5 e3).trans ?_
  have e7 : ((cellBase J O Q k l).restrict {x | x.2.2.1 ∈ G}) univ ≤ scaleLaw J univ := by
    rw [Measure.restrict_apply_univ, ← cellBase_univ (O := O) (Q := Q) (J := J) (k := k) (l := l)]; exact measure_mono (subset_univ _)
  calc _ ≤ _ + (η * scaleLaw J univ + scaleLaw J univ * (K * (e₁ + e₂))) + scaleLaw J univ * (ENNReal.ofReal (4 * Real.exp (-2) / a₀ ^ 2) * e₀) := by gcongr
    _ = _ := by ring

end CriticalFK.P494
