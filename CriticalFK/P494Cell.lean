import CriticalFK.P494CellMass
import CriticalFK.S48StatementsStep

/-! P494: the coupling of one cell at a fixed size. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S48 S03

variable {Ω : Type} [MeasurableSpace Ω]

attribute [local instance] standard_loops

/-- Numbers of one cell, at fixed `n`, `k`, `l`: bounds of the local masses, closeness of the densities, nearness on the good event. -/
structure CellInput (J : Set ℝ) (n k l : ℕ) (ε ε₁ c δ δ₂ ew K₁ Kc η : ℝ) : Prop where
  word : ringWordLaw k l {w | ¬ WordNear ε w} ≤ ENNReal.ofReal ew
  one : ∀ out : ℕ, (n : ℝ) * volumeMass l (2 * (n : ℤ) - out) ≤ K₁
  hole : ∀ (p : ℕ) (s : ℝ), c ≤ s → s ≤ 1 → |(p : ℝ) / k - s| < δ → ∀ out : ℕ, (n : ℝ) * volumeMass p (2 * (n : ℤ) - out) ≤ Kc
  lim : ∀ t ∈ J, ∀ s v : ℝ, c ≤ s → d (t * s) v ≤ Kc
  dens : ∀ (p N V : ℕ) (t s A A' : ℝ), t ∈ J → c ≤ s → s ≤ 1 → |(p : ℝ) / k - s| ≤ δ → 0 ≤ A → |N * areaUnit k - A| ≤ δ → 0 ≤ A' →
    |V * areaUnit l - A'| ≤ δ → (N + p) % 2 = k % 2 → V % 2 = l % 2 →
      |(n : ℝ) * volumeMass p (2 * (n : ℤ) - (k + l + N + V : ℕ)) - d (t * s) (1 - t ^ 2 * (A + A'))| ≤ η
  near : ∀ (w : RingWord k l) (D E : S08.Filling) (t : ℝ) (y : LoopDisk × LoopDisk) (R : Set ℂ),
    D.1 = k → E.1 = l → k + l + vol D + vol E = 2 * n → t ∈ J → t = scaleOf y → 0 < y.1.totalArea → 0 < y.2.totalArea →
      R ⊆ Metric.closedBall 0 1 → Metric.diam R < ε₁ → NearOff ε₁ R D y.1 → ResolvedNear ε E y.2 → |vol E * areaUnit l - y.2.totalArea| ≤ δ →
        WordNear ε w → SeenNear ε n (codeOf k l w D E) ((t, t ^ 2 * y.1.totalArea), y)

/-- The error of one cell, relative to the mass of the scale. -/
def cellError (K₀ K₁ Kc ε₁ δ₂ ew η : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal η + ((ENNReal.ofReal K₁ + ENNReal.ofReal K₀) * ENNReal.ofReal ε₁ + ENNReal.ofReal Kc * (ENNReal.ofReal ew + ENNReal.ofReal δ₂))

theorem abs_ofReal {x y η : ℝ} (h : |x - y| ≤ η) : ENNReal.ofReal x ≤ ENNReal.ofReal y + ENNReal.ofReal η := by
  have h1 := (abs_le.1 h).2
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le

theorem area_vol {E : FDisk} {l : ℕ} (h : E.1.1 = l) : (vol E.1 : ℝ) * areaUnit l = finiteArea E := by subst h; rfl

instance standard_tape : StandardBorelSpace Tape := by
  have : PolishSpace unitInterval := isClosed_Icc.polishSpace
  have : StandardBorelSpace unitInterval := inferInstance
  exact inferInstanceAs (StandardBorelSpace (List ℕ → ℕ → unitInterval))

theorem cell_fixed [StandardBorelSpace Ω] {T : TreeSpace Ω} (hT : IsDiskTree T) {J : Set ℝ} (hJ : MeasurableSet J) {a b : ℝ} (ha : 0 < a) (hJab : J ⊆ Icc a b)
    {n k l : ℕ} {ε ε₁ c δ δ₂ ew K₁ Kc η : ℝ} (hc : 0 < c) (hε₁ : ε₁ ≤ 1) (hδ₂ : δ₂ ≤ δ) (hδ₂' : δ₂ ≤ ε) {O : Outside Ω} (hO : O.Good T ε₁ c δ k)
    (hQ : P191.CoupledUpTo δ₂ (finiteLaw l) T.law (FullNear T 0 δ₂)) (H : CellInput J n k l ε ε₁ c δ δ₂ ew K₁ Kc η) :
    ∃ R : Measure (P191.CutCode × Seen), R.map Prod.fst ≤ scaleLaw J univ • cellCode n k l ∧ R.map Prod.snd ≤ limitLaw J ∧
      R {z | ¬ SeenNear ε n z.1 z.2} ≤ scaleLaw J univ * cellError (4 * Real.exp (-2) / a ^ 2) K₁ Kc ε₁ δ₂ ew η ∧
      scaleLaw J univ * cellCode n k l univ ≤ R univ + scaleLaw J univ * cellError (4 * Real.exp (-2) / a ^ 2) K₁ Kc ε₁ δ₂ ew η ∧
      limitLaw J univ ≤ R univ + scaleLaw J univ * cellError (4 * Real.exp (-2) / a ^ 2) K₁ Kc ε₁ δ₂ ew η := by
  obtain ⟨tP, tD, -, -, -, tU, -⟩ := hT
  obtain ⟨oS, oP, mp, mN, ms, ma, mf, mL, hcode, hlim, hfill, harea, hbad, U, W, mU, mW, hU, hW, hnear⟩ := hO
  obtain ⟨Q, qP, q1, q2, q3⟩ := hQ
  have hJ0 : ∀ t ∈ J, a ≤ t := fun t ht => (hJab ht).1
  have fJ := scaleLaw_finite hJ ha hJab
  set m := scaleLaw J univ with hm
  have hm' : m ≠ ⊤ := measure_ne_top _ _
  have hg : FillGood O k := hfill
  have hl : (filled O.law O.p).map (Function.uncurry O.fill) = fillLaw k := hcode
  set K₀ := 4 * Real.exp (-2) / a ^ 2 with hK₀
  -- the good outside
  let G : Set O.Out := {o | (c ≤ O.s o ∧ O.s o ≤ ε₁ ∧ |(O.p o : ℝ) / k - O.s o| < δ ∧ |O.N o * areaUnit k - O.a o| < δ) ∧ 0 ≤ O.a o}
  have mpR : Measurable fun o => (O.p o : ℝ) := measurable_from_nat.comp mp
  have mNR : Measurable fun o => (O.N o : ℝ) := measurable_from_nat.comp mN
  have mG : MeasurableSet G :=
    ((measurableSet_le measurable_const ms).inter ((measurableSet_le ms measurable_const).inter
      ((measurableSet_lt ((mpR.div_const _).sub ms).abs measurable_const).inter
        (measurableSet_lt ((mNR.mul_const _).sub ma).abs measurable_const)))).inter (measurableSet_le measurable_const ma)
  have hG0 : O.law Gᶜ ≤ ENNReal.ofReal ε₁ := by
    refine (measure_mono_ae ?_).trans hbad
    filter_upwards [outside_nonneg tD tU harea] with o ho h1 h2
    exact h1 ⟨h2, ho⟩
  have hGs : ∀ o ∈ G, 0 < O.s o ∧ 0 ≤ O.a o := fun o ho => ⟨hc.trans_le ho.1.1, ho.2⟩
  -- the bad second disks and words
  let Bad : Set (FDisk × Ω) := toMeasurable Q {q | ¬ FullNear T 0 δ₂ q.1 q.2}
  have mB : MeasurableSet Bad := measurableSet_toMeasurable _ _
  have hB : Q Bad ≤ ENNReal.ofReal δ₂ := (measure_toMeasurable _).trans_le q3
  have hBn : ∀ q, q ∉ Bad → FullNear T 0 δ₂ q.1 q.2 := fun q hq => by
    by_contra h; exact hq (subset_toMeasurable _ _ h)
  let Wd : Set (RingWord k l) := {w | WordNear ε w}
  have hWd : ringWordLaw k l Wdᶜ ≤ ENNReal.ofReal ew := H.word
  set Λ := cellBase J O Q k l with hΛ
  -- almost everywhere on the base
  have b1 : ∀ᵐ x ∂Λ, x.1 ∈ J := cellBase_scale hJ
  have b2 : ∀ᵐ x ∂Λ, (O.N x.2.2.1 + O.p x.2.2.1) % 2 = k % 2 := cellBase_out (hg.mono fun o ho => ho.1)
  have b3 : ∀ᵐ x ∂Λ, x.2.2.2.1.1.1 = l ∧ vol x.2.2.2.1.1 % 2 = l % 2 := cellBase_disk (p := fun E => E.1 = l ∧ vol E % 2 = l % 2) q1
    ((fill_perimeter l).mono fun E hE => ⟨hE, by rw [← hE]; exact_mod_cast P71.volume_mod_two E.2⟩)
  -- the two densities
  have g1 : ∀ᵐ x ∂Λ, x.2.2.1 ∈ G → finDensity O n k l (toFin x) ≤ ENNReal.ofReal Kc := ae_of_all _ fun x hx =>
    ENNReal.ofReal_le_ofReal (H.hole _ _ hx.1.1 (hx.1.2.1.trans hε₁) hx.1.2.2.1 _)
  have g2 : ∀ᵐ x ∂Λ, x.2.2.1 ∈ G → limDensity T.disk O.a O.s (toLim x) ≤ ENNReal.ofReal Kc := b1.mono fun x hx hx' =>
    ENNReal.ofReal_le_ofReal (H.lim _ hx _ _ hx'.1.1)
  have g3 : ∀ᵐ x ∂Λ.restrict (goodSet Wd G Bad), |(n : ℝ) * volumeMass (O.p x.2.2.1) (2 * (n : ℤ) - (k + l + O.N x.2.2.1 + vol x.2.2.2.1.1 : ℕ)) -
      d (x.1 * O.s x.2.2.1) (1 - x.1 ^ 2 * (O.a x.2.2.1 + (T.disk x.2.2.2.2).totalArea))| ≤ η := by
    filter_upwards [ae_restrict_of_ae b1, ae_restrict_of_ae b2, ae_restrict_of_ae b3, ae_restrict_mem (measurable_good mG mB)] with x h1 h2 h3 h4
    obtain ⟨-, ⟨⟨c1, c2, c3, c4⟩, c5⟩, h6⟩ := h4
    obtain ⟨F, -, -, h7, -⟩ := hBn _ h6
    refine H.dens _ _ _ _ _ _ _ h1 c1 (c2.trans hε₁) c3.le c5 c4.le ENNReal.toReal_nonneg ?_ h2 h3.2
    have e : (vol x.2.2.2.1.1 : ℝ) * areaUnit l = finiteArea x.2.2.2.1 := area_vol h3.1
    rw [e]
    exact h7.le.trans hδ₂
  -- the two halves
  let HA := m • finHalf O mp n k l
  let HB := limHalf J O.law T.law (Function.uncurry O.limit) T.disk
  have fbase : IsProbabilityMeasure (finBase O k l) := by unfold finBase; infer_instance
  have fA : IsFiniteMeasure (finHalf O mp n k l) := by
    refine ⟨?_⟩
    rw [finHalf, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top _ _)
  have fHA : IsFiniteMeasure HA := ⟨by
    change m * _ < ⊤
    exact ENNReal.mul_lt_top hm'.lt_top (measure_lt_top _ _)⟩
  have seenB : HB.map (seenOf (Function.uncurry O.limit) T.disk) = limitLaw J := limHalf_seen mL tD hJ hlim tU
  have nullTop : HB univ < ⊤ := by
    have h := limHalf_bad (ρ := O.law) (τ := T.law) mL tD hJ tU ha hJ0 (U := univ) .univ
    exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm'.lt_top) (measure_lt_top _ _))
  have fHB : IsFiniteMeasure HB := ⟨nullTop⟩
  have cFill : Countable S08.Filling := inferInstanceAs (Countable (Σ p : ℕ, Disk p))
  have sFill : StandardBorelSpace S08.Filling := inferInstance
  have neF : Nonempty S08.Filling := nonempty_of_isProbabilityMeasure (fillLaw 0)
  have neΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have mS : MeasurableSet {x : ℝ × (O.Out × Ω) | x.2.1 ∈ G} := measurable_snd.fst mG
  have hh2 := limHalf_fst (ρ := O.law) (τ := T.law) mL tD hJ tU (fun t ht => ha.trans_le (hJ0 t ht)) ma ms harea mG hGs
  rw [← cellBase_lim (k := k) (l := l) q2] at hh2
  obtain ⟨μR, fR, r0, r1, r2⟩ := attach_two (Λ := Λ) measurable_toFin measurable_toLim (HA := HA) (HB := HB)
    (measurable_finDensity mp mN) (measurable_limDensity tD ma ms) mS (fin_density mp mN q1) hh2 (G := goodSet Wd G Bad) (fun x hx => hx.2.1)
  let code : (CellPt O k l × S08.Filling) × Ω → P191.CutCode := fun z => finCode O k l (toFin z.1.1, z.1.2)
  let seen : (CellPt O k l × S08.Filling) × Ω → Seen := fun z => seenOf (Function.uncurry O.limit) T.disk (toLim z.1.1, z.2)
  have mA : Measurable fun z : (CellPt O k l × S08.Filling) × Ω => ((toFin z.1.1, z.1.2) : FinBase O k l × S08.Filling) :=
    (measurable_toFin.comp measurable_fst.fst).prodMk measurable_fst.snd
  have mBB : Measurable fun z : (CellPt O k l × S08.Filling) × Ω => ((toLim z.1.1, z.2) : (ℝ × (O.Out × Ω)) × Ω) :=
    (measurable_toLim.comp measurable_fst.fst).prodMk measurable_snd
  have mC : Measurable (finCode O k l) := (measurable_codeOf k l).comp (measurable_fst.fst.prodMk
    ((mf.comp (measurable_fst.snd.fst.prodMk measurable_snd)).prodMk measurable_fst.snd.snd.fst))
  have mcode : Measurable code := mC.comp mA
  have mseen : Measurable seen := (measurable_seenOf mL tD).comp mBB
  have mcs : Measurable fun z => (code z, seen z) := mcode.prodMk mseen
  have hR1 : μR univ = ((Λ.restrict (goodSet Wd G Bad)).withDensity fun x => min (finDensity O n k l (toFin x)) (limDensity T.disk O.a O.s (toLim x))) univ := by
    rw [← r0, map_mass measurable_fst.fst]
  refine ⟨μR.map fun z => (code z, seen z), ?_, ?_, ?_, ?_, ?_⟩
  · have e : (μR.map fun z => (code z, seen z)).map Prod.fst = (μR.map fun z => (toFin z.1.1, z.1.2)).map (finCode O k l) := by
      rw [Measure.map_map measurable_fst mcs, Measure.map_map mC mA]; rfl
    rw [e, ← finHalf_code mp mN mf hg hl, ← Measure.map_smul _ mC.aemeasurable]
    exact Measure.map_mono r1 mC
  · have e : (μR.map fun z => (code z, seen z)).map Prod.snd = (μR.map fun z => (toLim z.1.1, z.2)).map (seenOf (Function.uncurry O.limit) T.disk) := by
      rw [Measure.map_map measurable_snd mcs, Measure.map_map (measurable_seenOf mL tD) mBB]; rfl
    rw [e, ← seenB]
    exact Measure.map_mono r2 (measurable_seenOf mL tD)
  · -- the bad event
    have mUU : MeasurableSet {z : (ℝ × (O.Out × Ω)) × Ω | (z.1.2.1, z.2) ∈ U} := (measurable_fst.snd.fst.prodMk measurable_snd) mU
    have mWW : MeasurableSet {z : FinBase O k l × S08.Filling | (z.1.2.1, z.2) ∈ W} := (measurable_fst.snd.fst.prodMk measurable_snd) mW
    have n1 : μR {z | (z.1.1.2.2.1, z.1.2) ∈ W} ≤ m * (ENNReal.ofReal K₁ * ENNReal.ofReal ε₁) := by
      have h := r1 {z : FinBase O k l × S08.Filling | (z.1.2.1, z.2) ∈ W}
      rw [Measure.map_apply mA mWW] at h
      refine h.trans ?_
      change m * finHalf O mp n k l _ ≤ _
      gcongr
      refine (finHalf_bad mp mN n k l H.one mW).trans ?_
      gcongr
    have n2 : μR {z | (z.1.1.2.2.1, z.2) ∈ U} ≤ m * (ENNReal.ofReal K₀ * ENNReal.ofReal ε₁) := by
      have h := r2 {z : (ℝ × (O.Out × Ω)) × Ω | (z.1.2.1, z.2) ∈ U}
      rw [Measure.map_apply mBB mUU] at h
      refine h.trans ((limHalf_bad mL tD hJ tU ha hJ0 mU).trans ?_)
      calc _ ≤ ENNReal.ofReal K₀ * m * ENNReal.ofReal ε₁ := by gcongr
        _ = _ := by ring
    have f1 : ∀ᵐ z ∂μR, z.1.1 ∈ goodSet Wd G Bad ∧ z.1.1.1 ∈ J ∧ z.1.1.2.2.2.1.1.1 = l := by
      refine ae_of_ae_map (f := fun z : (CellPt O k l × S08.Filling) × Ω => z.1.1)
        (p := fun x => x ∈ goodSet Wd G Bad ∧ x.1 ∈ J ∧ x.2.2.2.1.1.1 = l) measurable_fst.fst.aemeasurable ?_
      rw [r0]
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [ae_restrict_of_ae b1, ae_restrict_of_ae b3, ae_restrict_mem (measurable_good mG mB)] with x h1 h3 h4 using ⟨h4, h1, h3.1⟩
    have f2 := ae_of_ae_map (f := fun z : (CellPt O k l × S08.Filling) × Ω => ((toFin z.1.1, z.1.2) : FinBase O k l × S08.Filling)) mA.aemeasurable
      (ae_mono r1 (Measure.ae_smul_measure (finHalf_ae mp mN mf hg n l) m))
    have f3 := ae_of_ae_map (f := fun z : (CellPt O k l × S08.Filling) × Ω => ((toLim z.1.1, z.2) : (ℝ × (O.Out × Ω)) × Ω)) mBB.aemeasurable
      (ae_mono r2 (limHalf_facts mL tD hJ hlim tU))
    have sW : StandardBorelSpace (RingWord k l) := inferInstance
    have sE : StandardBorelSpace (CellPt O k l) := inferInstance
    have mV : MeasurableSet ({z : (CellPt O k l × S08.Filling) × Ω | (z.1.1.2.2.1, z.1.2) ∈ W} ∪ {z | (z.1.1.2.2.1, z.2) ∈ U}) :=
      ((measurable_fst.fst.snd.snd.fst.prodMk measurable_fst.snd) mW).union ((measurable_fst.fst.snd.snd.fst.prodMk measurable_snd) mU)
    refine (push_bad (p := fun q : P191.CutCode × Seen => SeenNear ε n q.1 q.2) mcs mV (e := m * cellError K₀ K₁ Kc ε₁ δ₂ ew η) ?_ ?_)
    · calc _ ≤ _ := measure_union_le _ _
        _ ≤ m * (ENNReal.ofReal K₁ * ENNReal.ofReal ε₁) + m * (ENNReal.ofReal K₀ * ENNReal.ofReal ε₁) := add_le_add n1 n2
        _ = m * ((ENNReal.ofReal K₁ + ENNReal.ofReal K₀) * ENNReal.ofReal ε₁) := by ring
        _ ≤ _ := by gcongr; exact le_self_add.trans le_add_self
    · filter_upwards [f1, f2, f3] with z h1 h2 h3 hz
      obtain ⟨⟨w1, -, w3⟩, t1, t2⟩ := h1
      obtain ⟨F, s1, s2, s4, -⟩ := hBn _ w3
      have hz1 : (z.1.1.2.2.1, z.1.2) ∉ W := fun h => hz (Or.inl h)
      have hz2 : (z.1.1.2.2.1, z.2) ∉ U := fun h => hz (Or.inr h)
      obtain ⟨v1, v2, v3⟩ := hnear _ _ _ h2.1 hz2 hz1
      have e : (vol z.1.1.2.2.2.1.1 : ℝ) * areaUnit l = finiteArea z.1.1.2.2.2.1 := area_vol t2
      exact H.near z.1.1.2.1 _ _ z.1.1.1 (O.limit z.1.1.2.2.1 z.2, T.disk z.1.1.2.2.2.2) _ h2.2.1 t2 h2.2.2 t1 h3.2.1 h3.2.2.1 h3.2.2.2 v1 v2 v3
        (resolved_mono hδ₂' ⟨F, s1, s2⟩) (show |(vol z.1.1.2.2.2.1.1 : ℝ) * areaUnit l - (T.disk z.1.1.2.2.2.2).totalArea| ≤ δ by rw [e]; exact s4.le.trans hδ₂) w1
  · rw [map_mass mcs, hR1, ← finHalf_code mp mN mf hg hl, map_mass mC]
    refine (fin_loss (g := fun x => limDensity T.disk O.a O.s (toLim x)) mp mN q1 H.one mG mB hG0 hWd hB g1 (g3.mono fun x hx => abs_ofReal hx)).trans ?_
    gcongr
    unfold cellError
    gcongr
    exact le_self_add
  · rw [map_mass mcs, hR1]
    refine (lim_loss (g := fun x => finDensity O n k l (toFin x)) mL tD ma ms hlim tU harea q2 hJ ha hJ0 mG hGs mB hG0 hWd hB g2
      (g3.mono fun x hx => abs_ofReal (by rw [abs_sub_comm]; exact hx))).trans ?_
    gcongr
    unfold cellError
    gcongr
    exact le_add_self

end CriticalFK.P494
