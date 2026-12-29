import CriticalFK.P1391

/-! P1393 (Gap5 of the plan P575): the seed and consumption distances of every helper run in a
protected aperture are multiplied by the shell ratio when the scale is shifted by one. Before the
limit both scales read the same aperture, so the same slots; only the unit of length changes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1393
open I01 S08 P574 P576 P1391

/-- `false` reads the seed, `true` the consumption distance. -/
def dist (q : Bool) (x : HelperReading) : ℝ≥0∞ := if q then x.consumption else x.seedDistance

lemma continuous_dist {d : ℕ} (q : Bool) (k : Fin (2*d)) :
    Continuous fun g : ApertureReading d => dist q (g.helper k) := by
  have h : Continuous fun g : ApertureReading d => helperHomeo (g.helper k) :=
    helperHomeo.continuous.comp ((continuous_apply k).comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (apertureHomeo d).continuous))))
  have h5 := h.snd.snd.snd.snd.snd
  cases q
  · exact h5.fst
  · exact h5.snd.fst

/-- The distance in units `P` when the aperture `A` of the label `H` is given. -/
def distAt {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (H : ℤ) (A : Aperture) (P : ℝ)
    (k : ℕ) (q : Bool) : ℝ≥0∞ :=
  match (if A.kind = .none ∨ A.kind = .initialWall then none
    else z.trace.apertureSlot A.step H) with
  | none => ∞
  | some y => (if q then consumptionDistance z t A.step k y else
      match seedSlot z t A.step k with
      | none => ∞
      | some x => ENNReal.ofReal (S20.cyclicSeparation (z.trace.fillingAt A.step).1 y x)) /
        ENNReal.ofReal P

/-- The two distances do not depend on whether the run can be charged. -/
lemma dist_reading {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) (r P : ℝ) (a : Fin d)
    (i : Fin 2) (past : Bool) (k : ℕ) (q : Bool) :
    dist q (helperReading z t r P a i past k) =
      distAt z t (z.trace.label (t a).toNat i) (z.trace.aperture (z.trace.label (t a).toNat i)
        past (startAt past (t a).toNat r)) P k q := by
  unfold helperReading startAt distAt
  dsimp only
  generalize z.trace.aperture _ past _ = A
  generalize (if A.kind = .none ∨ A.kind = .initialWall then none
    else z.trace.apertureSlot A.step (z.trace.label (t a).toNat i)) = o
  cases o with
  | none => cases q <;> rfl
  | some y =>
    dsimp only
    cases chargeAt z t r a i past k <;> cases q
    · cases seedSlot z t A.step k
      · exact (ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top).symm
      · rfl
    · rfl
    · cases seedSlot z t A.step k
      · exact (ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top).symm
      · rfl
    · rfl

lemma dist_scale {d : ℕ} (z : HelperSample) (t : Fin d → ℤ) {r r' P P' : ℝ}
    (hP : 0 < P) (hP' : 0 < P') (a : Fin d) (i : Fin 2) (past : Bool)
    (h : z.trace.aperture (z.trace.label (t a).toNat i) past (startAt past (t a).toNat r') =
      z.trace.aperture (z.trace.label (t a).toNat i) past (startAt past (t a).toNat r))
    (k : ℕ) (q : Bool) :
    dist q (helperReading z t r P a i past k) =
      ENNReal.ofReal (P'/P) * dist q (helperReading z t r' P' a i past k) := by
  have h0 : ENNReal.ofReal (P'/P) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hv : ∀ x : ℝ≥0∞, x / ENNReal.ofReal P =
      ENNReal.ofReal (P'/P) * (x / ENNReal.ofReal P') := by
    intro x
    have h1 : (ENNReal.ofReal P)⁻¹ = ENNReal.ofReal (P'/P) * (ENNReal.ofReal P')⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hP, ← ENNReal.ofReal_inv_of_pos hP',
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, h1, mul_assoc]
  rw [dist_reading, dist_reading, h]
  unfold distAt
  generalize z.trace.aperture _ past _ = A
  generalize (if A.kind = .none ∨ A.kind = .initialWall then none
    else z.trace.apertureSlot A.step (z.trace.label (t a).toNat i)) = o
  cases o with
  | none => exact (ENNReal.mul_top h0).symm
  | some y => exact hv _

variable {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters} {φ : ℕ → ℕ}
  {w : PassageArray c.moment} {L : Filter (ℕ × Sample c)}

/-- At a limit point both scales read the same aperture, before the limit. -/
lemma point_same [L.NeBot] (hw : IsPoint c s φ w L) (hR : 2 ≤ c.shellRatio)
    (a : Fin c.moment) (i : Fin 2) (b : Bool)
    (hkind : ((w 1 a).aperture i b).kind ≠ .none) (hcr : ((w 1 a).aperture i b).crossing = ∞) :
    ∀ᶠ q in L, unitOf c s φ 1 q = unitOf c s φ 0 q / c.shellRatio ∧
      100 ≤ unitOf c s φ 1 q ∧ unitOf c s φ 1 q ≤ unitOf c s φ 0 q ∧
      q.2.1.1.trace.aperture (q.2.1.1.trace.label (q.2.1.2 a).toNat i) b
          (startAt b (q.2.1.2 a).toNat (unitOf c s φ 0 q)) =
        q.2.1.1.trace.aperture (q.2.1.1.trace.label (q.2.1.2 a).toNat i) b
          (startAt b (q.2.1.2 a).toNat (unitOf c s φ 1 q)) := by
  have hR0 : (0:ℝ) < c.shellRatio := by exact_mod_cast (show 0 < c.shellRatio by omega)
  have h1 := ((continuous_kind.tendsto _).comp (point_aperture hw 1 a i b)).eventually
    ((isOpen_discrete ({.none}ᶜ : Set S20.TransferKind)).mem_nhds hkind)
  have h2 := ((continuous_crossing.tendsto _).comp (point_aperture hw 1 a i b)).eventually
    (lt_mem_nhds (hcr ▸ ENNReal.ofReal_lt_top (r := (c.shellRatio:ℝ)+1)))
  filter_upwards [h1, h2, (hw.2 1).eventually_ge_atTop 100] with q h1 h2 h3
  have hu : unitOf c s φ 1 q = unitOf c s φ 0 q / c.shellRatio := unit_succ (by omega) _ _
  have hr1 : 100 ≤ unitOf c s φ 1 q := h3
  have hu' : unitOf c s φ 0 q = c.shellRatio * unitOf c s φ 1 q := by rw [hu]; field_simp
  have hR1 : (2:ℝ) ≤ c.shellRatio := by exact_mod_cast hR
  have hle : unitOf c s φ 1 q ≤ unitOf c s φ 0 q := by rw [hu']; nlinarith
  refine ⟨hu,hr1,hle,aperture_stable q.2.1.1.trace
    (q.2.1.1.trace.label (q.2.1.2 a).toNat i) b (q.2.1.2 a).toNat hle h1 ?_⟩
  have h4 : ENNReal.ofReal ((c.shellRatio:ℝ)+1) <
      ENNReal.ofReal |((q.2.1.2 a).toNat : ℝ) - (q.2.1.1.trace.aperture
        (q.2.1.1.trace.label (q.2.1.2 a).toNat i) b
          (startAt b (q.2.1.2 a).toNat (unitOf c s φ 1 q))).step| /
        ENNReal.ofReal (unitOf c s φ 1 q) := h2
  rw [← ENNReal.ofReal_div_of_pos (by linarith),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), lt_div_iff₀ (by linarith)] at h4
  rw [hu']; linarith

lemma point_kind [L.NeBot] (hw : IsPoint c s φ w L) (hR : 2 ≤ c.shellRatio)
    (a : Fin c.moment) (i : Fin 2) (b : Bool)
    (hkind : ((w 1 a).aperture i b).kind ≠ .none) (hcr : ((w 1 a).aperture i b).crossing = ∞) :
    ((w 1 a).aperture i b).kind = ((w 0 a).aperture i b).kind := by
  refine tendsto_nhds_unique ((continuous_kind.tendsto _).comp (point_aperture hw 1 a i b))
    (((continuous_kind.tendsto _).comp (point_aperture hw 0 a i b)).congr' ?_)
  filter_upwards [point_same hw hR a i b hkind hcr] with q hq
  exact congrArg Aperture.kind hq.2.2.2

theorem point_dist_dilation [L.NeBot] (hw : IsPoint c s φ w L) (hR : 2 ≤ c.shellRatio)
    (a : Fin c.moment) (i : Fin 2) (b : Bool)
    (hkind : ((w 1 a).aperture i b).kind ≠ .none) (hcr : ((w 1 a).aperture i b).crossing = ∞)
    (q : Bool) (k : Fin (2*c.moment)) : dist q (((w 1 a).aperture i b).helper k) =
      (c.shellRatio : ℝ≥0∞) * dist q (((w 0 a).aperture i b).helper k) := by
  have hR0 : (0:ℝ) < c.shellRatio := by exact_mod_cast (show 0 < c.shellRatio by omega)
  have hrat : Tendsto (fun q => ENNReal.ofReal (perAt (unitOf c s φ 0 q) /
      perAt (unitOf c s φ 0 q / c.shellRatio))) L (𝓝 (c.shellRatio : ℝ≥0∞)) := by
    have := ENNReal.tendsto_ofReal ((perAt_ratio hR0).comp (hw.2 0))
    rwa [ENNReal.ofReal_natCast] at this
  have hd : ∀ h : ℤ, Tendsto (fun x => dist q ((apertureOf c s φ h a i b x).helper k)) L
      (𝓝 (dist q (((w h a).aperture i b).helper k))) := fun h =>
    ((continuous_dist q k).tendsto _).comp (point_aperture hw h a i b)
  refine tendsto_nhds_unique (hd 1) ((ENNReal.Tendsto.mul hrat
    (Or.inl (by exact_mod_cast hR0.ne')) (hd 0)
    (Or.inr (ENNReal.natCast_ne_top _))).congr' ?_)
  filter_upwards [point_same hw hR a i b hkind hcr] with x ⟨hu,hr1,hle,hap⟩
  rw [← hu]
  exact (dist_scale x.2.1.1 x.2.1.2 (perAt_pos hr1) (perAt_pos (hr1.trans hle)) a i b hap k q).symm

theorem Gap5_of : CriticalFK.P575.Gap5 := by
  intro hMain _ _ c buffers s interval hb hs hf φ ν hν a q k
  have hP := hν.2.1
  have hR : 2 ≤ c.shellRatio := hs.1.2.2.2.2.2.2.2
  have hR0 : (c.shellRatio : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show c.shellRatio ≠ 0 by omega)
  have hl := P574.liftFacts c buffers s interval hs hf
  obtain ⟨-,hst,hco⟩ := hMain c buffers s interval hb hs hf φ ν hν a
  have hinv := shift_invariant hs hl hν
  have hm : Measurable fun w : PassageArray c.moment => passageOf (w 0 a) :=
    measurable_passageOf.comp (P575.measurable_base 0 a)
  have hm' : Measurable fun (w : PassageArray c.moment) h a => (w h a).main :=
    continuous_mainArray.measurable
  have hc0 : ∀ᵐ w ∂ν, P576.CoreFacts (w 0 a).main := ae_of_ae_map hm.aemeasurable hco.2
  have hd : ∀ᵐ w ∂ν, ∀ a, S20.DilationCoherent c.shellRatio fun h => (w h a).main :=
    ae_of_ae_map hm'.aemeasurable hst.2.2.2
  have hc1 : ∀ᵐ w ∂ν, P576.CoreFacts (w 1 a).main := ae_shift hinv hc0
  have ha1 : ∀ᵐ w ∂ν, S20.ExactlyOnePositive (w 1 a).main →
      (P575.selected (w 1 a)).crossing = ∞ ∧ (P575.selected (w 1 a)).kind ≠ .none :=
    ae_shift hinv (aperture_far hb hs hl hf hν a)
  filter_upwards [hc0, hd, hc1, ha1, ae_isPoint hs hl hν] with w h0 hd h1 ha1 ⟨L,hL,hw⟩
  obtain ⟨hiff,hhalf⟩ : (S20.ExactlyOnePositive (w 1 a).main ↔ S20.ExactlyOnePositive (w 0 a).main) ∧
      (S20.ExactlyOnePositive (w 0 a).main →
        positiveHalf (w 1 a).main = positiveHalf (w 0 a).main) := half_dilate (R := c.shellRatio) (by omega) h0 h1
    (fun j => (hd a).1 0 j) (fun t b ht => (hd a).2 0 t b false ht)
  by_cases he : S20.ExactlyOnePositive (w 0 a).main
  · obtain ⟨hcr,hk⟩ := ha1 (hiff.mpr he)
    unfold P575.selected at hcr hk
    rw [hhalf he] at hcr hk
    have hsup := sup_dilation (by omega) (point_mono hw 1 a _ _)
      (point_margin_dilation hw hR a _ _ hk hcr)
    have hkd := point_kind hw hR a _ _ hk hcr
    have hdist := point_dist_dilation hw hR a _ _ hk hcr q k
    have hg : P575.Guard (w 1 a) ↔ P575.Guard (w 0 a) := by
      unfold P575.Guard S20.Protected passageOf
      dsimp only
      rw [hhalf he, hsup, hkd, hiff, ENNReal.mul_eq_top]
      simp [hR0]
    have hs1 : P575.selected (w 1 a) = (w 1 a).aperture (positiveHalf (w 0 a).main).coordinate
        (!(positiveHalf (w 0 a).main).forward) := by
      unfold P575.selected
      rw [hhalf he]
    unfold P575.helperScore
    by_cases h : P575.Guard (w 0 a)
    · rw [ite_eq_left h, ite_eq_left (hg.mpr h), hs1]
      exact hdist
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hg.mp h'), mul_zero]
  · unfold P575.helperScore
    rw [ite_eq_right fun h : P575.Guard (w 0 a) => he h.1,
      ite_eq_right fun h : P575.Guard (w 1 a) => he (hiff.mp h.1), mul_zero]

end CriticalFK.P1393
