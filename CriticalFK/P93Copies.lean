import MoT.S03A9AE
import CriticalFK.S04DefsEstimates

/-! Copies of the reference mass in small disks, with one harmonic majorant
for all parameters. `mass γ x r T J` is the boundary mass, in the units
`νγ/(2-γ)`, of the reflected Dirichlet field on the half-disk. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open MoT.S03A9A LQGMetric
open InteractingSLE.GFF (IsMarkovDecomposition IsHarmRep restrictDist)
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

abbrev law (x r : ℝ) : Measure (Fld (ballW x r)) := gffLaw (ballW x r) (fun _ => 0)

theorem law_gff (x r : ℝ) : GFF (law x r) id (fun _ => 0) :=
  Lib.N25_2.gff_gffLaw (zbAdmissible_of_isBounded Metric.isBounded_ball) locallyIntegrableOn_zero

instance law_prob (x r : ℝ) : IsProbabilityMeasure (law x r) := (S03S2.gff_iff_zb.1 (law_gff x r)).1

/-- Boundary mass of the reflected field, in initial units. -/
def mass (γ x r : ℝ) (T : Fld (ballW x r)) (J : Set ℝ) : ℝ≥0∞ :=
  S04.boundaryBelow γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) T) J

/-- The middle half of the diameter. -/
def mid (x r : ℝ) : Set ℝ := Ioo (x - r / 2) (x + r / 2)

theorem mass_eq (γ x r : ℝ) (T : Fld (ballW x r)) (J : Set ℝ) :
    mass γ x r T J = (ENNReal.ofReal (S04.gap γ))⁻¹ *
      edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) T) J := rfl

theorem measurable_mass (γ x r : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable fun T : Fld (ballW x r) => mass γ x r T J := by
  simp only [mass_eq]
  exact ((Measure.measurable_coe hJ).comp (((S03A2M.choice_borel γ).2 _ _ (flat_half x r)).1.comp
    (S03F1.measurable_evenFld S03S2.ball_star (S03S2.half_le x r)))).const_mul _

variable {x y r s : ℝ}

theorem gQ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : 0 ≤ γ / 2 * MoT.Q γ ∧ γ / 2 * MoT.Q γ ≤ 2 := by
  have h : γ / 2 * MoT.Q γ = 1 + γ ^ 2 / 4 := by
    unfold MoT.Q QuantumZipper.Qc
    field_simp [hγ.1.ne']
    ring
  rw [h]
  constructor <;> nlinarith [hγ.1, hγ.2]

/-- The mass of the middle of a small half-disk against that of the copy of
the small field, in both directions. -/
theorem edge_copy {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hr : 0 < r) (hs : 0 < s) (hle : ballW y s ≤ ballW x r)
    {T : Fld (ballW x r)} {T' : Fld (ballW y s)}
    (hT : EdgeGood γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) T))
    (hT' : EdgeGood γ (Ioo (y - s) (y + s)) (S03F1.evenFld (halfBallW y s) T')) {g : ℂ → ℝ} {M : ℝ}
    (hg : ContinuousOn g (Metric.ball (y : ℂ) s))
    (he : restrictField (ballW y s) T = T' + regular (ballW y s) g) (_ : 0 ≤ M)
    (hM : ∀ w ∈ Metric.closedBall (y : ℂ) (s / 2), |g w| ≤ M) :
    ENNReal.ofReal (Real.exp (-(2 * |Real.log (s / r)| + 2 * M))) *
        mass γ x r (S03F1.comp (ballW x r) (sim x y r s) T') (mid x r) ≤ mass γ x r T (mid y s) ∧
      mass γ x r T (mid y s) ≤ ENNReal.ofReal (Real.exp (2 * |Real.log (s / r)| + 2 * M)) *
        mass γ x r (S03F1.comp (ballW x r) (sim x y r s) T') (mid x r) := by
  have hψ := sim_half (x := x) (y := y) hr hs
  have hst : ∀ z ∈ Metric.ball (x : ℂ) r,
      sim (x : ℂ) y r s (star z) = star (sim (x : ℂ) y r s z) := fun z _ => by
    have hc : ∀ t : ℝ, star (t : ℂ) = t := Complex.conj_ofReal
    unfold sim
    rw [star_add, star_mul', star_sub, hc, hc, hc]
  obtain ⟨-, -, a1, a2⟩ := S03A4.edge_chart hγ (flat_half y s) hT' (sim_chart (x := x) hr hs)
  have b2 := edge_add (flat_half x r) a1 (u := fun _ => -(MoT.Q γ * Real.log (s / r))) continuousOn_const
  have hev : ContinuousOn (S03S2.evenFn g) (Metric.ball (y : ℂ) s) :=
    S03S2.evenFn_cont S03S2.ball_star hg
  have c2 := edge_add (flat_half y s) hT' (u := S03S2.evenFn g) (hev.mono (line_sub y s))
  obtain ⟨-, -, -, d2⟩ := S03A4.edge_chart hγ (flat_half x r) hT (chart_incl hle)
  have e1 : edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r)
        (S03F1.comp (ballW x r) (sim x y r s) T')) (mid x r) =
      ENNReal.ofReal (Real.exp (-(γ / 2 * (MoT.Q γ * Real.log (s / r))))) *
        edgeLen γ (Ioo (y - s) (y + s)) (S03F1.evenFld (halfBallW y s) T') (mid y s) := by
    rw [mid, ← S03S2.even_comp (sim_conf hr hs) hψ hst, comp_eq γ hr hs hψ, b2, withDensity_const,
      Measure.smul_apply, smul_eq_mul, a2 _ (half_sub hr) measurableSet_Ioo, sim_Ioo hr hs, mul_neg]
    rfl
  have e2 : edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) T) (mid y s) =
      edgeLen γ (Ioo (y - s) (y + s)) (S03F1.evenFld (halfBallW y s) T' +
        regular (halfBallW y s) (S03S2.evenFn g)) (mid y s) := by
    have hle' : halfBallW y s ≤ halfBallW x r := fun z hz => ⟨hle hz.1, hz.2⟩
    have := d2 _ (half_sub hs) measurableSet_Ioo
    rw [S03S2.chg_incl γ hle', even_rest hle, he, S03S2.even_add S03S2.ball_star (S03S2.half_le y s),
      S03S2.even_reg S03S2.ball_star (S03S2.half_le y s) hg, image_id] at this
    exact this.symm
  set L := Real.log (s / r) with hL
  have hq := gQ hγ
  have hQL : |γ / 2 * (MoT.Q γ * L)| ≤ 2 * |L| := by
    rw [← mul_assoc, abs_mul, abs_of_nonneg hq.1]
    exact mul_le_mul_of_nonneg_right hq.2 (abs_nonneg _)
  have hgb : ∀ t ∈ mid y s, |γ / 2 * S03S2.evenFn g t| ≤ 2 * M := fun t ht => by
    have h2 := hM t (Metric.ball_subset_closedBall (real_ball.2 ht))
    have h3 : S03S2.evenFn g t = (√2)⁻¹ * 2 * g t := by
      unfold S03S2.evenFn
      rw [show star (t : ℂ) = t from Complex.conj_ofReal t]; ring
    have h4 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
    have h5 : 0 ≤ (√2)⁻¹ := by positivity
    have h6 : |γ / 2 * S03S2.evenFn g t| = γ * (√2)⁻¹ * |g t| := by
      rw [h3, show γ / 2 * ((√2)⁻¹ * 2 * g t) = γ * (√2)⁻¹ * g t by ring, abs_mul,
        abs_of_nonneg (mul_nonneg hγ.1.le h5)]
    rw [h6]
    have h7 : γ * (√2)⁻¹ ≤ 2 := by nlinarith [hγ.1, hγ.2]
    exact mul_le_mul h7 h2 (abs_nonneg _) (by norm_num)
  set N := edgeLen γ (Ioo (y - s) (y + s)) (S03F1.evenFld (halfBallW y s) T') (mid y s)
  have k1 := abs_le.1 hQL
  constructor
  · rw [mass_eq, mass_eq, mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [e1, e2, c2, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine le_trans ?_ (dens_ge (a := ENNReal.ofReal (Real.exp (-(2 * M)))) measurableSet_Ioo
      fun t ht => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (hgb t ht)).1))
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) N
    linarith [k1.1]
  · rw [mass_eq, mass_eq, mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [e1, e2, c2, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      withDensity_apply _ (show MeasurableSet (mid y s) from measurableSet_Ioo)]
    refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (Real.exp (2 * M))) measurableSet_Ioo
      fun t ht => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (hgb t ht)).2)).trans ?_
    rw [setLIntegral_const]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) N
    linarith [k1.2]

/-- The comparison for one component of a Markov decomposition. -/
theorem copy_of_markov (hr : 0 < r) (hs : 0 < s) {V : Window} (hVB : V ≤ ballW x r)
    {G : Fld (ballW x r) → Fld (ballW x r)}
    (hM : IsMarkovDecomposition V (ballW x r) id G (law x r)) (hDV : ballW y s ≤ V)
    (hop : IsOpen ((V : Set ℂ) \ ballW y s)) {K : Set ℂ} (hK : Metric.closedBall (y : ℂ) (s / 2) ⊆ K)
    {p : ℝ} {E : Fld (ballW x r) → ℝ≥0∞}
    (hE : ∀ᵐ T ∂law x r, ∀ g, IsHarmRep V (restrictDist V (T - G T)) g → ∀ w ∈ K,
      ENNReal.ofReal (Real.exp (2 * p * |g w|)) ≤ E (T - G T))
    {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ T ∂law x r, ∃ k : ℝ, 0 ≤ k ∧
      ENNReal.ofReal (Real.exp (p * k)) ≤
        ENNReal.ofReal (Real.exp (p * (2 * |Real.log (s / r)|))) * E (T - G T) ∧
      ENNReal.ofReal (Real.exp (-k)) * mass γ x r (S03F1.comp (ballW x r) (sim x y r s)
        (restrictField (ballW y s) (restrictDist V (G T)))) (mid x r) ≤ mass γ x r T (mid y s) ∧
      mass γ x r T (mid y s) ≤ ENNReal.ofReal (Real.exp k) * mass γ x r (S03F1.comp (ballW x r)
        (sim x y r s) (restrictField (ballW y s) (restrictDist V (G T)))) (mid x r) := by
  have hW := hM.isZeroBoundaryGFF
  have hZ' : IsZeroBoundaryGFF (ballW y s)
      (fun T => restrictField (ballW y s) (restrictDist V (G T))) (law x r) := comp_zb' hDV hop hW
  filter_upwards [hE, hM.ae_harmonic, ae_edge hγ (law_gff x r),
    ae_edge hγ (S03S2.gff_iff_zb.2 ⟨inferInstance, hZ'⟩)] with T h1 ⟨g, hg, hgφ⟩ h2 h3
  have hgc : ContinuousOn g (Metric.ball (y : ℂ) s) :=
    fun w hw => (hg w (hDV hw)).1.continuousAt.continuousWithinAt
  have hKs : Metric.closedBall (y : ℂ) (s / 2) ⊆ Metric.ball (y : ℂ) s :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall (y : ℂ) (s / 2)).exists_isMaxOn
    ⟨(y : ℂ), Metric.mem_closedBall_self (by positivity)⟩ (hgc.mono hKs).abs
  have h4 : restrictField (ballW y s) T =
      restrictField (ballW y s) (restrictDist V (G T)) + regular (ballW y s) g := by
    have e : restrictField V T = restrictDist V (G T) + regular V g := by
      rw [← S03F2.eq_regular hgφ, ← Lib.N25_2.restrictField_eq hVB,
        ← Lib.N25_2.restrictField_eq hVB, ← S03S2.rest_add hVB]
      congr 1
      exact (add_sub_cancel (G T) T).symm
    rw [← S03S2.rest_rest hDV hVB, e, S03S2.rest_add hDV]
    congr 1
    exact S03S2.rest_reg hDV
      (S03S2.loc_cont fun w hw => (hg w hw).1.continuousAt.continuousWithinAt)
  have h5 := edge_copy hγ hr hs (hDV.trans hVB) h2 h3 hgc h4 (abs_nonneg (g w₀)) fun w hw => hmax hw
  refine ⟨_, by positivity, ?_, h5.1, h5.2⟩
  rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  rw [show p * (2 * |g w₀|) = 2 * p * |g w₀| by ring]
  exact h1 g ⟨hg, hgφ⟩ w₀ (hK hw₀)

/-- One copy: the mass of the middle of any half-disk inside is, up to a
factor with exponential moments, the reference mass of a field of the same law. -/
theorem one_copy (hr : 0 < r) (hs : 0 < s) (hle : ballW y s ≤ ballW x r) (p : ℝ) :
    ∃ (Y : Fld (ballW x r) → Fld (ballW x r)) (D : Fld (ballW x r) → ℝ≥0∞),
      Measurable Y ∧ (law x r).map Y = law x r ∧ ∫⁻ T, D T ∂law x r ≠ ⊤ ∧
      ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ᵐ T ∂law x r, ∃ k : ℝ, 0 ≤ k ∧ ENNReal.ofReal (Real.exp (p * k)) ≤ D T ∧
        ENNReal.ofReal (Real.exp (-k)) * mass γ x r (Y T) (mid x r) ≤ mass γ x r T (mid y s) ∧
        mass γ x r T (mid y s) ≤ ENNReal.ofReal (Real.exp k) * mass γ x r (Y T) (mid x r) := by
  have hB : Bornology.IsBounded (ballW x r : Set ℂ) := Metric.isBounded_ball
  have hh : IsZeroBoundaryGFF (ballW x r) id (law x r) := (S03S2.gff_iff_zb.1 (law_gff x r)).2
  obtain ⟨G, hGm, hG⟩ := InteractingSLE.GFF.exists_markovMap hle (zbAdmissible_of_isBounded hB)
  have hM := hG hh
  have hop : IsOpen ((ballW y s : Set ℂ) \ ballW y s) := by rw [sdiff_self]; exact isOpen_empty
  obtain ⟨E, hEm, hEf, hE⟩ := harm_sup hB hle hh hM (isCompact_closedBall (y : ℂ) (s / 2))
    (Metric.closedBall_subset_ball (by linarith)) (2 * p)
  have hZ' := comp_zb' (P := law x r) le_rfl hop hM.isZeroBoundaryGFF
  have hY := (S03S2.gff_iff_zb.1 (S03S2.comp_zb (sim_conf (z := (x : ℂ)) (ζ := y) hr hs)
    (sim_onto hr hs) (S03S2.gff_iff_zb.2 ⟨inferInstance, hZ'⟩))).2
  refine ⟨_, fun T => ENNReal.ofReal (Real.exp (p * (2 * |Real.log (s / r)|))) * E (T - G T),
    hY.measurable, Lib.N25_2.map_eq_gffLaw_zero (zbAdmissible_of_isBounded hB) hY, ?_,
    fun γ hγ => copy_of_markov hr hs hle hM le_rfl hop Subset.rfl hE hγ⟩
  have hRm : Measurable fun T : Fld (ballW x r) => T - G T := measurable_distOn_iff.2 fun φ =>
    (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hGm)
  have hEr : Measurable fun T : Fld (ballW x r) => E (T - G T) := hEm.comp hRm
  change ∫⁻ T, ENNReal.ofReal (Real.exp (p * (2 * |Real.log (s / r)|))) * E (T - G T) ∂law x r ≠ ⊤
  rw [lintegral_const_mul _ hEr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEf

/-- Two independent copies below the reference mass, with one independent
majorant for all parameters. -/
theorem two_copies (hr : 0 < r) (p : ℝ) :
    ∃ (Y : Fin 2 → Fld (ballW x r) → Fld (ballW x r)) (D : Fld (ballW x r) → ℝ≥0∞),
      (∀ i, Measurable (Y i)) ∧ (∀ i, (law x r).map (Y i) = law x r) ∧ Measurable D ∧
      IndepFun (Y 0) (Y 1) (law x r) ∧ IndepFun (fun T => (Y 0 T, Y 1 T)) D (law x r) ∧
      ∫⁻ T, D T ∂law x r ≠ ⊤ ∧
      ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ i, ∀ᵐ T ∂law x r, ∃ b : ℝ, 0 < b ∧
        ENNReal.ofReal (b ^ (-p)) ≤ D T ∧
        ENNReal.ofReal b * mass γ x r (Y i T) (mid x r) ≤ mass γ x r T (mid x r) := by
  have hs : 0 < r / 8 := by positivity
  let y : Fin 2 → ℝ := fun i => x + r * off i
  obtain ⟨hζ, hd⟩ := geom hr (z := (x : ℂ)) (ζ := fun i => (y i : ℂ)) fun i => Complex.ofReal_add _ _
  have hsub : ∀ i, ballW (y i) (r / 8) ≤ ballW x r :=
    fun i => Metric.ball_subset_ball' (by rw [hζ i]; linarith)
  have hh2 : ∀ i, mid (y i) (r / 8) ⊆ mid x r := fun i t ht =>
    real_ball.1 (Metric.ball_subset_ball' (by rw [hζ i]; linarith) (real_ball.2 ht))
  have hB : Bornology.IsBounded (ballW x r : Set ℂ) := Metric.isBounded_ball
  let D : Fin 2 → Window := fun i => ballW (y i) (r / 8)
  let V : Window := D 0 ⊔ D 1
  have hVB : V ≤ ballW x r := sup_le (hsub 0) (hsub 1)
  have hVb : Bornology.IsBounded (V : Set ℂ) := hB.subset hVB
  have hDV : ∀ i, D i ≤ V := fun i => by fin_cases i; exacts [le_sup_left, le_sup_right]
  have hVe : (V : Set ℂ) = (D 0 : Set ℂ) ∪ D 1 := rfl
  have hdD : Pairwise fun i j => Disjoint (D i : Set ℂ) (D j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  have hop : ∀ i, IsOpen ((V : Set ℂ) \ D i) := by
    intro i
    fin_cases i
    · have : (V : Set ℂ) \ D 0 = D 1 := by rw [hVe, union_sdiff_left]; exact hd.symm.sdiff_eq_left
      exact this ▸ (D 1).isOpen
    · have : (V : Set ℂ) \ D 1 = D 0 := by rw [hVe, union_sdiff_right]; exact hd.sdiff_eq_left
      exact this ▸ (D 0).isOpen
  have hh : IsZeroBoundaryGFF (ballW x r) id (law x r) := (S03S2.gff_iff_zb.1 (law_gff x r)).2
  obtain ⟨G, hGm, hG⟩ := InteractingSLE.GFF.exists_markovMap hVB (zbAdmissible_of_isBounded hB)
  have hM := hG hh
  have hW := hM.isZeroBoundaryGFF
  let Z' : (i : Fin 2) → Fld (ballW x r) → Fld (D i) :=
    fun i T => restrictField (D i) (restrictDist V (G T))
  have hZ' : ∀ i, IsZeroBoundaryGFF (D i) (Z' i) (law x r) := fun i => comp_zb' (hDV i) (hop i) hW
  have hZ'i := comp_indep hVb hDV hdD hop hW
  let c' : (i : Fin 2) → Fld (D i) → Fld (ballW x r) :=
    fun i => S03F1.comp (ballW x r) (sim x (y i) r (r / 8))
  have hc'm : ∀ i, Measurable (c' i) := fun i => S03F1.measurable_comp (sim_conf hr hs)
  have hY : ∀ i, IsZeroBoundaryGFF (ballW x r) (fun T => c' i (Z' i T)) (law x r) := fun i =>
    (S03S2.gff_iff_zb.1 (S03S2.comp_zb (sim_conf hr hs) (sim_onto hr hs)
      (S03S2.gff_iff_zb.2 ⟨inferInstance, hZ' i⟩))).2
  let K : Set ℂ := Metric.closedBall (y 0 : ℂ) (r / 8 / 2) ∪ Metric.closedBall (y 1 : ℂ) (r / 8 / 2)
  have hKi : ∀ i, Metric.closedBall (y i : ℂ) (r / 8 / 2) ⊆ K := fun i => by
    fin_cases i; exacts [subset_union_left, subset_union_right]
  have hKs : ∀ i, Metric.closedBall (y i : ℂ) (r / 8 / 2) ⊆ Metric.ball (y i : ℂ) (r / 8) :=
    fun i => Metric.closedBall_subset_ball (by linarith)
  obtain ⟨E, hEm, hEf, hE⟩ := harm_sup hB hVB hh hM (K := K)
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
    (union_subset ((hKs 0).trans (hDV 0)) ((hKs 1).trans (hDV 1))) (2 * p)
  have hRm : Measurable fun T : Fld (ballW x r) => T - G T := measurable_distOn_iff.2 fun φ =>
    (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hGm)
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (p * (2 * |Real.log (r / 8 / r)|)))
  refine ⟨fun i T => c' i (Z' i T), fun T => a * E (T - G T), fun i => (hY i).measurable,
    fun i => Lib.N25_2.map_eq_gffLaw_zero (zbAdmissible_of_isBounded hB) (hY i),
    (hEm.comp hRm).const_mul a, ?_, ?_, ?_, fun γ hγ i => ?_⟩
  · exact (hZ'i.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp (hc'm 0) (hc'm 1)
  · have hm : ∀ i, Measurable fun T : Fld (ballW x r) =>
        c' i (restrictField (D i) (restrictDist V T)) := fun i =>
      (hc'm i).comp ((Lib.N2_3R.measurable_restrictField (hDV i)).comp
        (InteractingSLE.GFF.measurable_restrictDist V))
    exact hM.indepFun.comp ((hm 0).prodMk (hm 1)) (hEm.const_mul a)
  · have hEr : Measurable fun T : Fld (ballW x r) => E (T - G T) := hEm.comp hRm
    change ∫⁻ T, a * E (T - G T) ∂law x r ≠ ⊤
    rw [lintegral_const_mul _ hEr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEf
  · filter_upwards [copy_of_markov hr hs hVB hM (hDV i) (hop i) (hKi i) hE hγ]
      with T ⟨k, hk, h1, h2, _⟩
    refine ⟨Real.exp (-k), Real.exp_pos _, ?_, h2.trans (measure_mono (hh2 i))⟩
    rw [← Real.exp_mul, show -k * -p = p * k by ring]
    exact h1

end CriticalFK.P93
