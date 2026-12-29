import CriticalFK.S09StatementsSampling
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Topology.Instances.Matrix

/-! Exact adjustment of three marks. The homeomorphisms are Möbius maps whose matrices tend
to the identity; the homotopy to the identity runs along the segment of matrices. -/
noncomputable section
open Set Filter Topology Matrix
namespace CriticalFK.P181

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Vec := Fin 2 → ℂ

/-- The point of the sphere with given homogeneous coordinates. -/
def toS (v : Vec) : ST3.Sphere := if v 1 = 0 then OnePoint.infty else (((v 1)⁻¹ * v 0 : ℂ) : OnePoint ℂ)

theorem toS_eq (v : Vec) (h : v ≠ 0) :
    toS v = (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ v h) :=
  (OnePoint.equivProjectivization_symm_apply_mk ℂ v h).symm

theorem ne_zero_iff (v : Vec) : v ≠ 0 ↔ v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  rw [Ne, funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply]
  tauto

theorem toS_smul {c : ℂ} (hc : c ≠ 0) (v : Vec) : toS (c • v) = toS v := by
  unfold toS
  by_cases h : v 1 = 0
  · simp [h]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, h, or_self, ite_false]
    congr 1
    field_simp

theorem toS_continuousAt {v : Vec} (hv : v ≠ 0) : ContinuousAt toS v := by
  by_cases h : v 1 = 0
  · have h0 : 0 < ‖v 0‖ := norm_pos_iff.2 (((ne_zero_iff v).1 hv).resolve_right (by simp [h]))
    have hval : toS v = OnePoint.infty := ite_eq_left h
    rw [ContinuousAt, hval, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hev : ∀ᶠ w : Vec in 𝓝 v, R * ‖w 1‖ < ‖w 0‖ := by
      apply ContinuousAt.eventually_lt
        (continuous_const.mul (continuous_apply (1 : Fin 2)).norm).continuousAt
        (continuous_apply (0 : Fin 2)).norm.continuousAt
      simpa [h] using h0
    filter_upwards [hev] with w hw
    unfold toS
    split_ifs with h1
    · right; rfl
    · left
      refine ⟨_, fun hmem => ?_, rfl⟩
      have := hR _ hmem
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 h1)] at this
      linarith [mul_comm R ‖w 1‖]
  · have hev : ∀ᶠ w : Vec in 𝓝 v, w 1 ≠ 0 :=
      (continuous_apply 1).continuousAt.eventually_ne h
    have hc : ContinuousAt (fun w : Vec => (((w 1)⁻¹ * w 0 : ℂ) : OnePoint ℂ)) v :=
      OnePoint.continuous_coe.continuousAt.comp
        (((continuous_apply 1).continuousAt.inv₀ h).mul (continuous_apply 0).continuousAt)
    refine hc.congr ?_
    filter_upwards [hev] with w hw
    exact (ite_eq_right hw).symm

/-- Homogeneous coordinates which are continuous at a given point. -/
theorem exists_lift (q : ST3.Sphere) : ∃ l : ST3.Sphere → Vec, ContinuousAt l q ∧
    ∀ x, l x ≠ 0 ∧ toS (l x) = x := by
  induction q using OnePoint.rec with
  | infty =>
    refine ⟨fun x => OnePoint.elim x (![1, 0] : Vec)
      (fun z : ℂ => if z = 0 then (![0, 1] : Vec) else ![1, z⁻¹]),
      ?_, fun x => ?_⟩
    · rw [OnePoint.continuousAt_infty']
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      have h1 : Tendsto (fun z : ℂ => (![1, z⁻¹] : Vec)) (Bornology.cobounded ℂ)
          (𝓝 ![1, 0]) := by
        rw [tendsto_pi_nhds, Fin.forall_fin_two]
        exact ⟨tendsto_const_nhds, tendsto_inv₀_cobounded⟩
      refine h1.congr' ?_
      filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
      simp [hz]
    · induction x using OnePoint.rec with
      | infty => simp [toS]
      | coe z =>
        by_cases hz : z = 0
        · simp [toS, hz]
        · simp [toS, hz]
  | coe a =>
    refine ⟨fun x => OnePoint.elim x (![1, 0] : Vec) (fun z : ℂ => (![z, 1] : Vec)), ?_, fun x => ?_⟩
    · rw [OnePoint.continuousAt_coe]
      apply Continuous.continuousAt
      refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · exact continuous_id
      · exact continuous_const
    · induction x using OnePoint.rec with
      | infty => simp [toS]
      | coe z => simp [toS]

def lift0 (x : ST3.Sphere) : Vec := (exists_lift OnePoint.infty).choose x
theorem lift0_ne (x : ST3.Sphere) : lift0 x ≠ 0 := ((exists_lift _).choose_spec.2 x).1
theorem toS_lift0 (x : ST3.Sphere) : toS (lift0 x) = x := ((exists_lift _).choose_spec.2 x).2

/-- The Möbius map of a matrix. -/
def act (M : Mat) (x : ST3.Sphere) : ST3.Sphere := toS (M *ᵥ lift0 x)

theorem mulVec_ne {M : Mat} (hM : M.det ≠ 0) {v : Vec} (hv : v ≠ 0) : M *ᵥ v ≠ 0 :=
  fun h => hv (Matrix.eq_zero_of_mulVec_eq_zero hM h)

theorem act_toS (M : Mat) {v : Vec} (hv : v ≠ 0) :
    act M (toS v) = toS (M *ᵥ v) := by
  have h : toS (lift0 (toS v)) = toS v := toS_lift0 _
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • v = lift0 (toS v) := by
    generalize lift0 (toS v) = w, lift0_ne (toS v) = hw at h
    rw [toS_eq _ hw, toS_eq _ hv, Equiv.apply_eq_iff_eq, Projectivization.mk_eq_mk_iff'] at h
    exact h
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact lift0_ne (toS v) (by rw [← hc, zero_smul])
  rw [act, ← hc, Matrix.mulVec_smul, toS_smul hc0]

theorem act_one (x : ST3.Sphere) : act 1 x = x := by rw [act, Matrix.one_mulVec, toS_lift0]

theorem act_mul (M : Mat) {N : Mat} (hN : N.det ≠ 0) (x : ST3.Sphere) :
    act M (act N x) = act (M * N) x := by
  rw [act.eq_def N, act_toS M (mulVec_ne hN (lift0_ne x)), Matrix.mulVec_mulVec, act]

theorem act_continuousAt {M : Mat} (hM : M.det ≠ 0) (x : ST3.Sphere) :
    ContinuousAt (fun p : Mat × ST3.Sphere => act p.1 p.2) (M, x) := by
  obtain ⟨l, hl, h⟩ := exists_lift x
  have h1 : ContinuousAt (fun p : Mat × ST3.Sphere => p.1 *ᵥ l p.2) (M, x) := by
    have h2 : ContinuousAt (fun p : Mat × ST3.Sphere => (p.1, l p.2)) (M, x) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := (M, x)) hl continuousAt_snd)
    have h3 : Continuous (fun p : Mat × Vec => p.1 *ᵥ p.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact ContinuousAt.comp (f := fun p : Mat × ST3.Sphere => (p.1, l p.2)) (x := (M, x))
      h3.continuousAt h2
  have h4 : ContinuousAt (fun p : Mat × ST3.Sphere => toS (p.1 *ᵥ l p.2)) (M, x) :=
    ContinuousAt.comp (f := fun p : Mat × ST3.Sphere => p.1 *ᵥ l p.2) (x := (M, x))
      (toS_continuousAt (mulVec_ne hM (h x).1)) h1
  refine h4.congr ?_
  refine Eventually.of_forall fun p => ?_
  change toS (p.1 *ᵥ l p.2) = act p.1 p.2
  rw [← act_toS p.1 (h p.2).1, (h p.2).2]

theorem act_continuous {M : Mat} (hM : M.det ≠ 0) : Continuous (act M) :=
  continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (f := fun y : ST3.Sphere => (M, y)) (x := x) (act_continuousAt hM x)
      (by fun_prop)

def mobius (M : Mat) (hM : M.det ≠ 0) : ST3.Sphere ≃ₜ ST3.Sphere where
  toFun := act M
  invFun := act M⁻¹
  left_inv x := by
    rw [act_mul _ hM,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), act_one]
  right_inv x := by
    rw [act_mul _ (by simpa [Matrix.det_nonsing_inv] using hM),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), act_one]
  continuous_toFun := act_continuous hM
  continuous_invFun := act_continuous (by simpa [Matrix.det_nonsing_inv] using hM)

/-- The segment from the identity matrix. -/
def seg (M : Mat) (t : ℝ) : Mat := 1 + (t : ℂ) • (M - 1)

theorem continuous_seg : Continuous fun p : Mat × ℝ => seg p.1 p.2 := by
  unfold seg
  fun_prop

theorem eventually_seg : ∀ᶠ M : Mat in 𝓝 1, ∀ t ∈ Icc (0 : ℝ) 1, (seg M t).det ≠ 0 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  apply (continuous_seg.matrix_det).continuousAt.eventually_ne
  simp [seg]

theorem eventually_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : Mat in 𝓝 1, ∀ x : ST3.Sphere, dist (act M x) x < ε := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Mat))
    (P := fun M (x : ST3.Sphere) => dist (act M x) x < ε) (fun x _ => by
      have hc := (act_continuousAt (M := 1) (by simp) x).dist
        (continuousAt_snd (p := ((1 : Mat), x)))
      exact hc.eventually_lt continuousAt_const (by simpa [act_one] using hε))
  filter_upwards [h] with M hM x using hM x (mem_univ x)

theorem homotopic_mobius {M : Mat} (h : ∀ t ∈ Icc (0 : ℝ) 1, (seg M t).det ≠ 0)
    (hM : M.det ≠ 0) :
    ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere)
      ⟨mobius M hM, (mobius M hM).continuous⟩ := by
  refine ⟨⟨⟨fun p => act (seg M p.1) p.2, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    refine ContinuousAt.comp (f := fun p : unitInterval × ST3.Sphere => (seg M p.1, p.2)) (x := p)
      (act_continuousAt (h p.1 p.1.2) p.2) ?_
    apply Continuous.continuousAt
    refine Continuous.prodMk ?_ continuous_snd
    exact continuous_seg.comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_fst))
  · simp [seg, act_one]
  · simp [seg, mobius]

/-- The determinant of two homogeneous coordinate vectors. -/
def D (v w : Vec) : ℂ := v 0 * w 1 - v 1 * w 0

theorem D_ne {v w : Vec} (hv : v ≠ 0) (hw : w ≠ 0) (h : toS v ≠ toS w) : D v w ≠ 0 := by
  intro hD
  apply h
  unfold D at hD
  rw [ne_zero_iff] at hv hw
  unfold toS
  by_cases h1 : v 1 = 0 <;> by_cases h2 : w 1 = 0
  · simp [h1, h2]
  · simp_all
  · simp_all
  · rw [ite_eq_right h1, ite_eq_right h2]
    congr 1
    field_simp
    linear_combination hD

/-- The matrix which carries `0, 1, ∞` (in another order) to the three points. -/
def frame (u : Fin 3 → Vec) : Mat :=
  !![D (u 2) (u 1) * u 0 0, D (u 0) (u 2) * u 1 0;
     D (u 2) (u 1) * u 0 1, D (u 0) (u 2) * u 1 1]

def base : Fin 3 → Vec := ![![1, 0], ![0, 1], ![1, 1]]

theorem base_ne (i : Fin 3) : base i ≠ 0 := by
  rw [ne_zero_iff]; fin_cases i <;> simp [base]

/-- The three points are pairwise distinct, read in homogeneous coordinates. -/
def Good (u : Fin 3 → Vec) : Prop := D (u 0) (u 1) ≠ 0 ∧ D (u 2) (u 1) ≠ 0 ∧ D (u 0) (u 2) ≠ 0

theorem frame_det (u : Fin 3 → Vec) :
    (frame u).det = D (u 2) (u 1) * D (u 0) (u 2) * D (u 0) (u 1) := by
  rw [frame, Matrix.det_fin_two_of, D.eq_def (u 0) (u 1)]; ring

theorem frame_base {u : Fin 3 → Vec} (h : Good u) (i : Fin 3) :
    toS (frame u *ᵥ base i) = toS (u i) := by
  obtain ⟨h1, h2, h3⟩ := h
  fin_cases i
  · refine (congrArg toS ?_).trans (toS_smul h2 (u 0))
    ext j; fin_cases j <;> simp [frame, base, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine (congrArg toS ?_).trans (toS_smul h3 (u 1))
    ext j; fin_cases j <;> simp [frame, base, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine (congrArg toS ?_).trans (toS_smul h1 (u 2))
    ext j; fin_cases j <;>
      simp [frame, base, Matrix.mulVec, dotProduct, Fin.sum_univ_two, D] <;> ring

theorem continuous_D (i j : Fin 3) : Continuous fun u : Fin 3 → Vec => D (u i) (u j) := by
  unfold D; fun_prop

theorem continuous_frame : Continuous frame := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [frame] <;>
    exact (continuous_D _ _).mul (by fun_prop)

theorem homotopic_congr {f g : ST3.Sphere ≃ₜ ST3.Sphere} (h : f = g)
    (hg : ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨g, g.continuous⟩) :
    ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨f, f.continuous⟩ := by
  subst h; exact hg

theorem TripleAdjustment_of : CriticalFK.S09.TripleAdjustment := by
  classical
  intro p q hq hp
  choose l hl hls using fun i => exists_lift (q i)
  set w : Fin 3 → Vec := fun i => l i (q i) with hw
  set u : ℕ → Fin 3 → Vec := fun n i => l i (p n i) with hu
  have hlim : Tendsto u atTop (𝓝 w) := tendsto_pi_nhds.2 fun i => (hl i).tendsto.comp (hp i)
  have hD : ∀ i j, i ≠ j → D (w i) (w j) ≠ 0 := fun i j hij =>
    D_ne (hls i _).1 (hls j _).1 (by
      rw [(hls i _).2, (hls j _).2]; exact fun h => hij (hq h))
  have hgw : Good w := ⟨hD _ _ (by decide), hD _ _ (by decide), hD _ _ (by decide)⟩
  have hdet : ∀ {v}, Good v → (frame v).det ≠ 0 := fun {v} h => by
    rw [frame_det]; exact mul_ne_zero (mul_ne_zero h.2.1 h.2.2) h.1
  have hgu : ∀ᶠ n in atTop, Good (u n) :=
    (((continuous_D 0 1).continuousAt.tendsto.comp hlim).eventually_ne hgw.1).and
      ((((continuous_D 2 1).continuousAt.tendsto.comp hlim).eventually_ne hgw.2.1).and
        (((continuous_D 0 2).continuousAt.tendsto.comp hlim).eventually_ne hgw.2.2))
  let M : ℕ → Mat := fun n => frame w * (frame (u n))⁻¹
  have hM : Tendsto M atTop (𝓝 1) := by
    have hf : Tendsto (fun n => frame (u n)) atTop (𝓝 (frame w)) :=
      continuous_frame.continuousAt.tendsto.comp hlim
    have hi : Tendsto (fun n => (frame (u n))⁻¹) atTop (𝓝 (frame w)⁻¹) := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (((continuous_id.matrix_det).continuousAt.tendsto.comp hf).inv₀ (hdet hgw)).smul
        ((continuous_id.matrix_adjugate).continuousAt.tendsto.comp hf)
    have := (tendsto_const_nhds (x := frame w)).mul hi
    rwa [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet hgw))] at this
  have hsegM : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, (seg (M n) t).det ≠ 0 :=
    hM.eventually eventually_seg
  have hone : ∀ n, (∀ t ∈ Icc (0 : ℝ) 1, (seg (M n) t).det ≠ 0) → (M n).det ≠ 0 := fun n h => by
    simpa [seg] using h 1 (by simp)
  let A : ℕ → ST3.Sphere ≃ₜ ST3.Sphere := fun n =>
    if h : ∀ t ∈ Icc (0 : ℝ) 1, (seg (M n) t).det ≠ 0 then mobius (M n) (hone n h)
    else Homeomorph.refl _
  have hA : ∀ n, (∀ t ∈ Icc (0 : ℝ) 1, (seg (M n) t).det ≠ 0) → ∀ x, A n x = act (M n) x :=
    fun n h x => by simp only [A, dite_eq_left h]; rfl
  refine ⟨A, fun n => ?_, fun ε hε => ?_, ?_⟩
  · by_cases h : ∀ t ∈ Icc (0 : ℝ) 1, (seg (M n) t).det ≠ 0
    · have : A n = mobius (M n) (hone n h) := dite_eq_left h
      exact homotopic_congr this (homotopic_mobius h _)
    · have : A n = Homeomorph.refl _ := dite_eq_right h
      exact homotopic_congr this (ContinuousMap.Homotopic.refl _)
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hsegM.and (hM.eventually (eventually_near hε)))
    exact ⟨N, fun n hn x => (congrArg (dist · x) (hA n (hN n hn).1 x)).trans_lt ((hN n hn).2 x)⟩
  · filter_upwards [hsegM, hgu] with n hn hg i
    have h1 : p n i = toS (frame (u n) *ᵥ base i) := by
      rw [frame_base hg]; exact (hls i _).2.symm
    rw [hA n hn, h1, act_toS (M n) (mulVec_ne (hdet hg) (base_ne i)), Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet hg)), Matrix.mul_one,
      frame_base hgw]
    exact (hls i _).2

end CriticalFK.P181
