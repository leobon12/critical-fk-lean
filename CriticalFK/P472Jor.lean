import CriticalFK.P472Loop
import CriticalFK.P214Push
import CriticalFK.P100Child
import IGBlueprint.Lib.N23_1RadialCover
import IGBlueprint.Lib.N28_2AccessBoundary

/-! P472, part 26: the chart of a loop filling is a homeomorphism of the closed disk; a closed simple path along the loop which winds once runs
through the circle of the chart in one direction. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint
open scoped NNReal
namespace CriticalFK.P472
open S05 S44
open P112 (Cht)
open S04 (autMap)
open P88 (autI)

/-- A Jordan domain with its Riemann map. -/
structure Jor (U : Set ℂ) (φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn φ (closedBall 0 1)
  inj : InjOn φ (closedBall 0 1)
  diff : DifferentiableOn ℂ φ (ball 0 1)
  img : φ '' ball 0 1 = U

theorem clo_unit : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero

theorem Jor.exists_log {U : Set ℂ} {φ : ℂ → ℂ} (h : Jor U φ) :
    ∃ L : ℂ → ℂ, ContinuousOn L (closedBall 0 1) ∧ ∀ ζ ∈ closedBall (0 : ℂ) 1, φ ζ - φ 0 = ζ * Complex.exp (L ζ) := by
  have hw : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 0 := mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall
  have hc : ContinuousOn (dslope φ 0) (closure IGBlueprint.D) := by
    change ContinuousOn (dslope φ 0) (closure (ball 0 1))
    rw [clo_unit]
    exact (continuousOn_dslope hnhds).2 ⟨h.cont, h.diff.differentiableAt (isOpen_ball.mem_nhds hw)⟩
  have hn : ∀ z ∈ closure IGBlueprint.D, dslope φ 0 z ≠ 0 := by
    change ∀ z ∈ closure (ball 0 1), _
    rw [clo_unit]
    intro z hz
    rcases eq_or_ne z 0 with rfl | hne
    · rw [dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.diff (h.inj.mono ball_subset_closedBall) hw
    · rw [dslope_of_ne _ hne, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun he => hne (h.inj hz (ball_subset_closedBall hw) he)) (sub_ne_zero.2 hne)
  obtain ⟨L, hL, -, hLe⟩ := Lib.N23_1.exists_log_closedDisk hc hn (Complex.exp_log (hn 0 (subset_closure hw)))
  have hcl : closure IGBlueprint.D = closedBall 0 1 := clo_unit
  rw [hcl] at hL hLe
  refine ⟨L, hL, fun ζ hζ => ?_⟩
  have := sub_smul_dslope φ 0 ζ
  rw [hLe ζ hζ, ← this, smul_eq_mul, sub_zero]

/-- The inverse of a continuous injective map of a compact set, along a path. -/
theorem cont_inv {X : Type*} [TopologicalSpace X] {K : Set ℂ} (hK : IsCompact K) {F : ℂ → ℂ} (hF : ContinuousOn F K) (hi : InjOn F K)
    {κ γ : X → ℂ} {S : Set X} (hγ : ContinuousOn γ S) (hκ : ∀ t ∈ S, κ t ∈ K ∧ F (κ t) = γ t) : ContinuousOn κ S := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : IsClosedEmbedding (K.domRestrict F) :=
    (continuousOn_iff_continuous_domRestrict.1 hF).isClosedEmbedding (injOn_iff_injective.1 hi)
  rw [continuousOn_iff_continuous_domRestrict] at hγ ⊢
  have h2 : Continuous fun t : S => (⟨κ t, (hκ t t.2).1⟩ : K) := by
    rw [h1.isInducing.continuous_iff]
    convert hγ using 1
    funext t; exact (hκ t t.2).2
  exact continuous_subtype_val.comp h2

theorem cis_eq (x y : ℝ) : cis x = S04.circleFrom (cis y) ((x - y) / (2 * Real.pi)) := by
  unfold cis S04.circleFrom
  rw [← Complex.exp_add]
  congr 1
  have : (2 * Real.pi * ((x - y) / (2 * Real.pi)) : ℝ) = x - y := by field_simp
  rw [this]; push_cast; ring

/-- **The circle along a closed simple path which winds once.** -/
theorem Jor.run {U : Set ℂ} {G : ℂ → ℂ} (J : Jor U G) {γ : ℝ≥0 → ℂ} {a β : ℝ≥0} (hab : a < β) (hγ : ContinuousOn γ (Icc a β))
    (hcl : γ a = γ β) (hinj : InjOn γ (Ico a β)) (hm : ∀ t ∈ Icc a β, γ t ∈ G '' sphere 0 1) {k : ℤ} (hk : (k : ℝ) * k = 1)
    (hW : Winds γ a β (G 0) k) :
    ∃ p₀ : ℂ, ‖p₀‖ = 1 ∧ ∃ ϑ : ℝ≥0 → ℝ, ContinuousOn ϑ (Icc a β) ∧ ϑ a = 0 ∧ ϑ β = 1 ∧ StrictMonoOn ϑ (Icc a β) ∧
      ∀ t ∈ Icc a β, G (S04.circleFrom p₀ (k * ϑ t)) = γ t := by
  obtain ⟨L, hL, hLe⟩ := J.exists_log
  obtain ⟨θ, h1, h2, h3⟩ := hW
  choose! κ hκ using hm
  have k1 : ∀ t ∈ Icc a β, ‖κ t‖ = 1 := fun t ht => mem_sphere_zero_iff_norm.1 (hκ t ht).1
  have k2 : ∀ t ∈ Icc a β, κ t ∈ closedBall (0 : ℂ) 1 := fun t ht => mem_closedBall_zero_iff.2 (k1 t ht).le
  have ck : ContinuousOn κ (Icc a β) := cont_inv (isCompact_closedBall _ _) J.cont J.inj hγ fun t ht => ⟨k2 t ht, (hκ t ht).2⟩
  have ha : a ∈ Icc a β := ⟨le_rfl, hab.le⟩
  have hb : β ∈ Icc a β := ⟨hab.le, le_rfl⟩
  have hkab : κ a = κ β := J.inj (k2 a ha) (k2 β hb) (by rw [(hκ a ha).2, (hκ β hb).2, hcl])
  set Θ : ℝ≥0 → ℝ := fun t => θ t - (L (κ t)).im with hΘ
  have cΘ : ContinuousOn Θ (Icc a β) := h1.sub (Complex.continuous_im.comp_continuousOn (hL.comp ck k2))
  have e1 : ∀ t ∈ Icc a β, κ t = cis (Θ t) := fun t ht => by
    have a1 := hLe _ (k2 t ht)
    rw [(hκ t ht).2] at a1
    have a2 := (h2 t ht).2
    have a3 : ‖γ t - G 0‖ = Real.exp (L (κ t)).re := by rw [a1, norm_mul, k1 t ht, one_mul, Complex.norm_exp]
    rw [a3, a1] at a2
    have a4 : κ t = (Real.exp (L (κ t)).re : ℂ) * cis (θ t) * Complex.exp (-L (κ t)) := by
      rw [← a2, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    refine a4.trans ?_
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im (L (κ t))]
    simp only [hΘ, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    push_cast; ring
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have e2 : ∀ t ∈ Icc a β, κ t = S04.circleFrom (κ a) ((Θ t - Θ a) / (2 * Real.pi)) := fun t ht => by
    rw [e1 t ht, e1 a ha]; exact cis_eq _ _
  set ϑ : ℝ≥0 → ℝ := fun t => k * ((Θ t - Θ a) / (2 * Real.pi)) with hϑ
  have e3 : ∀ t ∈ Icc a β, G (S04.circleFrom (κ a) (k * ϑ t)) = γ t := fun t ht => by
    have : (k : ℝ) * ϑ t = (Θ t - Θ a) / (2 * Real.pi) := by rw [hϑ]; dsimp only; rw [← mul_assoc, hk, one_mul]
    rw [this, ← e2 t ht]; exact (hκ t ht).2
  have cϑ : ContinuousOn ϑ (Icc a β) := ((cΘ.sub continuousOn_const).div_const _).const_smul (k : ℝ)
  have z0 : ϑ a = 0 := by rw [hϑ]; simp
  have z1 : ϑ β = 1 := by
    rw [hϑ]; dsimp only
    have : Θ β - Θ a = 2 * Real.pi * k := by rw [hΘ]; dsimp only; rw [hkab, ← h3]; ring
    rw [this, mul_div_cancel_left₀ _ hp.ne', hk]
  refine ⟨κ a, k1 a ha, ϑ, cϑ, z0, z1, ?_, e3⟩
  refine cϑ.strictMonoOn_of_injOn_Icc hab.le (by rw [z0, z1]; exact zero_le_one) fun t ht t' ht' e => ?_
  have e4 : γ t = γ t' := by rw [← e3 t ht, ← e3 t' ht', e]
  have key : ∀ u ∈ Icc a β, u ≠ β → ϑ u = ϑ β → False := fun u hu hne he => by
    have h5 : γ u = γ a := by rw [← e3 u hu, he, e3 β hb, hcl]
    have h6 := hinj ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩ ⟨le_rfl, hab⟩ h5
    rw [h6, z0, z1] at he; exact zero_ne_one he
  by_cases c1 : t = β
  · by_cases c2 : t' = β
    · rw [c1, c2]
    · subst c1; exact (key t' ht' c2 e.symm).elim
  · by_cases c2 : t' = β
    · subst c2; exact (key t ht c1 e).elim
    · exact hinj ⟨ht.1, lt_of_le_of_ne ht.2 c1⟩ ⟨ht'.1, lt_of_le_of_ne ht'.2 c2⟩ e4

/-- The filling of a loop is a Jordan domain. -/
theorem Crit.fill_jor {h : HField} {g : Geometry} (C : Crit h g) {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) :
    ∃ φ, Jor (filling h n) φ := by
  obtain ⟨-, h2, h3⟩ := C.cell n hn
  obtain ⟨f, -, f1, -, f3, f4, f5⟩ := P214.exists_jordanMap h2
  have hcl : closure IGBlueprint.D = closedBall 0 1 := clo_unit
  rw [hcl] at f4 f5
  have hmc : MapsTo f (closedBall 0 1) IGBlueprint.D := fun z hz => h3 (by
    have : f '' closure (ball 0 1) ⊆ closure (f '' ball 0 1) := ContinuousOn.image_closure (by rw [clo_unit]; exact f4)
    rw [clo_unit] at this
    rw [← f3.image_eq]; exact this (mem_image_of_mem _ hz))
  refine ⟨fun z => toHalf (f z), toHalf_diff'.continuousOn.comp f4 hmc, toHalf_inj'.comp f5 hmc,
    toHalf_diff'.comp f1 fun z hz => hmc (ball_subset_closedBall hz), ?_⟩
  rw [show (fun z => toHalf (f z)) = toHalf ∘ f from rfl, image_comp]
  exact congrArg _ f3.image_eq

/-- **The chart of the cut disk is a Riemann map up to the boundary**, read in the half-plane. -/
theorem Jor.chart {d : MarkedD} (hd : P112.Marks d) {U : Set ℂ} {φ : ℂ → ℂ} (J : Jor U φ) (hU : closure U ⊆ QuantumZipper.H) {F : ℂ → ℂ}
    (hF : Cht (P114.Ma d '' U) F) : ∃ G, Jor U G ∧ ∀ z ∈ closedBall (0 : ℂ) 1, F z = P114.Ma d (G z) := by
  have hφU : MapsTo φ (closedBall 0 1) QuantumZipper.H := fun z hz => hU (by
    have : φ '' closure (ball 0 1) ⊆ closure (φ '' ball 0 1) := ContinuousOn.image_closure (by rw [clo_unit]; exact J.cont)
    rw [clo_unit, J.img] at this; exact this (mem_image_of_mem _ hz))
  have im0 : ∀ {z : ℂ}, z ∈ QuantumZipper.H → 0 ≤ z.im := fun {z} hz => (show 0 < z.im from hz).le
  let ψ : ℂ → ℂ := fun z => P114.Ma d (φ z)
  have ψd : DifferentiableOn ℂ ψ (ball 0 1) := fun z hz =>
    (((P114.ma_diff hd (im0 (hφU (ball_subset_closedBall hz)))).comp z (J.diff.differentiableAt (isOpen_ball.mem_nhds hz)))).differentiableWithinAt
  have ψi : InjOn ψ (closedBall 0 1) := fun z hz w hw e => J.inj hz hw (P114.ma_inj hd (im0 (hφU hz)) (im0 (hφU hw)) e)
  have ψc : ContinuousOn ψ (closedBall 0 1) := fun z hz =>
    ((P114.ma_diff hd (im0 (hφU hz))).continuousAt.comp_continuousWithinAt (J.cont z hz))
  have ψm : ψ '' ball 0 1 = P114.Ma d '' U := by rw [← J.img, image_image]
  set g : ℂ → ℂ := Function.invFunOn ψ (ball 0 1) ∘ F with hg
  have hFm : MapsTo F (ball 0 1) (ψ '' ball 0 1) := ψm.symm ▸ hF.bij.mapsTo
  have hgs : ∀ z ∈ ball (0 : ℂ) 1, g z ∈ ball (0 : ℂ) 1 ∧ ψ (g z) = F z := fun z hz =>
    ⟨Function.invFunOn_mem (hFm hz), Function.invFunOn_eq (hFm hz)⟩
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (Lib.N28_2.differentiableOn_invFunOn_ball ψd (ψi.mono ball_subset_closedBall)).comp hF.diff hFm
  have hgb : BijOn g (ball 0 1) (ball 0 1) := by
    refine ⟨fun z hz => (hgs z hz).1, fun z hz w hw hzw => hF.bij.injOn hz hw ?_, fun w hw => ?_⟩
    · rw [← (hgs z hz).2, ← (hgs w hw).2, hzw]
    · obtain ⟨z, hz, hzw⟩ := hF.bij.surjOn (ψm ▸ mem_image_of_mem ψ hw)
      exact ⟨z, hz, ψi (ball_subset_closedBall (hgs z hz).1) (ball_subset_closedBall hw) ((hgs z hz).2.trans hzw)⟩
  obtain ⟨θ, hθ⟩ := P100.exists_aut_ball hgd hgb
  have mθ : MapsTo (autMap θ) (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (P88.autMap_le θ (mem_closedBall_zero_iff.1 hz))
  have iθ : InjOn (autMap θ) (closedBall 0 1) := fun z hz w hw e => by
    rw [← P88.autI_autMap θ (mem_closedBall_zero_iff.1 hz), e, P88.autI_autMap θ (mem_closedBall_zero_iff.1 hw)]
  have bθ : autMap θ '' ball 0 1 = ball 0 1 := by rw [← hθ.image_eq, hgb.image_eq]
  have key : EqOn F (fun z => ψ (autMap θ z)) (closedBall 0 1) := by
    rw [← clo_unit]
    refine EqOn.of_subset_closure (s := ball 0 1) (fun z hz => ?_) (by rw [clo_unit]; exact hF.cont)
      (by rw [clo_unit]; exact ψc.comp (P88.autMap_cont θ) mθ) subset_closure subset_rfl
    show F z = ψ (autMap θ z)
    rw [← hθ hz, (hgs z hz).2]
  refine ⟨fun z => φ (autMap θ z), ⟨J.cont.comp (P88.autMap_cont θ) mθ, J.inj.comp iθ mθ,
    J.diff.comp (P88.autMap_diff θ) fun z hz => mem_ball_zero_iff.2 (P88.autMap_lt θ (mem_ball_zero_iff.1 hz)), ?_⟩, key⟩
  rw [show (fun z => φ (autMap θ z)) = φ ∘ autMap θ from rfl, image_comp, bθ, J.img]

end CriticalFK.P472
