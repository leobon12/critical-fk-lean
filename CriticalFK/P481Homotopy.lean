import CriticalFK.P192JordanBase
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Convex

/-! P481: two homeomorphisms onto the sphere which agree at 0 and infinity and whose quotient has a logarithm
are homotopic; the component of infinity outside of the unit circle. -/
noncomputable section
open Set Filter Topology Metric
open scoped unitInterval Classical
namespace CriticalFK.P481

abbrev Sph := ST3.Sphere

theorem infty_nhds {U : Set Sph} (hU : U ∈ 𝓝 (OnePoint.infty : Sph)) :
    ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → (OnePoint.some z : Sph) ∈ U := by
  have h1 : (OnePoint.some : ℂ → OnePoint ℂ) ⁻¹' U ∈ coclosedCompact ℂ := by
    rw [← OnePoint.comap_coe_nhds_infty]; exact preimage_mem_comap hU
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop] at h1
  obtain ⟨V, hV, hVU⟩ := h1
  obtain ⟨R, hR⟩ := mem_atTop_sets.1 hV
  exact ⟨R, fun z hz => hVU (hR _ hz.le)⟩

theorem large_nhds (R : ℝ) : {p : Sph | ∀ z : ℂ, p = OnePoint.some z → R < ‖z‖} ∈ 𝓝 (OnePoint.infty : Sph) := by
  have h1 : IsOpen ((OnePoint.some '' closedBall (0:ℂ) R : Set Sph)ᶜ) :=
    ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
  refine mem_of_superset (h1.mem_nhds ?_) fun p hp z hz => ?_
  · rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
  · by_contra h
    exact hp ⟨z, by rw [mem_closedBall_zero_iff]; exact not_lt.1 h, hz.symm⟩

theorem homotopic_id {G : Sph ≃ₜ Sph} (hi : G OnePoint.infty = OnePoint.infty) (h0 : G (OnePoint.some 0) = OnePoint.some 0)
    {L : ℂ → ℂ} (hL : ContinuousOn L {0}ᶜ) (h : ∀ z ≠ 0, G (OnePoint.some z) = OnePoint.some (z * Complex.exp (L z))) :
    ContinuousMap.Homotopic (ContinuousMap.id Sph) ⟨G, G.continuous⟩ := by
  let F : I × Sph → Sph := fun p => if p.2 = OnePoint.infty then OnePoint.infty else
    OnePoint.some (P192.planeValue p.2 * Complex.exp ((p.1 : ℝ) * L (P192.planeValue p.2)))
  have hFi (t : I) : F (t, OnePoint.infty) = OnePoint.infty := by simp only [F, ite_true]
  have hF (t : I) (z : ℂ) : F (t, OnePoint.some z) = OnePoint.some (z * Complex.exp ((t : ℝ) * L z)) := by
    simp only [F]
    rw [ite_eq_right (OnePoint.coe_ne_infty z)]; rfl
  have hn (t : I) (z : ℂ) (hz : z ≠ 0) : min ‖z‖ ‖z * Complex.exp (L z)‖ ≤ ‖z * Complex.exp ((t : ℝ) * L z)‖ ∧
      ‖z * Complex.exp ((t : ℝ) * L z)‖ ≤ max ‖z‖ ‖z * Complex.exp (L z)‖ := by
    have e : ((t : ℝ) * L z : ℂ).re = (t : ℝ) * (L z).re := by simp
    have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
    simp only [norm_mul, Complex.norm_exp, e]
    rcases le_total 0 (L z).re with h1 | h1
    · have h2 : (t : ℝ) * (L z).re ≤ (L z).re := mul_le_of_le_one_left h1 t.2.2
      have h3 : 0 ≤ (t : ℝ) * (L z).re := mul_nonneg t.2.1 h1
      exact ⟨min_le_iff.2 (Or.inl (le_mul_of_one_le_right hp.le (Real.one_le_exp h3))),
        le_max_iff.2 (Or.inr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hp.le))⟩
    · have h2 : (L z).re ≤ (t : ℝ) * (L z).re := by nlinarith [t.2.1, t.2.2]
      have h3 : (t : ℝ) * (L z).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2.1 h1
      exact ⟨min_le_iff.2 (Or.inr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hp.le)),
        le_max_iff.2 (Or.inl (mul_le_of_le_one_right hp.le (Real.exp_le_one_iff.2 h3)))⟩
  have hcF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
    cases z using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, hFi]
      intro U hU
      obtain ⟨R, hR⟩ := infty_nhds hU
      have h1 := large_nhds (max R 0)
      have h2 : G ⁻¹' {p : Sph | ∀ z : ℂ, p = OnePoint.some z → max R 0 < ‖z‖} ∈ 𝓝 (OnePoint.infty : Sph) :=
        G.continuous.continuousAt.preimage_mem_nhds (by rw [hi]; exact h1)
      have h3 : ∀ᶠ p : I × Sph in 𝓝 (t, (OnePoint.infty : Sph)), p.2 ∈
          {p : Sph | ∀ z : ℂ, p = OnePoint.some z → max R 0 < ‖z‖} ∩
            G ⁻¹' {p : Sph | ∀ z : ℂ, p = OnePoint.some z → max R 0 < ‖z‖} :=
        continuousAt_snd.preimage_mem_nhds (inter_mem h1 h2)
      change ∀ᶠ p : I × Sph in 𝓝 (t, (OnePoint.infty : Sph)), F p ∈ U
      filter_upwards [h3] with p hp
      obtain ⟨s, z⟩ := p
      cases z using OnePoint.rec with
      | infty => change F (s, OnePoint.infty) ∈ U; rw [hFi]; exact mem_of_mem_nhds hU
      | coe z =>
        change F (s, OnePoint.some z) ∈ U
        have h4 : max R 0 < ‖z‖ := hp.1 z rfl
        have hz : z ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt h4)
        have h5 : max R 0 < ‖z * Complex.exp (L z)‖ := hp.2 _ (h z hz)
        rw [hF]
        exact hR _ ((le_max_left R 0).trans_lt ((lt_min h4 h5).trans_le (hn s z hz).1))
    | coe z =>
      have hop : IsOpenEmbedding (Prod.map id OnePoint.some : I × ℂ → I × Sph) :=
        IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      have h1 : ContinuousAt (F ∘ (Prod.map id OnePoint.some : I × ℂ → I × Sph)) (t, z) := by
        have e : F ∘ (Prod.map id OnePoint.some : I × ℂ → I × Sph) =
            fun p => OnePoint.some (p.2 * Complex.exp ((p.1 : ℝ) * L p.2)) := funext fun p => hF p.1 p.2
        rw [e]
        refine OnePoint.continuous_coe.continuousAt.comp ?_
        by_cases hz : z = 0
        · subst hz
          rw [ContinuousAt, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
          have h2 : Tendsto (fun z : ℂ => ‖P192.planeValue (G (OnePoint.some z))‖) (𝓝 0) (𝓝 0) := by
            have h3 : ContinuousAt (fun z : ℂ => P192.planeValue (G (OnePoint.some z))) 0 :=
              ContinuousAt.comp (f := fun z : ℂ => G (OnePoint.some z))
                (P192.planeValue_continuousAt (by rw [h0]; exact OnePoint.coe_ne_infty _))
                (G.continuous.comp OnePoint.continuous_coe).continuousAt
            have h4 := h3.norm
            rw [ContinuousAt, h0] at h4
            simpa [P192.planeValue] using h4
          have h5 : Tendsto (fun p : I × ℂ => max ‖p.2‖ ‖P192.planeValue (G (OnePoint.some p.2))‖) (𝓝 (t, 0))
              (𝓝 0) := by
            have h6 : Tendsto (fun z : ℂ => max ‖z‖ ‖P192.planeValue (G (OnePoint.some z))‖) (𝓝 0) (𝓝 0) := by
              have := (continuous_norm (E := ℂ)).tendsto 0
              rw [norm_zero] at this
              simpa using this.max h2
            exact h6.comp (continuousAt_snd (p := (t, (0:ℂ))))
          refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) h5
          by_cases hp : p.2 = 0
          · rw [hp, zero_mul, norm_zero]; exact le_max_of_le_right (norm_nonneg _)
          · rw [h _ hp]; exact (hn p.1 p.2 hp).2
        · have h2 : ContinuousAt (fun p : I × ℂ => L p.2) (t, z) :=
            ContinuousAt.comp (f := Prod.snd) (hL.continuousAt (isOpen_ne.mem_nhds hz)) continuousAt_snd
          have h3 : ContinuousAt (fun p : I × ℂ => ((p.1 : ℝ) : ℂ)) (t, z) :=
            (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
          exact continuousAt_snd.mul (h3.mul h2).cexp
      exact hop.continuousAt_iff.1 h1
  refine ⟨⟨⟨F, hcF⟩, fun z => ?_, fun z => ?_⟩⟩
  · change F (0, z) = z
    cases z using OnePoint.rec with
    | infty => exact hFi 0
    | coe z => rw [hF 0 z]; simp
  · change F (1, z) = G z
    cases z using OnePoint.rec with
    | infty => rw [hFi 1, hi]
    | coe z =>
      rw [hF 1 z]
      by_cases hz : z = 0
      · subst hz; rw [h0, zero_mul]
      · rw [h z hz]; simp

/-- **Homotopy criterion.** -/
theorem homotopic_of_log {X : Type*} [TopologicalSpace X] (f H : X ≃ₜ Sph) {r v : X} (h1 : f r = OnePoint.infty)
    (h2 : H r = OnePoint.infty) (h3 : f v = OnePoint.some 0) (h4 : H v = OnePoint.some 0) {L : ℂ → ℂ}
    (hL : ContinuousOn L {0}ᶜ) (h : ∀ z ≠ 0, H (f.symm (OnePoint.some z)) = OnePoint.some (z * Complex.exp (L z))) :
    ContinuousMap.Homotopic ⟨f, f.continuous⟩ ⟨H, H.continuous⟩ := by
  have h5 := homotopic_id (G := f.symm.trans H) (by
      change H (f.symm OnePoint.infty) = _
      rw [← h1, f.symm_apply_apply, h2, h1]) (by
      change H (f.symm (OnePoint.some 0)) = _
      rw [← h3, f.symm_apply_apply, h4, h3]) hL h
  have h6 := h5.comp (ContinuousMap.Homotopic.refl (⟨f, f.continuous⟩ : C(X, Sph)))
  have e : (⟨f.symm.trans H, (f.symm.trans H).continuous⟩ : C(Sph, Sph)).comp ⟨f, f.continuous⟩ =
      ⟨H, H.continuous⟩ := by
    ext x
    change H (f.symm (f x)) = H x
    rw [f.symm_apply_apply]
  rw [e] at h6
  exact h6

/-! The circle. -/

def disc : Set Sph := OnePoint.some '' closedBall (0:ℂ) 1
def circ : Set Sph := OnePoint.some '' sphere (0:ℂ) 1

theorem some_disc (z : ℂ) : (OnePoint.some z : Sph) ∈ disc ↔ ‖z‖ ≤ 1 := by
  rw [disc, OnePoint.coe_injective.mem_set_image, mem_closedBall_zero_iff]
theorem some_circ (z : ℂ) : (OnePoint.some z : Sph) ∈ circ ↔ ‖z‖ = 1 := by
  rw [circ, OnePoint.coe_injective.mem_set_image, mem_sphere_zero_iff_norm]
theorem infty_disc : (OnePoint.infty : Sph) ∉ disc := by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
theorem circ_disc : circ ⊆ disc := image_mono sphere_subset_closedBall

theorem disc_compl_preconnected : IsPreconnected (discᶜ : Set Sph) := by
  have h1 : IsPreconnected ((closedBall (0:ℂ) 1)ᶜ) := by
    have h : IsPreconnected (Complex.exp '' {z : ℂ | 0 < z.re}) :=
      (convex_halfSpace_re_gt 0).isPreconnected.image _ Complex.continuous_exp.continuousOn
    convert h using 1
    ext z
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · intro hz
      exact ⟨Complex.log z, by rw [mem_ofPred_eq, Complex.log_re]; exact Real.log_pos hz,
        Complex.exp_log (norm_pos_iff.1 (zero_lt_one.trans hz))⟩
    · rintro ⟨w, hw, rfl⟩
      rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hw
  have h2 := h1.image (OnePoint.some : ℂ → Sph) OnePoint.continuous_coe.continuousOn
  refine h2.subset_closure ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩ h
    rw [some_disc] at h
    exact hz (mem_closedBall_zero_iff.2 h)
  · intro p hp
    cases p using OnePoint.rec with
    | coe z => exact subset_closure ⟨z, fun h => hp ((some_disc z).2 (mem_closedBall_zero_iff.1 h)), rfl⟩
    | infty =>
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨R, hR⟩ := infty_nhds hU
      refine ⟨OnePoint.some ((|R| + 2 : ℝ) : ℂ), hR _ ?_, _, ?_, rfl⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [le_abs_self R]
      · rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [abs_nonneg R]

/-- The component of infinity in the complement of the unit circle. -/
theorem infty_component : connectedComponentIn (circᶜ : Set Sph) OnePoint.infty = discᶜ := by
  have hi : (OnePoint.infty : Sph) ∈ (circᶜ : Set Sph) := fun h => infty_disc (circ_disc h)
  apply Subset.antisymm
  · have h1 : IsOpen (discᶜ : Set Sph) :=
      ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have h2 : IsOpen (OnePoint.some '' ball (0:ℂ) 1 : Set Sph) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union h1 h2 ?_ ?_
      ⟨_, mem_connectedComponentIn hi, infty_disc⟩
    · rw [Set.disjoint_left]
      rintro _ h ⟨z, hz, rfl⟩
      exact h ((some_disc z).2 (mem_ball_zero_iff.1 hz).le)
    · intro p hp
      have hp' : p ∉ circ := connectedComponentIn_subset _ _ hp
      by_cases h : p ∈ disc
      · obtain ⟨z, hz, rfl⟩ := h
        refine Or.inr ⟨z, ?_, rfl⟩
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h => hp' ((some_circ z).2 h)
      · exact Or.inl h
  · exact disc_compl_preconnected.subset_connectedComponentIn infty_disc
      (compl_subset_compl.2 circ_disc)

/-- The same through a homeomorphism: `T` goes to the circle, `r` to infinity. -/
theorem component_iff {X : Type*} [TopologicalSpace X] (H : X ≃ₜ Sph) {T : Set X} {r : X} (hT : H '' T = circ)
    (hr : H r = OnePoint.infty) (x : X) : x ∈ connectedComponentIn Tᶜ r ↔ H x ∉ disc := by
  have hrT : r ∈ Tᶜ := fun h => infty_disc (circ_disc (hT ▸ hr ▸ mem_image_of_mem H h))
  have h1 := H.image_connectedComponentIn hrT
  rw [image_compl_eq H.bijective, hT, hr, infty_component] at h1
  rw [← H.injective.mem_set_image, h1]; rfl

#print axioms homotopic_of_log
#print axioms component_iff
end CriticalFK.P481
