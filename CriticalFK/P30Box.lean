import CriticalFK.P30Sym
import CriticalFK.P30Rect
import CriticalFK.P30Clock

/-! P30: the extremal length of the crossings of a rectangle, and of the image of the disc between
two opposite of four boundary parts. -/

noncomputable section
open Set MeasureTheory Filter Topology Complex Metric
open scoped ENNReal NNReal ComplexConjugate
namespace CriticalFK.P30
open CriticalFK.S15

/-- Reversal of the direction of the crossings. -/
theorem crossing_symm {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) (U E F : Set X) :
    extremalLength A (crossingFamily U E F) = extremalLength A (crossingFamily U F E) := by
  let σ : C(Time, Time) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  have hσ : Antitone σ := fun a b h => unitInterval.symm_le_symm.2 h
  have key : ∀ E F : Set X, extremalLength A (crossingFamily U F E) ≤
      extremalLength A (crossingFamily U E F) := by
    intro E F
    refine extremalLength_le_of_arcMeasure_le fun γ hγ => ⟨γ.comp σ, ⟨?_, ?_, ?_⟩,
      arcMeasure_comp_le γ σ (Or.inr hσ)⟩
    · have : σ ⟨0, by norm_num⟩ = ⟨1, by norm_num⟩ := unitInterval.symm_zero
      show γ (σ _) ∈ F
      rw [this]; exact hγ.2.1
    · have : σ ⟨1, by norm_num⟩ = ⟨0, by norm_num⟩ := unitInterval.symm_one
      show γ (σ _) ∈ E
      rw [this]; exact hγ.1
    · intro t h0 h1
      have e : ((σ t : Time) : ℝ) = 1 - t := rfl
      exact hγ.2.2 (σ t) (by rw [e]; linarith) (by rw [e]; linarith)
  exact le_antisymm (key F E) (key E F)

theorem continuousOn_inv_compact {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℂ} (hf : ContinuousOn f K)
    (hi : InjOn f K) : ContinuousOn (Function.invFunOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (t ∩ K), ((hK.inter_left ht).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y; constructor
  · rintro ⟨h1, z, hz, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hz] at h1
    exact ⟨mem_image_of_mem f ⟨h1, hz⟩, mem_image_of_mem f hz⟩
  · rintro ⟨⟨z, ⟨h1, hz⟩, rfl⟩, h2⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn hz], h2⟩

/-- A homeomorphism of the closed disc, holomorphic inside, keeps the extremal length of
crossings. -/
theorem extremalLength_image {Φ : ℂ → ℂ} (hc : ContinuousOn Φ (closedBall 0 1))
    (hd : DifferentiableOn ℂ Φ (ball 0 1)) (hi : InjOn Φ (closedBall 0 1)) {E F : Set ℂ}
    (hE : E ⊆ closedBall 0 1) (hF : F ⊆ closedBall 0 1) :
    extremalLength volume (crossingFamily (Φ '' ball 0 1) (Φ '' E) (Φ '' F)) =
      extremalLength volume (crossingFamily (ball 0 1) E F) := by
  have hbc : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have allC : ∀ γ ∈ crossingFamily (ball 0 1) E F, ∀ t, γ t ∈ closedBall (0 : ℂ) 1 := by
    intro γ hγ t
    rcases eq_or_lt_of_le t.2.1 with h | h
    · have : t = ⟨0, by norm_num⟩ := Subtype.ext h.symm
      rw [this]; exact hE hγ.1
    rcases eq_or_lt_of_le t.2.2 with h' | h'
    · have : t = ⟨1, by norm_num⟩ := Subtype.ext h'
      rw [this]; exact hF hγ.2.1
    · exact hbc (hγ.2.2 t h h')
  have allD : ∀ γ ∈ crossingFamily (Φ '' ball 0 1) (Φ '' E) (Φ '' F), ∀ t,
      γ t ∈ Φ '' closedBall (0 : ℂ) 1 := by
    intro γ hγ t
    rcases eq_or_lt_of_le t.2.1 with h | h
    · have : t = ⟨0, by norm_num⟩ := Subtype.ext h.symm
      rw [this]; exact image_mono hE hγ.1
    rcases eq_or_lt_of_le t.2.2 with h' | h'
    · have : t = ⟨1, by norm_num⟩ := Subtype.ext h'
      rw [this]; exact image_mono hF hγ.2.1
    · exact image_mono hbc (hγ.2.2 t h h')
  have hinv := continuousOn_inv_compact (isCompact_closedBall (0 : ℂ) 1) hc hi
  refine conformal_open isOpen_ball hd ((hi.mono hbc).bijOn_image) _ _
    (fun γ hγ => hγ.2.2) (fun γ hγ => hγ.2.2) (fun γ hγ => ?_) fun η hη => ?_
  · exact ⟨⟨fun t => Φ (γ t), hc.comp_continuous γ.continuous (allC γ hγ)⟩,
      ⟨mem_image_of_mem Φ hγ.1, mem_image_of_mem Φ hγ.2.1,
        fun t h0 h1 => mem_image_of_mem Φ (hγ.2.2 t h0 h1)⟩, fun t _ _ => rfl⟩
  · have back : ∀ {G : Set ℂ}, G ⊆ closedBall 0 1 → ∀ {y : ℂ}, y ∈ Φ '' G →
        Function.invFunOn Φ (closedBall 0 1) y ∈ G := by
      rintro G hG _ ⟨z, hz, rfl⟩
      rwa [hi.leftInvOn_invFunOn (hG hz)]
    refine ⟨⟨fun t => Function.invFunOn Φ (closedBall 0 1) (η t),
      hinv.comp_continuous η.continuous (allD η hη)⟩,
      ⟨back hE hη.1, back hF hη.2.1, fun t h0 h1 => back hbc (hη.2.2 t h0 h1)⟩, fun t _ _ => ?_⟩
    obtain ⟨z, hz, e⟩ := allD η hη t
    show η t = Φ (Function.invFunOn Φ (closedBall 0 1) (η t))
    rw [← e, hi.leftInvOn_invFunOn hz]

theorem volume_boxO_le {A B : ℝ} (hA : 0 < A) :
    volume (boxO A B) ≤ ENNReal.ofReal (4 * (A * B)) := by
  have h : boxO A B ⊆ Complex.measurableEquivRealProd ⁻¹' (Icc (-A) A ×ˢ Icc (-B) B) :=
    fun w hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.1.le, hw.2.2.le⟩
  refine (measure_mono h).trans ?_
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The crossings of a rectangle between the vertical sides. -/
theorem extremalLength_box {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    extremalLength volume (crossingFamily (boxO A B) (boxC A B ∩ boxS A B 2)
      (boxC A B ∩ boxS A B 0)) = ENNReal.ofReal (A / B) := by
  apply le_antisymm
  · have h := extremalLength_le_parallelogram (Γ := crossingFamily (boxO A B)
      (boxC A B ∩ boxS A B 2) (boxC A B ∩ boxS A B 0)) (⟨-A, -B⟩ : ℂ) (⟨0, 2 * B⟩ : ℂ)
      (⟨2 * A, 0⟩ : ℂ) (by simp [crs]; exact ⟨hB.ne', hA.ne'⟩) (fun s hs => ?_)
    · refine h.trans (le_of_eq ?_)
      congr 1
      have e1 : ‖(⟨2 * A, 0⟩ : ℂ)‖ ^ 2 = 4 * A ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      have e2 : |crs (⟨0, 2 * B⟩ : ℂ) (⟨2 * A, 0⟩ : ℂ)| = 4 * (A * B) := by
        have : crs (⟨0, 2 * B⟩ : ℂ) (⟨2 * A, 0⟩ : ℂ) = -(4 * (A * B)) := by simp [crs]; ring
        rw [this, abs_neg, abs_of_pos (by positivity)]
      rw [e1, e2]; field_simp
    · have hval : ∀ t : Time, seg ((⟨-A, -B⟩ : ℂ) + s • (⟨0, 2 * B⟩ : ℂ)) (⟨2 * A, 0⟩ : ℂ) t =
          ⟨-A + t * (2 * A), -B + s * (2 * B)⟩ := fun t => by
        apply Complex.ext <;> simp [seg]
      have hs' : 0 < s * (2 * B) ∧ s * (2 * B) < 2 * B :=
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      refine ⟨?_, ?_, fun t h0 h1 => ?_⟩
      · rw [hval]; refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp [boxS] <;> linarith
      · rw [hval]; refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp [boxS] <;> linarith
      · rw [hval]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith
  · have h := le_extremalLength_const (Γ := crossingFamily (boxO A B)
      (boxC A B ∩ boxS A B 2) (boxC A B ∩ boxS A B 0)) (isOpen_boxO A B).measurableSet
      (fun γ hγ => hγ.2.2) (ℓ := ENNReal.ofReal (2 * A)) (fun γ hγ => ?_)
      (E := ENNReal.ofReal (4 * (A * B))) (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top (volume_boxO_le hA) exists_density_univ
    · refine (le_of_eq ?_).trans h
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1; field_simp; ring
    · have h2 : (γ ⟨0, by norm_num⟩).re = -A := hγ.1.2
      have h0 : (γ ⟨1, by norm_num⟩).re = A := hγ.2.1.2
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_eq_norm]
      refine le_trans ?_ (re_le_norm _)
      rw [sub_re, h0, h2]; linarith

/-- The crossings between the horizontal sides, by a quarter turn. -/
theorem extremalLength_box' {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    extremalLength volume (crossingFamily (boxO A B) (boxC A B ∩ boxS A B 3)
      (boxC A B ∩ boxS A B 1)) = ENNReal.ofReal (B / A) := by
  apply le_antisymm
  · have h := extremalLength_le_parallelogram (Γ := crossingFamily (boxO A B)
      (boxC A B ∩ boxS A B 3) (boxC A B ∩ boxS A B 1)) (⟨-A, -B⟩ : ℂ) (⟨2 * A, 0⟩ : ℂ)
      (⟨0, 2 * B⟩ : ℂ) (by simp [crs]; exact ⟨hA.ne', hB.ne'⟩) (fun s hs => ?_)
    · refine h.trans (le_of_eq ?_)
      congr 1
      have e1 : ‖(⟨0, 2 * B⟩ : ℂ)‖ ^ 2 = 4 * B ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; ring
      have e2 : |crs (⟨2 * A, 0⟩ : ℂ) (⟨0, 2 * B⟩ : ℂ)| = 4 * (A * B) := by
        have : crs (⟨2 * A, 0⟩ : ℂ) (⟨0, 2 * B⟩ : ℂ) = 4 * (A * B) := by simp [crs]; ring
        rw [this, abs_of_pos (by positivity)]
      rw [e1, e2]; field_simp
    · have hval : ∀ t : Time, seg ((⟨-A, -B⟩ : ℂ) + s • (⟨2 * A, 0⟩ : ℂ)) (⟨0, 2 * B⟩ : ℂ) t =
          ⟨-A + s * (2 * A), -B + t * (2 * B)⟩ := fun t => by
        apply Complex.ext <;> simp [seg]
      have hs' : 0 < s * (2 * A) ∧ s * (2 * A) < 2 * A :=
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      refine ⟨?_, ?_, fun t h0 h1 => ?_⟩
      · rw [hval]; refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp [boxS] <;> linarith
      · rw [hval]; refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp [boxS] <;> linarith
      · rw [hval]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith
  · have h := le_extremalLength_const (Γ := crossingFamily (boxO A B)
      (boxC A B ∩ boxS A B 3) (boxC A B ∩ boxS A B 1)) (isOpen_boxO A B).measurableSet
      (fun γ hγ => hγ.2.2) (ℓ := ENNReal.ofReal (2 * B)) (fun γ hγ => ?_)
      (E := ENNReal.ofReal (4 * (A * B))) (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top (volume_boxO_le hA) exists_density_univ
    · refine (le_of_eq ?_).trans h
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1; field_simp; ring
    · have h2 : (γ ⟨0, by norm_num⟩).im = -B := hγ.1.2
      have h0 : (γ ⟨1, by norm_num⟩).im = B := hγ.2.1.2
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_eq_norm]
      refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
      rw [sub_im, h0, h2]; linarith

/-- The modulus as a function of the four corners. -/
def modulus (p : Fin 4 → ℂ) : ℝ := scA (ang p) / scB (ang p)

theorem F_image_arc {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (i : Fin 4) :
    scF (cis (2 * θ)) '' arc θ i = boxC (scA θ) (scB θ) ∩ boxS (scA θ) (scB θ) i := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩; exact F_arc h0 h1 hz
  · rintro w ⟨h2, h3⟩
    obtain ⟨z, hz, e⟩ := F_onto_side h0 h1 h2 h3
    exact ⟨z, hz, e⟩

/-- **The modulus of the disc with four boundary parts.** -/
theorem extremalLength_sides {S : Fin 4 → Set ℂ} {p : Fin 4 → ℂ} (h : Sides S p) :
    0 < modulus p ∧
    extremalLength volume (crossingFamily (ball 0 1) (S 2) (S 0)) = ENNReal.ofReal (modulus p) ∧
    extremalLength volume (crossingFamily (ball 0 1) (S 3) (S 1)) =
      ENNReal.ofReal (modulus p)⁻¹ := by
  obtain ⟨N, hN, h0, h1, hi⟩ := h.normal
  have hA := scA_pos h0 h1
  have hB := scB_pos h0 h1
  set θ := ang p with hθ
  let Ψ : ℂ → ℂ := fun z => scF (cis (2 * θ)) (N z)
  have m1 : MapsTo N (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    hN.closed ▸ mem_image_of_mem N hz
  have m2 : MapsTo N (ball 0 1) (ball 0 1) := fun z hz => hN.ball ▸ mem_image_of_mem N hz
  have hc : ContinuousOn Ψ (closedBall 0 1) := (contF h0 h1).comp hN.cont m1
  have hd : DifferentiableOn ℂ Ψ (ball 0 1) := by
    refine DifferentiableOn.comp (g := scF (cis (2 * θ))) (t := ball 0 1) (fun z hz => ?_) hN.diff m2
    exact (hasDerivAt_scF (norm_cis _) (by simpa using hz)).differentiableAt.differentiableWithinAt
  have hinj : InjOn Ψ (closedBall 0 1) := (F_injOn h0 h1).comp hN.inj m1
  have hb : Ψ '' ball 0 1 = boxO (scA θ) (scB θ) := by
    rw [← image_image (scF (cis (2 * θ))) N, hN.ball, F_ball h0 h1]
  have key : ∀ E F, E ⊆ closedBall 0 1 → F ⊆ closedBall 0 1 →
      extremalLength volume (crossingFamily (ball 0 1) E F) =
      extremalLength volume (crossingFamily (boxO (scA θ) (scB θ)) (Ψ '' E) (Ψ '' F)) :=
    fun E F hE hF => by rw [← hb, extremalLength_image hc hd hinj hE hF]
  have hm : modulus p = scA θ / scB θ := rfl
  have hinv : (modulus p)⁻¹ = scB θ / scA θ := by rw [hm, inv_div]
  refine ⟨div_pos hA hB, ?_, ?_⟩
  · rw [key _ _ (h.sub 2) (h.sub 0), hm]
    rcases hi with hi | hi
    · rw [← image_image (scF (cis (2 * θ))) N (S 2), ← image_image (scF (cis (2 * θ))) N (S 0),
        hi 2, hi 0, F_image_arc h0 h1, F_image_arc h0 h1, extremalLength_box hA hB]
    · have e2 := hi 2; have e0 := hi 0
      rw [show (-2 : Fin 4) = 2 by decide] at e2
      rw [show (-0 : Fin 4) = 0 by decide] at e0
      rw [← image_image (scF (cis (2 * θ))) N (S 2), ← image_image (scF (cis (2 * θ))) N (S 0),
        e2, e0, F_image_arc h0 h1, F_image_arc h0 h1, extremalLength_box hA hB]
  · rw [key _ _ (h.sub 3) (h.sub 1), hinv]
    rcases hi with hi | hi
    · rw [← image_image (scF (cis (2 * θ))) N (S 3), ← image_image (scF (cis (2 * θ))) N (S 1),
        hi 3, hi 1, F_image_arc h0 h1, F_image_arc h0 h1, extremalLength_box' hA hB]
    · have e3 := hi 3; have e1 := hi 1
      rw [show (-3 : Fin 4) = 1 by decide] at e3
      rw [show (-1 : Fin 4) = 3 by decide] at e1
      rw [← image_image (scF (cis (2 * θ))) N (S 3), ← image_image (scF (cis (2 * θ))) N (S 1),
        e3, e1, F_image_arc h0 h1, F_image_arc h0 h1, crossing_symm, extremalLength_box' hA hB]

end CriticalFK.P30
