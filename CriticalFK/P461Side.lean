import CriticalFK.P461Slit

/-! P461, part 10: the two sides of the slit are mapped to the two sides of the tip. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper (H Hbar)
open InteractingSLE InteractingSLE.YuanCharacterisation
namespace CriticalFK.P461.Hang
variable {Φ : ℂ → ℂ} (P : Hang Φ)

/-- The mapping-out function of the slit and its inverse. -/
def sg (Φ : ℂ → ℂ) : ℂ → ℂ := ConformalImage.mapOut (fillH (slit Φ))
def sF (Φ : ℂ → ℂ) : ℂ → ℂ := invExt (fillH (slit Φ))

include P

theorem sg_cont : ContinuousOn (fun ζ => sg Φ (Φ ζ)) offRadius :=
  P.ext.gd.continuousOn.comp (P.cont.mono fun _ hζ => mem_closedBall_zero_iff.2 hζ.1.le) fun _ hζ => P.maps_out hζ

/-- Limits of the lift at a point of the radius. -/
theorem lift_limit {A : Set ℂ} (hA : A ⊆ offRadius) {r : ℝ} (hr : r ∈ Ico (1 / 2 : ℝ) 1) (hcl : (r : ℂ) ∈ closure A)
    (hc : ∀ ρ > 0, ∃ ρ' ∈ Ioc 0 ρ, IsPreconnected (ball (r : ℂ) ρ' ∩ A)) :
    ∃ x : ℝ, sF Φ x = Φ r ∧ Tendsto (fun ζ => sg Φ (Φ ζ)) (𝓝[A] (r : ℂ)) (𝓝 (x : ℂ)) := by
  have : NeBot (𝓝[A] (r : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hrb : (r : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr.1, hr.2]
  have hsub : A ⊆ closedBall 0 1 := fun ζ hζ => mem_closedBall_zero_iff.2 (hA hζ).1.le
  have hz : Tendsto (fun ζ => sF Φ (sg Φ (Φ ζ))) (𝓝[A] (r : ℂ)) (𝓝 (Φ r)) := by
    refine Tendsto.congr' ?_ ((P.cont _ hrb).mono hsub)
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact (P.ext.Fg _ (P.maps_out (hA hζ))).symm
  obtain ⟨ξ, hξ, hFξ, hlim⟩ := P.ext.tendsto_of_tendsto (β := fun ζ => sg Φ (Φ ζ)) (l := 𝓝[A] (r : ℂ)) (fun U hU => by
      obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhdsWithin_iff.1 hU
      obtain ⟨ρ', hρ', hpc⟩ := hc ρ hρ
      exact ⟨ball (r : ℂ) ρ' ∩ A, inter_comm A _ ▸ inter_mem_nhdsWithin _ (ball_mem_nhds _ hρ'.1),
        (inter_subset_inter_left _ (ball_subset_ball hρ'.2)).trans hρU, hpc, P.sg_cont.mono (inter_subset_right.trans hA)⟩)
    (by filter_upwards [self_mem_nhdsWithin] with ζ hζ
        exact QuantumZipper.H_subset_Hbar (P.ext.gm (P.maps_out (hA hζ)))) hz
  have h0 : ξ.im = 0 := P.ext.im_eq_zero hξ (hFξ ▸ P.radius_not_out ⟨hr.1, hr.2.le⟩)
  have h1 : ξ = (ξ.re : ℂ) := Complex.ext (by simp) (by simpa using h0)
  exact ⟨ξ.re, h1 ▸ hFξ, h1 ▸ hlim⟩

/-- The image of the tip. -/
theorem exists_tip : ∃ W : ℝ, sF Φ W = Φ (1 / 2 : ℝ) ∧ Tendsto (fun ζ => sg Φ (Φ ζ)) (𝓝[offRadius] ((1 / 2 : ℝ) : ℂ)) (𝓝 (W : ℂ)) := by
  refine P.lift_limit Subset.rfl ⟨le_rfl, by norm_num⟩ (closure_mono (halfDisk_sub (σ := 1)) (mem_closure_halfDisk (Or.inl rfl) ?_ ?_)) fun ρ hρ => ?_
  · rw [norm_real, Real.norm_eq_abs, abs_of_pos] <;> norm_num
  · simp
  · refine ⟨min ρ (1 / 2), ⟨lt_min hρ (by norm_num), min_le_left _ _⟩, ?_⟩
    have := isPreconnected_slitBall (r := min ρ (1 / 2)) (lt_min hρ (by norm_num))
    convert this using 1
    ext ζ
    have e : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
    rw [e]
    refine and_congr_right fun hζ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have h1 : ‖ζ - 1 / 2‖ < 1 / 2 := (mem_ball_iff_norm.1 hζ).trans_le (min_le_right _ _)
    calc ‖ζ‖ = ‖(ζ - 1 / 2) + 1 / 2‖ := by ring_nf
      _ ≤ ‖ζ - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ < 1 / 2 + 1 / 2 := by have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
                              rw [this]; linarith
      _ = 1 := by norm_num

theorem side_limit {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {r : ℝ} (hr : r ∈ Ico (1 / 2 : ℝ) 1) :
    ∃ x : ℝ, sF Φ x = Φ r ∧ Tendsto (fun ζ => sg Φ (Φ ζ)) (𝓝[halfDisk σ] (r : ℂ)) (𝓝 (x : ℂ)) :=
  P.lift_limit halfDisk_sub hr (mem_closure_halfDisk hσ (by rw [norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    (by simp)) fun ρ hρ => ⟨ρ, ⟨hρ, le_rfl⟩, ((convex_ball _ _).inter (convex_halfDisk σ)).isPreconnected⟩

/-- **The sides.** On the upper side (`σ = 1`) of the radius the limits are to the right of the image of the tip, on the lower side to the left. -/
theorem side {W : ℝ} (hW : Tendsto (fun ζ => sg Φ (Φ ζ)) (𝓝[offRadius] ((1 / 2 : ℝ) : ℂ)) (𝓝 (W : ℂ))) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {r : ℝ} (hr : r ∈ Ico (1 / 2 : ℝ) 1) :
    ∃ x : ℝ, 0 ≤ σ * (x - W) ∧ sF Φ x = Φ r ∧ Tendsto (fun ζ => sg Φ (Φ ζ)) (𝓝[halfDisk σ] (r : ℂ)) (𝓝 (x : ℂ)) := by
  obtain ⟨x, hx, hlim⟩ := P.side_limit hσ hr
  refine ⟨x, ?_, hx, hlim⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set ψ : ℂ → ℂ := extendFrom (halfDisk σ) fun ζ => sg Φ (Φ ζ) with hψ
  set B : Set ℂ := halfDisk σ ∪ (fun t : ℝ => (t : ℂ)) '' Ico (1 / 2 : ℝ) 1 with hB
  have hreal : ∀ t ∈ Ico (1 / 2 : ℝ) 1, (t : ℂ) ∈ closure (halfDisk σ) := fun t ht =>
    mem_closure_halfDisk hσ (by rw [norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [ht.1, ht.2]) (by simp)
  have hψc : ContinuousOn ψ B := by
    refine continuousOn_extendFrom (union_subset subset_closure ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩; exact hreal t ht
    · rintro ζ (hζ | ⟨t, ht, rfl⟩)
      · exact ⟨_, (P.sg_cont.mono halfDisk_sub) ζ hζ⟩
      · obtain ⟨y, -, hy⟩ := P.side_limit hσ ht
        exact ⟨_, hy⟩
  have hψe : ∀ ζ ∈ halfDisk σ, ψ ζ = sg Φ (Φ ζ) := extendFrom_extends (P.sg_cont.mono halfDisk_sub)
  have hψr : ∀ t ∈ Ico (1 / 2 : ℝ) 1, (ψ t).im = 0 := fun t ht => by
    obtain ⟨y, -, hy⟩ := P.side_limit hσ ht
    rw [hψ, extendFrom_eq (hreal t ht) hy, ofReal_im]
  have e1 : ψ r = x := extendFrom_eq (hreal r hr) hlim
  have e2 : ψ (1 / 2 : ℝ) = W := extendFrom_eq (hreal _ ⟨le_rfl, by norm_num⟩) (hW.mono_left (nhdsWithin_mono _ halfDisk_sub))
  -- the rectangle
  set h := (1 - r) / 2 with hh
  have hhp : 0 < h := by have := hr.2; simp only [hh]; linarith
  have key : ∀ z : ℂ, (σ * z.re) ∈ Icc (1 / 2 : ℝ) r → z.im ∈ Icc 0 h → (σ : ℂ) * z ∈ B ∧ (0 < z.im → (σ : ℂ) * z ∈ halfDisk σ) := fun z h1 h2 => by
    have hre : ((σ : ℂ) * z).re = σ * z.re := by simp
    have him : ((σ : ℂ) * z).im = σ * z.im := by simp
    have hn : ‖(σ : ℂ) * z‖ < 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h3 : |σ * z.im| = z.im := by rcases hσ with rfl | rfl <;> simp [abs_of_nonneg h2.1]
      rw [hre, him, h3, abs_of_pos (by linarith [h1.1])]
      have := hr.2; linarith [h1.2, h2.2]
    have h4 : 0 < z.im → (σ : ℂ) * z ∈ halfDisk σ := fun h5 => ⟨hn, by rw [him, ← mul_assoc, hσ2, one_mul]; exact h5⟩
    refine ⟨?_, h4⟩
    rcases eq_or_lt_of_le h2.1 with h5 | h5
    · refine Or.inr ⟨σ * z.re, ⟨h1.1, h1.2.trans_lt hr.2⟩, Complex.ext (by simp) (by simp [← h5])⟩
    · exact Or.inl (h4 h5)
  have hdiff : ∀ {a b : ℝ}, (∀ t ∈ Icc a b, σ * t ∈ Icc (1 / 2 : ℝ) r) → a ≤ b → (ψ ((σ * a : ℝ) : ℂ)).re ≤ (ψ ((σ * b : ℝ) : ℂ)).re := fun {a b} hab hle => by
    have := rect_mono (ψ := fun z => ψ (σ * z)) hle hhp ?_ ?_ ?_ ?_
    · simpa using this
    · refine hψc.comp (by fun_prop) fun z hz => ?_
      exact (key z (hab _ hz.1) hz.2).1
    · have h6 : DifferentiableOn ℂ (fun ζ => sg Φ (Φ ζ)) (halfDisk σ) :=
        P.ext.gd.comp (P.diff.mono fun ζ hζ => mem_ball_zero_iff.2 hζ.1) fun ζ hζ => P.maps_out (halfDisk_sub hζ)
      have h7 : DifferentiableOn ℂ ψ (halfDisk σ) := h6.congr hψe
      refine h7.comp (by fun_prop) fun z hz => ?_
      exact (key z (hab _ (Ioo_subset_Icc_self hz.1)) (Ioo_subset_Icc_self hz.2)).2 hz.2.1
    · intro z hz
      obtain ⟨h8, h9⟩ := key z (hab _ hz.1) hz.2
      rcases eq_or_lt_of_le hz.2.1 with h5 | h5
      · have : (σ : ℂ) * z = ((σ * z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h5])
        show 0 ≤ (ψ (σ * z)).im
        rw [this, hψr _ ⟨(hab _ hz.1).1, (hab _ hz.1).2.trans_lt hr.2⟩]
      · show 0 ≤ (ψ (σ * z)).im
        rw [hψe _ (h9 h5)]
        exact QuantumZipper.H_subset_Hbar (P.ext.gm (P.maps_out (halfDisk_sub (h9 h5))))
    · intro t ht
      have : (σ : ℂ) * t = ((σ * t : ℝ) : ℂ) := by push_cast; rfl
      show (ψ (σ * t)).im = 0
      rw [this]
      exact hψr _ ⟨(hab t ht).1, (hab t ht).2.trans_lt hr.2⟩
  rcases hσ with rfl | rfl
  · have := hdiff (a := 1 / 2) (b := r) (fun t ht => by simpa using ht) hr.1
    rw [one_mul, one_mul, e1, e2, ofReal_re, ofReal_re] at this
    linarith
  · have := hdiff (a := -r) (b := -(1 / 2)) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by linarith [hr.1])
    have e3 : (-1 : ℝ) * -r = r := by ring
    have e4 : (-1 : ℝ) * -(1 / 2) = 1 / 2 := by ring
    rw [e3, e4, e1, e2, ofReal_re, ofReal_re] at this
    linarith

end CriticalFK.P461.Hang
