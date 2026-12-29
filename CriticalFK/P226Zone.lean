import IGBlueprint.Lib.N59_1FinFld
import IGBlueprint.Lib.N72_8FinGorTwA
import IGBlueprint.Lib.N67_1FinOpn
import IGBlueprint.Lib.N59_1FinFil
import IGBlueprint.Lib.N72_8FinGorTwE

/-!
# P226: the coordinate change between two restarted paths

`Patch M η a₀ ρ`: `M` is a chart change on the ball, on the upper side of the real line (the ball may lie in the open half-plane or
may be centered at a real point). `zn`: the zone of the tip `0` in the chart `fA`; it is chosen by a component `O` of the open
half-plane. `zone_over`: on the zone `M ∘ fA` runs over the domain of `fB`. One statement serves for the source, for contacts and
for interior points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open IGBlueprint.Lib.N72_8Fin (Loc loc_trans_conj loc_trans_eq loc_trans_real loc_trans_diff loc_trans_deriv loc_im_sign loc_trans_inj loc_trans_lift)
open QuantumZipper (Hbar)

/-- A chart change near a point of the closed half-plane. -/
structure Patch (M : ℂ → ℂ) (η : ℂ → ℝ) (a₀ : ℂ) (ρ : ℝ) : Prop where
  diff : DifferentiableOn ℂ M (ball a₀ ρ)
  inj : InjOn M (ball a₀ ρ)
  up : ∀ z ∈ ball a₀ ρ, z ∈ H → M z ∈ H
  real : ∀ x : ℝ, (x : ℂ) ∈ ball a₀ ρ → (M x).im = 0
  lift : Lift (ball a₀ ρ ∩ H) M η

variable {M : ℂ → ℂ} {η : ℂ → ℝ} {a₀ a b : ℂ} {ρ : ℝ} {T T' : Set ℂ} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} {O : Set ℂ}

/-- The zone of the component `O`. -/
def zn (f : ℂ → ℂ) (a₀ : ℂ) (ρ : ℝ) (O : Set ℂ) : Set ℂ :=
  {z | f (fold z) ∈ ball a₀ ρ ∧ ∃ δ > 0, ∀ w ∈ ball z δ, w.im ≠ 0 → fold w ∈ O}

theorem zn_open (hA : Plate fA θA) : IsOpen (zn fA a₀ ρ O) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨h1, δ, hδ, h2⟩
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage (cont_fold hA)) z h1
  refine ⟨min ε (δ / 2), lt_min hε (half_pos hδ), fun w hw => ⟨h3 (ball_subset_ball (min_le_left _ _) hw), δ / 2, half_pos hδ, fun u hu hu' => h2 u ?_ hu'⟩⟩
  have h4 : dist w z < δ / 2 := (mem_ball.1 hw).trans_le (min_le_right _ _)
  exact mem_ball.2 ((dist_triangle u w z).trans_lt (by linarith [mem_ball.1 hu]))

theorem zn_symm {z : ℂ} (hz : z ∈ zn fA a₀ ρ O) : conj z ∈ zn fA a₀ ρ O := by
  obtain ⟨h1, δ, hδ, h2⟩ := hz
  refine ⟨by rwa [fold_conj], δ, hδ, fun w hw hw' => ?_⟩
  rw [← fold_conj]
  refine h2 _ ?_ (by rwa [Complex.conj_im, neg_ne_zero])
  rw [mem_ball, ← Complex.dist_conj_conj, Complex.conj_conj]; exact hw

theorem zn_up {z : ℂ} (hz : z ∈ zn fA a₀ ρ O) (h : z ∈ H) : z ∈ O := by
  obtain ⟨-, δ, hδ, h2⟩ := hz
  have := h2 z (mem_ball_self hδ) (show (0 : ℝ) < z.im from h).ne'
  rwa [fold_of (H_sub h)] at this

theorem zn_ball {z : ℂ} (hz : z ∈ zn fA a₀ ρ O) (h : z ∈ Hbar) : fA z ∈ ball a₀ ρ := by
  have := hz.1; rwa [fold_of h] at this

/-- A small half ball is in the zone of the ball. -/
theorem exists_half (hA : Plate fA θA) {z : ℂ} (hz : fA (fold z) ∈ ball a₀ ρ) :
    ∃ δ > 0, ball (fold z) δ ∩ H ⊆ {w | w ∈ H ∧ fA w ∈ ball a₀ ρ} := by
  have h1 : fA (fold (fold z)) ∈ ball a₀ ρ := by rwa [fold_of (fold_mem z)]
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage (cont_fold hA)) (fold z) h1
  refine ⟨ε, hε, fun w hw => ⟨hw.2, ?_⟩⟩
  have := h3 hw.1
  rwa [mem_preimage, fold_of (H_sub hw.2)] at this

theorem fold_half {z w : ℂ} {δ : ℝ} (hw : w ∈ ball z δ) (h : w.im ≠ 0) : fold w ∈ ball (fold z) δ ∩ H :=
  ⟨(fold_dist w z).trans_lt hw, fold_up h⟩

theorem half_conn (z : ℂ) (δ : ℝ) : IsPreconnected (ball z δ ∩ H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected

theorem half_ne (z : ℂ) {δ : ℝ} (hδ : 0 < δ) : (ball (fold z) δ ∩ H).Nonempty := by
  obtain ⟨w, hw, h⟩ := mem_closure_iff_nhds.1 (mem_closure_uh (fold_mem z)) _ (ball_mem_nhds _ hδ)
  exact ⟨w, hw, h⟩

/-- **A connected set through the tip lies in the zone of the tip.** -/
theorem zn_sub (hA : Plate fA θA) {z₀ : ℂ} (hO : O = connectedComponentIn {w | w ∈ H ∧ fA w ∈ ball a₀ ρ} z₀) {K : Set ℂ}
    (hK : IsPreconnected K) (hKb : ∀ z ∈ K, fA (fold z) ∈ ball a₀ ρ) (hne : (K ∩ zn fA a₀ ρ O).Nonempty) : K ⊆ zn fA a₀ ρ O := by
  set A₂ : Set ℂ := {z | fA (fold z) ∈ ball a₀ ρ ∧ ∃ δ > 0, ∀ w ∈ ball z δ, w.im ≠ 0 → fold w ∈ Oᶜ} with hA₂
  have h2 : IsOpen A₂ := zn_open (O := Oᶜ) hA
  refine hK.subset_left_of_subset_union (zn_open hA) h2 ?_ (fun z hz => ?_) hne
  · rw [Set.disjoint_left]
    rintro z ⟨-, δ, hδ, h3⟩ ⟨-, δ', hδ', h4⟩
    obtain ⟨w, hw, h5⟩ : ∃ w ∈ ball z (min δ δ'), w.im ≠ 0 := by
      have h5 : Dense {w : ℂ | w.im ≠ 0} := (dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im
      obtain ⟨w, hw, h6⟩ := mem_closure_iff_nhds.1 (h5 z) _ (ball_mem_nhds z (lt_min hδ hδ'))
      exact ⟨w, hw, h6⟩
    exact h4 w (ball_subset_ball (min_le_right _ _) hw) h5 (h3 w (ball_subset_ball (min_le_left _ _) hw) h5)
  · obtain ⟨δ, hδ, h3⟩ := exists_half hA (hKb z hz)
    by_cases h4 : (ball (fold z) δ ∩ H ∩ O).Nonempty
    · refine Or.inl ⟨hKb z hz, δ, hδ, fun w hw hw' => ?_⟩
      obtain ⟨u, hu, hu'⟩ := h4
      rw [hO] at hu' ⊢
      rw [connectedComponentIn_eq hu']
      exact (half_conn _ _).subset_connectedComponentIn hu h3 (fold_half hw hw')
    · exact Or.inr ⟨hKb z hz, δ, hδ, fun w hw hw' h5 => h4 ⟨_, fold_half hw hw', h5⟩⟩

/-- The tip is in its zone. -/
theorem zn_zero (hA : Plate fA θA) (h0 : fA 0 ∈ ball a₀ ρ) : ∃ δ > 0, ∀ z₀ ∈ ball (0 : ℂ) δ, z₀ ∈ H →
    fA z₀ ∈ ball a₀ ρ ∧ (0 : ℂ) ∈ zn fA a₀ ρ (connectedComponentIn {w | w ∈ H ∧ fA w ∈ ball a₀ ρ} z₀) := by
  have h1 : fA (fold 0) ∈ ball a₀ ρ := by rwa [fold_zero]
  obtain ⟨δ, hδ, h3⟩ := exists_half hA h1
  rw [fold_zero] at h3
  refine ⟨δ, hδ, fun z₀ hz hz' => ⟨(h3 ⟨hz, hz'⟩).2, h1, δ, hδ, fun w hw hw' => ?_⟩⟩
  have := fold_half hw hw'
  rw [fold_zero] at this
  exact (half_conn _ _).subset_connectedComponentIn ⟨hz, hz'⟩ h3 this

/-- **On the zone the first chart runs over the domain of the second chart.** -/
theorem zone_over (hM : Patch M η a₀ ρ) (hA : Slit 0 T a fA θA) (hB : Slit 0 T' b fB θB)
    (hT : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → (z ∈ T ↔ M z ∈ T')) {z₀ : ℂ} (hO : O = connectedComponentIn {w | w ∈ H ∧ fA w ∈ ball a₀ ρ} z₀)
    (hz₀ : z₀ ∈ H) (hz₁ : fA z₀ ∈ ball a₀ ρ) (hz₂ : M (fA z₀) ∈ fB '' H) : Over (M ∘ fA) fB (zn fA a₀ ρ O) := by
  have hOs : O ⊆ {w | w ∈ H ∧ fA w ∈ ball a₀ ρ} := hO ▸ connectedComponentIn_subset _ _
  have hall : (M ∘ fA) '' O ⊆ fB '' H := by
    refine hB.grab ?_ ?_ ?_ ⟨_, mem_image_of_mem _ (hO ▸ mem_connectedComponentIn ⟨hz₀, hz₁⟩), hz₂⟩
    · rw [hO] at hOs ⊢
      exact isPreconnected_connectedComponentIn.image _ (hM.diff.continuousOn.comp (hA.plate.cont.mono fun w hw => H_sub (hOs hw).1) fun w hw => (hOs hw).2)
    · rintro _ ⟨u, hu, rfl⟩; exact hM.up _ (hOs hu).2 (hA.plate.up (hOs hu).1)
    · rintro _ ⟨u, hu, rfl⟩ h
      exact hA.disj u (hOs hu).1 ((hT _ (hOs hu).2 (H_sub (hA.plate.up (hOs hu).1))).2 h)
  refine ⟨zn_open hA.plate, fun z hz => zn_symm hz, fun z hz h => hall (mem_image_of_mem _ (zn_up hz h)), fun x hx h => ?_⟩
  have hxB := zn_ball hx (real_mem x)
  obtain ⟨u, hu, he⟩ := h
  have he' : fB u = M (fA x) := he
  have h1 : fA x ∉ T := fun h => hB.disj u hu (he' ▸ (hT _ hxB (hA.plate.maps (real_mem x))).1 h)
  have h2 := real_of (hA.free_real h1).2.1
  have h3 : 0 < (fB u).im := hB.plate.up hu
  rw [he', h2, hM.real _ (h2 ▸ hxB)] at h3
  exact lt_irrefl _ h3

/-- The first chart in the second plane. -/
theorem zone_loc (h : Patch M η a₀ ρ) (hA : Plate fA θA) : Loc (M ∘ fA) (fun z => η (fA z) + θA z) (zn fA a₀ ρ O) := by
  have hm : MapsTo fA (zn fA a₀ ρ O ∩ H) (ball a₀ ρ ∩ H) := fun z hz => ⟨zn_ball hz.1 (H_sub hz.2), hA.up hz.2⟩
  have hH : zn fA a₀ ρ O ∩ H ⊆ H := inter_subset_right
  refine ⟨h.diff.continuousOn.comp (hA.cont.mono inter_subset_right) fun z hz => zn_ball hz.1 hz.2,
    h.diff.comp (hA.hol.mono hH) fun z hz => (hm hz).1, h.inj.comp (hA.inj.mono hH) fun z hz => (hm hz).1,
    (h.lift.1.comp (hA.hol.continuousOn.mono hH) hm).add (hA.lift.1.mono hH), fun z hz => ?_⟩
  have h1 := h.diff.differentiableAt (isOpen_ball.mem_nhds (hm hz).1)
  have h2 := hA.hol.differentiableAt (isOpen_uh.mem_nhds hz.2)
  rw [deriv_comp z h1 h2]
  exact N4_5X.argOf_mul (h.lift.2 _ (hm hz)) (hA.lift.2 z hz.2)

/-- Why the tip of the second chart has only the preimage `0` for the coordinate change: it has one real preimage (an interior tip),
or the real points on one side `σ` are free for both charts (a contact). -/
def TipCond (M fA fB : ℂ → ℂ) (T T' : Set ℂ) (a₀ b : ℂ) (ρ : ℝ) : Prop :=
  (∀ x : ℝ, fB x = b → x = 0) ∨ ∃ σ : Side, (∀ x ∈ σ.ray, fA x ∉ T) ∧ (∀ x ∈ σ.ray, fB x ∉ T') ∧
    ∀ x : ℝ, (x : ℂ) ∈ ball a₀ ρ → 0 < σ.sign * (M x).re

/-- The coordinate change fixes the tip. -/
theorem zone_tip (hL : Loc (M ∘ fA) (fun z => η (fA z) + θA z) (zn fA a₀ ρ O)) (hA : Slit 0 T a fA θA) (hB : Slit 0 T' b fB θB)
    (hU : Over (M ∘ fA) fB (zn fA a₀ ρ O)) (h0 : (0 : ℂ) ∈ zn fA a₀ ρ O) (hab : M a = b)
    (hT : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → (z ∈ T ↔ M z ∈ T')) (one : TipCond M fA fB T T' a₀ b ρ) :
    N59_1Fin.trans (M ∘ fA) fB 0 = 0 := by
  have h0' : ((0 : ℝ) : ℂ) ∈ zn fA a₀ ρ O := by rwa [Complex.ofReal_zero]
  have h1 := real_of (loc_trans_real hL hB.plate hU h0')
  rw [Complex.ofReal_zero] at h1
  have h2 := loc_trans_eq hL hB.plate hU h0 (by have := real_mem 0; rwa [Complex.ofReal_zero] at this)
  rw [Function.comp_apply, hA.tip, hab, h1] at h2
  rcases one with one | ⟨σ, f1, f2, f3⟩
  · rw [h1, one _ h2, Complex.ofReal_zero]
  set v := (N59_1Fin.trans (M ∘ fA) fB 0).re with hv
  have h3 : v ∉ σ.ray := fun h => f2 v h (h2 ▸ hB.mem)
  have ray : ∀ p ∈ σ.ray, (p : ℂ) ∈ zn fA a₀ ρ O → 0 < σ.sign * (N59_1Fin.trans (M ∘ fA) fB p).re := fun p hp hpU => by
    have g1 := real_of (loc_trans_real hL hB.plate hU hpU)
    have hpB := zn_ball hpU (real_mem p)
    have g2 := loc_trans_eq hL hB.plate hU hpU (real_mem p)
    set u := (N59_1Fin.trans (M ∘ fA) fB p).re
    rw [g1, Function.comp_apply] at g2
    have g3 : fB u ∉ T' := fun h => f1 p hp ((hT _ hpB (hA.plate.maps (real_mem p))).2 (g2 ▸ h))
    obtain ⟨g4, g5, g6⟩ := hB.free_real g3
    rcases side_cases σ g4 with g7 | ⟨s, g7, g8⟩
    · exact g7
    · exfalso
      have g9 := g6 s g7
      have g10 := real_of (hA.free_real (f1 p hp)).2.1
      rw [g10] at hpB
      have := f3 _ hpB
      rw [g2, g10, g8, sub_zero] at g9; linarith
  have h4 : 0 ≤ σ.sign * v := by
    have hc : ContinuousAt (N59_1Fin.trans (M ∘ fA) fB) 0 := ((loc_trans_diff hL hB.plate hU).differentiableAt (hU.isOpen.mem_nhds h0)).continuousAt
    have h5 : Tendsto (fun s : ℝ => ((σ.sign * s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => ((σ.sign * s : ℝ) : ℂ) := by fun_prop
      have := this.tendsto 0
      rw [mul_zero, Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h6 : Tendsto (fun s : ℝ => σ.sign * (N59_1Fin.trans (M ∘ fA) fB ((σ.sign * s : ℝ) : ℂ)).re) (𝓝[>] 0) (𝓝 (σ.sign * v)) :=
      ((Complex.continuous_re.tendsto _).comp (hc.tendsto.comp h5)).const_mul _
    refine ge_of_tendsto h6 ?_
    filter_upwards [h5.eventually (hU.isOpen.mem_nhds h0), self_mem_nhdsWithin] with s hs hs'
    exact (ray _ (ray_of σ hs') hs).le
  have h5 : σ.sign * v = 0 := le_antisymm (not_lt.1 h3) h4
  have h6 : v = 0 := by
    rcases mul_eq_zero.1 h5 with h | h
    · cases σ <;> simp [Side.sign] at h
    · exact h
  rw [h1, h6, Complex.ofReal_zero]

/-- The zone starts at an interior tip. -/
theorem germ_in (hM : ContinuousAt M a) (hA : Slit 0 T a fA θA) (hab : M a = b) (hT : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → (z ∈ T ↔ M z ∈ T'))
    (hcov : ∃ δ > 0, ∀ z ∈ ball b δ, z ∉ T' → z ∈ fB '' H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ ball (0 : ℂ) δ, z ∈ H ∧ (fA z ∈ ball a₀ ρ → M (fA z) ∈ fB '' H) := by
  obtain ⟨ε, hε, hc⟩ := hcov
  have h1 : Tendsto (fun z => M (fA z)) (𝓝[H] (0 : ℂ)) (𝓝 b) := by
    have h2 := (hA.plate.cont 0 (by have := real_mem 0; rwa [Complex.ofReal_zero] at this)).tendsto.mono_left (nhdsWithin_mono _ H_sub)
    rw [hA.tip] at h2
    exact hab ▸ hM.tendsto.comp h2
  have : (𝓝[H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh (by simp))
  have h2 : ∀ᶠ z in 𝓝[H] (0 : ℂ), z ∈ ball (0 : ℂ) δ := nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hδ)
  obtain ⟨z, hz1, hz2, hz3⟩ := ((h1.eventually (ball_mem_nhds _ hε)).and (h2.and self_mem_nhdsWithin)).exists
  exact ⟨z, hz2, hz3, fun h => hc _ hz1 fun h' => hA.disj z hz3 ((hT _ h (H_sub (hA.plate.up hz3))).2 h')⟩

/-- The zone starts at a contact. -/
theorem germ_tip {σ : Side} {x : ℝ} {y : ℝ} (hM : Patch M η a₀ ρ) (hA : Tip 0 σ T x fA θA) (hB : Tip 0 σ T' y fB θB) (hx : (x : ℂ) ∈ ball a₀ ρ)
    (hT : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → (z ∈ T ↔ M z ∈ T')) (hs : ∀ v : ℝ, (v : ℂ) ∈ ball a₀ ρ → 0 < σ.sign * (v - x) → 0 < σ.sign * ((M v).re - y))
    {δ : ℝ} (hδ : 0 < δ) : ∃ z ∈ ball (0 : ℂ) δ, z ∈ H ∧ (fA z ∈ ball a₀ ρ → M (fA z) ∈ fB '' H) := by
  have h0B : fA (fold 0) ∈ ball a₀ ρ := by rw [fold_zero, hA.tip]; exact hx
  obtain ⟨ε₀, hε₀, hb⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage (cont_fold hA.plate)) 0 h0B
  have hs0 : 0 < min δ ε₀ / 2 := half_pos (lt_min hδ hε₀)
  set p : ℝ := σ.sign * (min δ ε₀ / 2) with hp
  have hpn : (p : ℂ) ∈ ball (0 : ℂ) (min δ ε₀) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign],
      one_mul, abs_of_pos hs0]; exact half_lt_self (lt_min hδ hε₀)
  have hv : fA p = ((fA p).re : ℂ) := real_of (hA.im_ray (ray_of σ hs0))
  have hvB : fA p ∈ ball a₀ ρ := by
    have := hb (ball_subset_ball (min_le_right _ _) hpn)
    rwa [mem_preimage, fold_real] at this
  rw [hv] at hvB
  set v := (fA p).re with hvd
  obtain ⟨s', hs', he⟩ := hB.pos_surj (hs v hvB (hA.pos_pos hs0))
  have hσ : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
  have hMv := real_of (hM.real v hvB)
  have he' : fB ((σ.sign * s' : ℝ) : ℂ) = (((M v).re : ℝ) : ℂ) := by
    rw [real_of (hB.im_ray (ray_of σ hs'))]
    have := mul_left_cancel₀ hσ he
    congr 1; linarith
  have hn : (((M v).re : ℝ) : ℂ) ∉ T' := fun h => hA.free p (ray_of σ hs0) (by rw [hv]; exact (hT _ hvB (real_mem v)).2 (by rw [hMv]; exact h))
  obtain ⟨ε, hε, h1⟩ := hB.half_disk he' hn
  have h2 : Tendsto fA (𝓝[H] (p : ℂ)) (𝓝 (v : ℂ)) := by
    have := (hA.plate.cont p (real_mem p)).tendsto.mono_left (nhdsWithin_mono _ H_sub)
    rwa [hv] at this
  have h3 : Tendsto (fun z => M (fA z)) (𝓝[H] (p : ℂ)) (𝓝 (((M v).re : ℝ) : ℂ)) := by
    have := ((hM.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hvB)).tendsto).comp h2
    rwa [hMv] at this
  have := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh (real_mem p))
  have h4 : ∀ᶠ z in 𝓝[H] (p : ℂ), z ∈ ball (0 : ℂ) (min δ ε₀) := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hpn)
  obtain ⟨z, hz1, hz2, hz3⟩ := ((h3.eventually (ball_mem_nhds _ hε)).and (h4.and self_mem_nhdsWithin)).exists
  exact ⟨z, ball_subset_ball (min_le_left _ _) hz2, hz3, fun h => h1 ⟨hz1, hM.up _ h (hA.plate.up hz3)⟩⟩

/-- **The argument of a coordinate change near the tip** is near a multiple of `2π`. -/
theorem exists_ground {P : ℂ → ℂ} {U : Set ℂ} {μ : ℂ → ℝ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hP : DifferentiableOn ℂ P U) (hp : 0 < deriv P 0)
    (hμ : Lift (U ∩ H) P μ) : ∃ n : ℤ, Tendsto (fun z => μ z - n * (2 * π)) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
  have hd : ContinuousAt (deriv P) 0 := ((hP.analyticAt (hU.mem_nhds h0)).deriv).continuousAt
  have hre : 0 < (deriv P 0).re := (Complex.pos_iff.1 hp).1
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds h0)
    (hd.preimage_mem_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)))
  set D := ball (0 : ℂ) δ ∩ H with hD
  have hDU : D ⊆ U ∩ H := fun z hz => ⟨(hb hz.1).1, hz.2⟩
  have hc : ContinuousOn (fun z => Complex.arg (deriv P z)) (ball (0 : ℂ) δ) := fun z hz =>
    ((Complex.continuousAt_arg (Or.inl (hb hz).2)).comp ((hP.analyticAt (hU.mem_nhds (hb hz).1)).deriv).continuousAt).continuousWithinAt
  have hlift : ∀ z ∈ D, ArgOf (μ z) (deriv P z) ∧ ArgOf (Complex.arg (deriv P z)) (deriv P z) := fun z hz =>
    ⟨hμ.2 z (hDU hz), N59_2Fin.argOf_principal fun h => by have := (hb hz.1).2; simp [h] at this⟩
  obtain ⟨z0, hz0, hz0'⟩ := mem_closure_iff_nhds.1 (mem_closure_uh (z := 0) (by simp)) _ (ball_mem_nhds _ hδ)
  have hz0D : z0 ∈ D := ⟨hz0, hz0'⟩
  obtain ⟨n, hn⟩ := N4_1Gap.argOf_turns (hlift z0 hz0D).1 (hlift z0 hz0D).2
  have key : ∀ z ∈ D, μ z - n * (2 * π) = Complex.arg (deriv P z) := fun z hz => by
    have h4 := N4_1Gap.lifts_sub_const (half_conn 0 δ) (hμ.1.mono hDU) (hc.mono inter_subset_left) hlift hz hz0D
    rw [hn] at h4; linarith
  refine ⟨n, ?_⟩
  have h5 : Tendsto (fun z => Complex.arg (deriv P z)) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
    have h6 := ((hc.continuousAt (ball_mem_nhds _ hδ)).tendsto).mono_left (nhdsWithin_le_nhds (s := H))
    rwa [show Complex.arg (deriv P 0) = 0 from Complex.arg_eq_zero_iff.2 ⟨hre.le, (Complex.pos_iff.1 hp).2.symm⟩] at h6
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hδ)] with z hz hz'
  exact (key z ⟨hz', hz⟩).symm

end CriticalFK.P226
