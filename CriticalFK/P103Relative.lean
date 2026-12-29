import CriticalFK.S05Statements4
import MoT.S05M7
import MoT.Pf.S23_I1c
import IGBlueprint.Lib.N59_2ConnectedCluster
import IGBlueprint.Lib.N28_2AccessBoundary
import CriticalFK.P103Topology

/-! P103: a chart read in an earlier chart extends to the closed disk. The
cluster set of the relative chart at a boundary point is connected, and the
earlier chart is constant on it; so it is one point. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P103
open CriticalFK.S05

/-- Every chart of `U` extends to the closed disk. -/
def Good (U : Set ℂ) : Prop := ∀ f, IsComponentChart U f → IsOpen U ∧ IsConnected U ∧
  ContinuousOn (radialExtension f) (Metric.closedBall 0 1) ∧
  radialExtension f '' Metric.closedBall 0 1 = closure U

theorem good_of_comp (η : C(unitInterval, ℂ)) {U : Set ℂ}
    (hU : IsComp (IGBlueprint.D \ range η) U) : Good U := fun _ hf =>
  have h := comp_facts (isCompact_range η.continuous) hU
  ⟨h.1, h.2.1, chart_closure η hU hf⟩

theorem good_empty : Good ∅ := fun f hf =>
  (hf.2.mapsTo (show (0 : ℂ) ∈ IGBlueprint.D by simp [IGBlueprint.D])).elim

theorem radial_inside {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ IGBlueprint.D) : radialExtension f z = f z := by
  have : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  simp [radialExtension, this]

theorem radial_const (c : ℂ) : EqOn (radialExtension fun _ => c) (fun _ => c)
    (Metric.closedBall 0 1) := radial_eq continuousOn_const fun _ _ => rfl

/-- The chart is constant on no nontrivial connected subset of the closed disk. -/
theorem fiber_subsingleton {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U) {A : ℂ → ℂ}
    (hA : IsComponentChart U A) (hAc : ContinuousOn A (Metric.closedBall 0 1)) (p : ℂ)
    {C : Set ℂ} (hC : C ⊆ Metric.closedBall 0 1 ∩ A ⁻¹' {p}) (hCc : IsPreconnected C) :
    C.Subsingleton := by
  intro x hx y hy
  by_contra hne
  let T := Lib.HydroBdry.T
  have hdh : T.symm '' disc = half := by
    rw [← Lib.HydroBdry.T_image_half, T.image_symm, T.preimage_image]
  have hdc : T.symm '' closure disc = closure half := by rw [T.symm.image_closure, hdh]
  have hTc : MapsTo T (closure half) (closure disc) := by
    rw [← hdc]; rintro _ ⟨z, hz, rfl⟩; simpa using hz
  have hd : closure disc = pt '' Metric.closedBall 0 1 := closure_disk
  have hext : ContinuousOn (atInfinity A) (closure disc) := by
    rw [hd]
    rintro _ ⟨z, hz, rfl⟩
    have h1 : Tendsto (atInfinity A ∘ pt) (𝓝[Metric.closedBall 0 1] z) (𝓝 (pt (A z))) :=
      (pt_emb.continuous.tendsto _).comp (hAc z hz)
    show Tendsto _ (𝓝[pt '' _] (pt z)) (𝓝 (pt (A z)))
    rw [← pt_emb.isInducing.map_nhdsWithin_eq]
    exact tendsto_map'_iff.2 h1
  have hu := MoT.S05M7.disc_half (uniformization hUo hUc hA)
  have he : Extended (atInfinity A ∘ T) half (pt '' U) :=
    ⟨hu, hext.comp T.continuous.continuousOn hTc⟩
  refine MoT.Sec23.not_const_on_connected he (C := T.symm '' (pt '' C)) (y := T.symm (pt x))
    (y' := T.symm (pt y))
    ((hCc.image _ pt_emb.continuous.continuousOn).image _ T.symm.continuous.continuousOn) ?_
    ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    (fun h => hne (pt_emb.injective (T.symm.injective h))) (pt p) ?_
  · rw [← hdc, hd]
    exact image_mono (image_mono fun z hz => (hC hz).1)
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    show atInfinity A (T (T.symm (pt z))) = pt p
    rw [T.apply_symm_apply]
    exact congrArg pt (hC hz).2

theorem inverseChart_spec {f : ℂ → ℂ} {U : Set ℂ} (hf : BijOn f IGBlueprint.D U) {p : ℂ}
    (hp : p ∈ U) : inverseChart f p ∈ IGBlueprint.D ∧ f (inverseChart f p) = p := by
  obtain ⟨z, hz, rfl⟩ := hf.surjOn hp
  have h : ∃! w, w ∈ IGBlueprint.D ∧ f w = f z :=
    ⟨z, ⟨hz, rfl⟩, fun w hw => hf.injOn hw.1 hz hw.2⟩
  unfold inverseChart
  rw [dite_eq_left h]
  exact h.exists.choose_spec

/-- **Relative charts extend.** -/
theorem relative_closure {U V : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U) {A B : ℂ → ℂ}
    (hA : IsComponentChart U A) (hAc : ContinuousOn A (Metric.closedBall 0 1))
    (hB : IsComponentChart V B) (hBc : ContinuousOn B (Metric.closedBall 0 1)) (hVU : V ⊆ U) :
    ContinuousOn (radialExtension (inverseChart A ∘ B)) (Metric.closedBall 0 1) := by
  set φ := inverseChart A ∘ B
  have hφ : ∀ z ∈ IGBlueprint.D, φ z ∈ IGBlueprint.D ∧ A (φ z) = B z := fun z hz =>
    inverseChart_spec hA.2 (hVU (hB.2.mapsTo hz))
  have hinv : ContinuousOn φ IGBlueprint.D := by
    have h0 := (Lib.N28_2.differentiableOn_invFunOn_ball hA.1 hA.2.injOn).continuousOn
    refine (h0.comp hB.1.continuousOn fun z hz => ?_).congr fun z hz => ?_
    · exact hA.2.image_eq ▸ hVU (hB.2.mapsTo hz)
    · have hm : B z ∈ A '' IGBlueprint.D := hA.2.image_eq ▸ hVU (hB.2.mapsTo hz)
      exact hA.2.injOn (hφ z hz).1 (Function.invFunOn_mem hm)
        ((hφ z hz).2.trans (Function.invFunOn_eq hm).symm)
  have hcl : Metric.closedBall (0 : ℂ) 1 ⊆ closure IGBlueprint.D :=
    (closure_ball (0 : ℂ) one_ne_zero).ge
  have hlim : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, ∃ y, Tendsto φ (𝓝[IGBlueprint.D] x) (𝓝 y) := by
    intro x hx
    have : (𝓝[IGBlueprint.D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hx)
    have hself : ∀ᶠ z in 𝓝[IGBlueprint.D] x, z ∈ IGBlueprint.D := self_mem_nhdsWithin
    have h1 : Tendsto (A ∘ φ) (𝓝[IGBlueprint.D] x) (𝓝 (B x)) := by
      have h1 : Tendsto B (𝓝[IGBlueprint.D] x) (𝓝 (B x)) :=
        (hBc x hx).mono_left (nhdsWithin_mono _ Metric.ball_subset_closedBall)
      exact h1.congr' (hself.mono fun z hz => (hφ z hz).2.symm)
    have h2 : ∀ O ∈ 𝓝[IGBlueprint.D] x, ∃ V ∈ 𝓝[IGBlueprint.D] x, V ⊆ O ∧
        IsPreconnected (φ '' V) := by
      intro O hO
      obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.1 hO
      refine ⟨Metric.ball x ε ∩ IGBlueprint.D, inter_comm _ _ ▸
        inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hε), hs, ?_⟩
      exact ((convex_ball x ε).inter (convex_ball (0 : ℂ) 1)).isPreconnected.image _
        (hinv.mono inter_subset_right)
    obtain ⟨y, -, -, hy⟩ := Lib.N59_2.tendsto_lift_of_disconnected_fiber
      (isCompact_closedBall (0 : ℂ) 1)
      (hself.mono fun z hz => Metric.ball_subset_closedBall (hφ z hz).1) hAc h1 h2
      (fun C hC hCc => fiber_subsingleton hUo hUc hA hAc (B x) hC hCc)
    exact ⟨y, hy⟩
  have hG := continuousOn_extendFrom hcl hlim
  exact hG.congr (radial_eq hG fun z hz => extendFrom_eq (subset_closure hz) (hinv z hz))

/-- The selected chart is an extended chart, or zero. -/
theorem componentChart_cases {U : Set ℂ} (hU : Good U) :
    (IsOpen U ∧ IsConnected U ∧ IsComponentChart U (componentChart U) ∧
      ContinuousOn (componentChart U) (Metric.closedBall 0 1) ∧
      componentChart U '' Metric.closedBall 0 1 = closure U) ∨
    componentChart U = fun _ => 0 := by
  unfold componentChart
  split_ifs with h
  · left
    have hf := h.choose_spec.1
    set f := h.choose
    obtain ⟨h1, h2, h3, h4⟩ := hU f hf
    have he : EqOn (radialExtension f) f IGBlueprint.D := fun z hz => radial_inside hz
    exact ⟨h1, h2, ⟨hf.1.congr he, hf.2.congr he.symm⟩, h3, h4⟩
  · exact Or.inr rfl

/-- The closure clause for one selected chart, zero chart included. -/
theorem selected_closure {U : Set ℂ} (hU : Good U) :
    ContinuousOn (componentChart U) (Metric.closedBall 0 1) ∧
    componentChart U '' Metric.closedBall 0 1 = closure (componentChart U '' IGBlueprint.D) := by
  rcases componentChart_cases hU with ⟨-, -, h1, h2, h3⟩ | h
  · exact ⟨h2, by rw [h3, h1.2.image_eq]⟩
  · rw [h]
    refine ⟨continuousOn_const, ?_⟩
    rw [Nonempty.image_const ⟨0, by simp⟩, Nonempty.image_const ⟨0, by simp [IGBlueprint.D]⟩,
      closure_singleton]

theorem inverseChart_zero : inverseChart (fun _ => 0) = fun _ => 0 := by
  funext p
  unfold inverseChart
  rw [dite_eq_right]
  rintro ⟨z, ⟨hz, h0⟩, hu⟩
  have h1 := hu 0 ⟨by simp [IGBlueprint.D], h0⟩
  have h2 := hu (1 / 2) ⟨by simp [IGBlueprint.D]; norm_num, h0⟩
  rw [← h1] at h2
  norm_num at h2

/-- The relative clause for two selected charts. -/
theorem selected_relative {U V : Set ℂ} (hU : Good U) (hV : Good V) (hVU : V ⊆ U) :
    ContinuousOn (radialExtension (inverseChart (componentChart U) ∘ componentChart V))
      (Metric.closedBall 0 1) := by
  rcases componentChart_cases hV with ⟨-, -, b1, b2, -⟩ | h
  · rcases componentChart_cases hU with ⟨h1, h2, a1, a2, -⟩ | h
    · exact relative_closure h1 h2 a1 a2 b1 b2 hVU
    · rw [h, inverseChart_zero]
      exact continuousOn_const.congr (radial_const 0)
  · rw [h]
    exact continuousOn_const.congr (radial_const (inverseChart (componentChart U) 0))

end CriticalFK.P103
