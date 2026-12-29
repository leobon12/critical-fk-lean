import CriticalFK.P939Change
import CriticalFK.P939Inside
import CriticalFK.P850Chart

/-! P939, 9: the ring of the disk grows to the punctured disk; the fields of the outsides converge. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P939
open S49 P616
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

theorem cring_rim {ρ : ℝ} (h : 0 < ρ) : P615.cring ρ ⊆ rim 0 := fun _ hz => (P615.mem_edge one_pos).2 ⟨h.trans_le hz.1, hz.2⟩

theorem chart_bound {U Γ : Set ℂ} {p : ℂ} {a : ℂ → ℂ} (ha : RingChart 0 U Γ p a) {ρ : ℝ} (h : 0 < ρ) :
    ∃ R > 0, ∀ v ∈ P615.cring ρ, ‖a v‖ ≤ R := by
  obtain ⟨R, hR⟩ := (P615.isCompact_cring ρ).exists_bound_of_continuousOn (ha.cont.mono (cring_rim h))
  exact ⟨max R 1, lt_max_of_lt_right one_pos, fun v hv => (hR v hv).trans (le_max_left _ _)⟩

section
variable {y : Ball} {L : Loop} {p : ℂ} {a : ℂ → ℂ} {K : ℕ → ℝ} {c : ℕ → ℂ} {x : ℕ → Core} {M : ℕ → Loop} {a' : ℕ → ℂ → ℂ} {r : ℕ → ℝ}

theorem exp_large (hK : Tendsto K atTop atTop) (R : ℝ) : ∀ᶠ j in atTop, R < Real.exp (K j) :=
  (Real.tendsto_exp_atTop.comp hK).eventually (eventually_gt_atTop R)

theorem rad_tendsto (S : ∀ j, Seen (K j) (c j) (x j) y) (hK : Tendsto K atTop atTop)
    (hP : ∀ j, Pair L (M j) (c j) p a (a' j) (r j)) : Tendsto r atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  obtain ⟨R, -, hR⟩ := chart_bound (hP 0).ha h0
  filter_upwards [exp_large hK R] with j hj
  have h1 := (hP j).rad_le h0 ((min_le_right _ _).trans_lt (by norm_num)) fun v hv => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ((hR v hv).trans hj.le) (norm_nonneg _)).trans_lt (S j).scale.2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hP j).hb.radius.1]
  linarith [h1.trans (min_le_left _ _)]

theorem change_tends (S : ∀ j, Seen (K j) (c j) (x j) y) (hK : Tendsto K atTop atTop)
    (hP : ∀ j, Pair L (M j) (c j) p a (a' j) (r j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ u ∈ rim (r j), ‖change a (a' j) (c j) u - u‖ < ε :=
  tends_id (fun j => (hP j).edge) (rad_tendsto S hK hP) hε

theorem fields_tend (S : ∀ j, Seen (K j) (c j) (x j) y) (hK : Tendsto K atTop atTop)
    (hP : ∀ j, Pair L (M j) (c j) p a (a' j) (r j)) {ρ : ℝ} (h0 : 0 < ρ) (φ : Test (ringWin ρ)) :
    Tendsto (fun j => chg 2 (ringWin ρ) (a' j) (x j).1 φ) atTop (𝓝 (chg 2 (ringWin ρ) a y.1 φ)) := by
  have ha := (hP 0).ha
  have h2 : 0 < ρ / 2 := by linarith
  obtain ⟨R, -, hR⟩ := chart_bound ha h2
  let good : ℕ → Prop := fun j => r j < ρ ∧ (∀ u ∈ rim (r j), ‖change a (a' j) (c j) u - u‖ < ρ / 2) ∧ R < Real.exp (K j)
  have hgood : ∀ᶠ j in atTop, good j :=
    ((rad_tendsto S hK hP).eventually (gt_mem_nhds h0)).and ((change_tends S hK hP h2).and (exp_large hK R))
  have hsub : ring ρ ⊆ P615.cring (ρ / 2) := fun z hz => ⟨by linarith [hz.1], hz.2.le⟩
  have hsub0 : ring ρ ⊆ ring 0 := fun z hz => ⟨h0.trans hz.1, hz.2⟩
  have hin : ∀ j, good j → ∀ u ∈ ring ρ, u ∈ ring (r j) ∧ change a (a' j) (c j) u ∈ ring 0 ∧
      change a (a' j) (c j) u ∈ P615.cring (ρ / 2) := fun j hj u hu => by
    have h3 : u ∈ ring (r j) := ⟨hj.1.trans hu.1, hu.2⟩
    have h4 := ((hP j).in_ring h3).1
    have h5 := hj.2.1 u (Or.inl h3)
    have h6 := norm_sub_norm_le u (change a (a' j) (c j) u)
    rw [norm_sub_rev] at h6
    exact ⟨h3, h4, by linarith [hu.1], h4.2.le⟩
  have hout : ∀ v ∈ ring 0, a v ≠ 0 := fun v hv => (mem_outside_sphere.1 (ha.image ▸ mem_image_of_mem a hv)).1
  have ca : Conf a (ringWin ρ) deletedPlane := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [P615.points_ringWin]
    · exact ha.hol.mono hsub0
    · exact ha.inj.mono (hsub0.trans subset_union_left)
    · rw [points_deleted]; exact fun v hv => hout v (hsub0 hv)
  have cb : ∀ j, good j → Conf (a ∘ change a (a' j) (c j)) (ringWin ρ) (coreWin (K j)) := fun j hj => by
    have hE := (hP j).edge
    refine ⟨?_, ?_, ?_⟩ <;> rw [P615.points_ringWin]
    · exact ha.hol.comp (hE.hol.mono fun u hu => (hin j hj u hu).1) fun u hu => (hin j hj u hu).2.1
    · exact fun u hu v hv e => hE.inj (Or.inl (hin j hj u hu).1) (Or.inl (hin j hj v hv).1)
        (ha.inj (Or.inl (hin j hj u hu).2.1) (Or.inl (hin j hj v hv).2.1) e)
    · rw [points_core]
      exact fun u hu => ⟨hout _ (hin j hj u hu).2.1, (hR _ (hin j hj u hu).2.2).trans_lt hj.2.2⟩
  let ψ : ℕ → ℂ → ℂ := fun j => if good j then a ∘ change a (a' j) (c j) else a
  have hψ : ∀ j, Conf (ψ j) (ringWin ρ) deletedPlane := fun j => by
    by_cases hj : good j
    · rw [show ψ j = _ from ite_eq_left hj]
      exact ⟨(cb j hj).diff, (cb j hj).inj, fun u hu => core_le (K j) ((cb j hj).maps hu)⟩
    · rw [show ψ j = _ from ite_eq_right hj]; exact ca
  have hu : UniformContinuousOn a (P615.cring (ρ / 2)) :=
    (P615.isCompact_cring _).uniformContinuousOn_of_continuous (ha.cont.mono (cring_rim h2))
  have hconv : TendstoLocallyUniformlyOn ψ a atTop (points (ringWin ρ)) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
    filter_upwards [hgood, change_tends S hK hP hδ] with j hj h3 u hu'
    rw [P615.points_ringWin] at hu'
    rw [show ψ j = _ from ite_eq_left hj]
    refine hd u (hsub hu') _ (hin j hj u hu').2.2 ?_
    rw [dist_comm, dist_eq_norm]
    exact h3 u (Or.inl (hin j hj u hu').1)
  refine (P850.chg_tendsto (γ := fun _ => 2) tendsto_const_nhds hψ ca hconv (h := fun _ => y.1) (fun φ => tendsto_const_nhds) φ).congr' ?_
  filter_upwards [hgood] with j hj
  rw [show ψ j = _ from ite_eq_left hj, ← read_same (S j) (cb j hj)]
  congr 1
  refine S03S2.chg_congr' 2 ?_ _
  rw [P615.points_ringWin]
  exact fun u hu => ((hP j).eq (Or.inl (hin j hj u hu).1)).symm
end

end CriticalFK.P939
