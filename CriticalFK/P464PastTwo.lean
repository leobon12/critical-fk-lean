import CriticalFK.P464Past

/-! P464, part 6: the state at a stopping time without a loop, before a second stopping time, is read from the past of the second one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P464
open S05 S44
open S07 (geometricMarks SignedRecord signedPast signedStopPast)

variable {c : ℝ} {x y : ℂ} {S S' : Fld dWin → ℝ≥0}

/-- The trace, read from the path of the half-plane. -/
def gd (x y : ℂ) (w : ℂ) : ℂ := P114.Ma (geometricMarks x y) w

theorem meas_gd : Measurable (gd x y) := by
  unfold gd P114.Ma P110.Mo
  exact (measurable_const.mul ((measurable_const.mul measurable_id).add_const _)).div (measurable_id.add_const _)

/-- The exploration, and the trace of the layer, at each time. -/
structure Fine (c : ℝ) (x y : ℂ) (J : Fld dWin) : Prop where
  reg : Reg (geometricMarks x y) (signedExploration c x y J).geometry
  tr : ∀ t, parentTrace (geometricMarks x y) (signedExploration c x y J).geometry t = gd x y ((signedExploration c x y J).geometry.full t)

theorem ae_fine (h1 : Q13_transport) (hg : GoodMarks x y) : ∀ᵐ J ∂levelLaw c, Fine c x y J := by
  have key : ∀ᵐ J ∂levelLaw c, P103.Tame (signedExploration c x y J).geometry := by
    by_cases H : ∃ G, IsCritMap G
    · filter_upwards [ae_tame H hg (h1.2.1 c x y hg)] with J hJ using hJ.gen.tame
    · refine ae_of_all _ fun J => ?_
      rw [geometry_eq c x y J hg, S44.crit, dite_eq_right H]
      exact ⟨continuous_const, fun _ => le_rfl⟩
  filter_upwards [ae_reg h1 hg, key] with J hR hT
  exact ⟨hR, fun t => P114.ma_trace (marks hg) hT t⟩

theorem full_cont (J : Fld dWin) : Continuous (signedExploration c x y J).geometry.full := (steady_signed c x y J).1

theorem meas_eval {Ω : Type} [MeasurableSpace Ω] {u : ℝ≥0 → Ω → ℂ} (hc : ∀ ω, Continuous fun r => u r ω)
    (hm : ∀ r, Measurable (u r)) {T : Ω → ℝ≥0} (hT : Measurable T) : Measurable fun ω => u (T ω) ω :=
  (measurable_uncurry_of_continuous_of_measurable hc hm).comp (hT.prodMk measurable_id)

theorem meas_fix (r : ℝ≥0) : Measurable[Nul (levelLaw c) (Pst c x y S)] fun J =>
    (signedExploration c x y J).geometry.full (min r (S J)) :=
  (measurable_fst.comp ((measurable_pi_apply r).comp pst_stp)).mono le_nul le_rfl

/-- The path at the time `s ∧ S'`, on `{S' < S}`. -/
theorem meas_full (hS' : Stp c x y S') (s : ℝ≥0) : Measurable[Nul (levelLaw c) (Pst c x y S)] fun J =>
    (signedExploration c x y J).geometry.full (min (min s (cutT S S' J)) (S J)) := by
  exact @meas_eval _ (Nul (levelLaw c) (Pst c x y S)) (fun r J => (signedExploration c x y J).geometry.full (min r (S J)))
    (fun J => (full_cont J).comp (continuous_id.min continuous_const)) meas_fix (fun J => min s (cutT S S' J))
    (@Measurable.min _ _ _ _ _ _ _ _ _ _ _ (@measurable_const _ _ _ (_) s) (meas_cutT hS'))

/-- The layer at a fixed time, stopped. -/
theorem meas_rev (r : ℝ≥0) : Measurable[Nul (levelLaw c) (Pst c x y S)] fun J => (signedExploration c x y J).revealed (min r (S J)) :=
  (measurable_snd.comp ((measurable_pi_apply r).comp pst_stp)).mono le_nul le_rfl

/-- **The labels at `S'`**: limits from the right. -/
theorem meas_label_at (hS' : Stp c x y S') (h1 : Q13_transport) (hg : GoodMarks x y)
    (h0 : ∀ᵐ J ∂levelLaw c, ZeroGap (signedExploration c x y J).geometry (S' J)) (n : ℕ) :
    Measurable[Nul (levelLaw c) (Pst c x y S)] fun J => if S' J < S J then ((signedExploration c x y J).revealed (S' J)).label n else 0 := by
  have hu : ∀ m, Measurable[Nul (levelLaw c) (Pst c x y S)] fun J => (signedExploration c x y J).revealed (min (up m (cutT S S' J)) (S J)) := fun m => by
    let := Nul (levelLaw c) (Pst c x y S)
    exact meas_at (X := fun r J => (signedExploration c x y J).revealed (min r (S J))) (S := fun J => up m (cutT S S' J)) meas_rev
      ((measurable_up m).comp (meas_cutT hS')) ((up_range m).mono (by rintro _ ⟨J, rfl⟩; exact ⟨_, rfl⟩))
  refine nul_lim (f := fun m J => if S' J < S J then ((signedExploration c x y J).revealed (min (up m (cutT S S' J)) (S J))).label n else 0)
    (fun m => ?_) ?_
  · let := Nul (levelLaw c) (Pst c x y S)
    exact Measurable.ite (stp_lt hS') ((P202.measurable_label_apply n).comp (hu m)) measurable_const
  · filter_upwards [ae_reg h1 hg, h0] with J hR h0
    by_cases h : S' J < S J
    · simp only [h, ite_true]
      have h2 : Tendsto (fun m => min (up m (cutT S S' J)) (S J)) atTop (𝓝[≥] (S' J)) := by
        have e : cutT S S' J = S' J := ite_eq_left h
        rw [e]
        have h3 := up_tendsto (S' J)
        refine h3.congr' ?_
        filter_upwards [(h3.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds h)] with m hm
        exact (min_eq_left hm.le).symm
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [h2.eventually (ev_label hR (c := c) h0 n)] with m hm
      rw [rev_eq hg, rev_eq hg]; exact hm
    · simp only [h, ite_false]; exact tendsto_const_nhds

/-- The trace meets an open set: countably many conditions on the path. -/
theorem hit_iff {f : ℝ≥0 → ℂ} (hf : Continuous f) {U : Set ℂ} (hU : IsOpen U) (t : ℝ≥0) :
    (closure (frontier IGBlueprint.D ∪ f '' Icc 0 t) ∩ U).Nonempty ↔
      (frontier IGBlueprint.D ∩ U).Nonempty ∨ ∃ q : ℚ, f (min (q : ℝ).toNNReal t) ∈ U := by
  rw [closure_inter_open_nonempty_iff hU, union_inter_distrib_right, union_nonempty]
  refine or_congr_right ⟨?_, fun ⟨q, hq⟩ => ⟨_, ⟨_, ⟨zero_le, min_le_right _ _⟩, rfl⟩, hq⟩⟩
  rintro ⟨_, ⟨s, hs, rfl⟩, hsU⟩
  have hc : Continuous fun r : ℝ => f (min r.toNNReal t) := hf.comp (continuous_real_toNNReal.min continuous_const)
  have h1 : f (min (s : ℝ).toNNReal t) ∈ U := by rwa [Real.toNNReal_coe, min_eq_left hs.2]
  obtain ⟨q, h2⟩ := Rat.isDenseEmbedding_coe_real.dense.exists_mem_open (hU.preimage hc) ⟨_, h1⟩
  exact ⟨q, h2⟩

end CriticalFK.P464
