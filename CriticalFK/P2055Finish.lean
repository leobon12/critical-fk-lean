import CriticalFK.P2055Good

/-! P2055, part 11: **`P1553.Finish` of the moved exploration.** -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2055
open CriticalFK.I01
open S11
open K13 (Slice Data Visit Met caller quantum branchOf rim source target)
open P701 (affineSphere)
open P1622 (Explored)
open P1552 (Tour Visits life track side jump piece Visited)
open P1553 (remnant aim height Finish)

variable {z a : ℂ} {t : ℝ} {ha : a ≠ 0} {D D' : Data} {r : Explored} {A : Visits} {n n' : ℕ}

/-- The change of time, up to a moment. -/
theorem tendsto_time (x : ℝ≥0) : Tendsto (fun u : ℝ≥0 => (rate t)⁻¹ * u) (𝓝[<] (rate t * x)) (𝓝[<] x) := by
  have hb := rate_pos t
  have c : Continuous fun u : ℝ≥0 => (rate t)⁻¹ * u := by fun_prop
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := c.tendsto (rate t * x)
    rw [inv_mul_cancel_left₀ hb.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have h : (rate t)⁻¹ * u < (rate t)⁻¹ * (rate t * x) := (mul_lt_mul_iff_right₀ (inv_pos.2 hb)).2 hu
    rwa [inv_mul_cancel_left₀ hb.ne'] at h

theorem life_nn (M : Mate t z ha D.1 D'.1 n n') (R : Runs D.1 n) (j : ℕ) : (life D' n' j).toNNReal = rate t * (life D n j).toNNReal := by
  rw [life_mate M R, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]

/-- **Finish.** -/
theorem finish_seen (h : Able z a r.2) (hd : Function.Injective r.1.1.2.1.1.1.2) (hA : Tour r A) (hF : Finish r A) : Finish (moved t z ha r) (seen t z ha r.2 A) := by
  have hb := rate_pos t
  have hb' : (0 : ℝ) < rate t := hb
  have hm := P2038.tour_met hA.1
  have M : ∀ b, Mate t z ha r.2.1 (moved t z ha r).2.1 (A b).caller (fwd t z ha r.2 (A b).caller) := fun b => fwd_mate (t := t) (ha := ha) h (hm b)
  have R := fun b => h.runs _ (hm b)
  have s0 (b : S12.Address) (j : ℕ) (σ : S07.Side) : side (moved t z ha r).2 (fwd t z ha r.2 (A b).caller) j σ 0 = rate t * side r.2 (A b).caller j σ 0 := by
    have := side_mate (D' := (moved t z ha r).2) (M b) (R b) j σ 0; rwa [mul_zero] at this
  have ri : Continuous (P1991.move z a ha).symm := (P1991.move z a ha).symm.continuous
  have back (x y : Sph) (e : affineSphere z a x = y) : x = (P1991.move z a ha).symm y := by
    rw [← e, ← P1991.move_apply ha]; simp
  refine ⟨fun b => ?_, fun b => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (P1996.core_seen ha hd b).trans_subset ?_
    refine (preimage_mono (hF.whole b)).trans ?_
    exact (remnant_mate (D' := (moved t z ha r).2) (M b) (R b) (A b).goal (A b).start).symm.subset
  · exact (lt_life (D' := (moved t z ha r).2) (M b) (R b) _ _).2 (hF.starts b)
  · intro n' hn j
    obtain ⟨n, ⟨b, rfl⟩, rfl⟩ := visited_seen hn
    rw [life_mate (M b) (R b)]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hF.finite _ ⟨b, rfl⟩ j)
  · intro n' hn j
    obtain ⟨n, ⟨b, rfl⟩, rfl⟩ := visited_seen hn
    rw [life_nn (M b) (R b), back _ _ (aim_mate (D' := (moved t z ha r).2) (M b) j)]
    refine (((ri.tendsto _).comp (hF.arrives _ ⟨b, rfl⟩ j)).comp (tendsto_time _)).congr fun u => ?_
    obtain ⟨u, rfl⟩ := exists_rate t u
    show (P1991.move z a ha).symm (track r.2 _ j ((rate t)⁻¹ * (rate t * u))) = _
    rw [inv_mul_cancel_left₀ hb.ne']
    exact (back _ _ (track_mate (D' := (moved t z ha r).2) (M b) (R b) j u)).symm
  · intro n' hn j i u hu e
    obtain ⟨n, ⟨b, rfl⟩, rfl⟩ := visited_seen hn
    obtain ⟨u, rfl⟩ := exists_rate t u
    have := congrArg (affineSphere z a) e
    rw [track_mate (M b) (R b), aim_mate (M b)] at this
    exact hF.avoids _ ⟨b, rfl⟩ j i u ((lt_life (M b) (R b) _ _).1 hu) this
  · intro n' hn j σ u hu
    obtain ⟨n, ⟨b, rfl⟩, rfl⟩ := visited_seen hn
    obtain ⟨u, rfl⟩ := exists_rate t u
    rw [side_mate (M b) (R b)]
    exact mul_pos hb' (hF.positive _ ⟨b, rfl⟩ j σ u ((lt_life (M b) (R b) _ _).1 hu))
  · intro n' hn j σ
    obtain ⟨n, ⟨b, rfl⟩, rfl⟩ := visited_seen hn
    rw [life_nn (M b) (R b)]
    have k := ((hF.zero _ ⟨b, rfl⟩ j σ).comp (tendsto_time (t := t) _)).const_mul (rate t : ℝ)
    rw [mul_zero] at k
    refine k.congr fun u => ?_
    obtain ⟨u, rfl⟩ := exists_rate t u
    show (rate t : ℝ) * side r.2 _ j σ ((rate t)⁻¹ * (rate t * u)) = _
    rw [inv_mul_cancel_left₀ hb.ne']
    exact (side_mate (D' := (moved t z ha r).2) (M b) (R b) j σ u).symm
  · intro n' hn j σ u h0 hu hj
    obtain ⟨n, ⟨b, rfl⟩, rfl⟩ := visited_seen hn
    obtain ⟨u, rfl⟩ := exists_rate t u
    rw [piece_mate (M b) (R b), ← pre_closure ha, mem_preimage, track_mate (M b) (R b)]
    exact hF.pinch _ ⟨b, rfl⟩ j σ u ((mul_pos_iff_of_pos_left hb).1 h0) ((lt_life (M b) (R b) _ _).1 hu) ((jump_ne (M b) (R b) _ _ _).1 hj)
  · intro n' hn j u hu
    obtain ⟨n, ⟨b, rfl⟩, rfl⟩ := visited_seen hn
    obtain ⟨u, rfl⟩ := exists_rate t u
    rw [remnant_mate (M b) (R b), ← P1991.move_coe ha, Homeomorph.isPreconnected_preimage]
    exact hF.joined _ ⟨b, rfl⟩ j u ((lt_life (M b) (R b) _ _).1 hu)
  · intro n' hn j u x hux hx
    obtain ⟨n, ⟨b, rfl⟩, rfl⟩ := visited_seen hn
    obtain ⟨u, rfl⟩ := exists_rate t u
    obtain ⟨x, rfl⟩ := exists_rate t x
    rw [remnant_mate (M b) (R b), mem_preimage, track_mate (M b) (R b)]
    exact hF.around _ ⟨b, rfl⟩ j u x ((mul_le_mul_iff_right₀ hb).1 hux) ((lt_life (M b) (R b) _ _).1 hx)
  · intro n' hn j σ i u hu hx
    obtain ⟨n, ⟨b, rfl⟩, rfl⟩ := visited_seen hn
    obtain ⟨u, rfl⟩ := exists_rate t u
    rw [height_mate (M b), inf_Iic (side_mate (M b) (R b) j σ), mul_lt_rate]
    refine hF.below _ ⟨b, rfl⟩ j σ i u ((lt_life (M b) (R b) _ _).1 hu) fun x k => ?_
    have := hx (rate t * x) ((mul_le_mul_iff_right₀ hb).2 k)
    rwa [height_mate (M b), side_mate (M b) (R b), mul_lt_rate] at this
  · intro n' hn j i h1 h2
    obtain ⟨n, ⟨b, rfl⟩, rfl⟩ := visited_seen hn
    rw [height_mate (M b), s0, mul_lt_rate] at h1 h2
    rw [height_mate (M b), height_mate (M b), (hF.apart _ ⟨b, rfl⟩ j i h1 h2).1, (hF.apart _ ⟨b, rfl⟩ j i h1 h2).2, mul_zero]
    exact ⟨rfl, rfl⟩

end CriticalFK.P2055
#print axioms CriticalFK.P2055.finish_seen
