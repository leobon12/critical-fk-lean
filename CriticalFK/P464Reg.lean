import CriticalFK.S44Bridge
import CriticalFK.P212Stay
import CriticalFK.P212Tame

/-! P464, part 1: what the local set at a stopping time uses about ONE sample of the exploration (`Reg`), read in the disk. It holds for each
tour (`reg_tour`) and for the empty geometry (`reg_empty`); so it holds almost surely, whether or not `crit` exists. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P464
open S05 S44
open P112 (Marks)

/-- One sample of the exploration, in the disk. -/
structure Reg (d : MarkedD) (g : Geometry) : Prop where
  cont : Continuous (parentTrace d g)
  mem : ∀ t, parentTrace d g t ∈ Metric.closedBall (0 : ℂ) 1
  room : ∀ t, (IGBlueprint.D \ parentTrace d g '' Icc 0 t).Nonempty
  /-- off the ends of an excursion the gap is not zero -/
  gap : ∀ j a b, g.excursion j = some (a, b) → a < b ∧ ∀ t ∈ Ioo a b, ¬ ZeroGap g t
  /-- the loop determines its times -/
  one : ∀ j a b j' a' b', g.excursion j = some (a, b) → g.excursion j' = some (a', b') →
    parentTrace d g '' Icc a b = parentTrace d g '' Icc a' b' → a = a' ∧ b = b'
  /-- a region which is enclosed by a loop is not visited later -/
  away : ∀ j a b, g.excursion j = some (a, b) → ∀ s, b ≤ s → ∀ U,
    IsComp (IGBlueprint.D \ parentTrace d g '' Icc 0 s) U →
    frontier U = parentTrace d g '' Icc a b → ∀ t, b ≤ t → parentTrace d g t ∉ U

theorem reg_empty {d : MarkedD} (hd : Marks d) : Reg d emptyGeometry := by
  have ht : P103.Tame emptyGeometry := ⟨continuous_const, fun _ => le_rfl⟩
  refine ⟨P103.parentTrace_continuous d ht, P212.parentTrace_mem hd.1 hd.2.1 hd.2.2 ht, fun t => ?_, ?_, ?_, ?_⟩
  · exact P112.comp_ne (P112.target_spec hd ht t).1 |>.mono (P112.comp_sub (P112.target_spec hd ht t).1)
  · intro j a b h; exact absurd h (by simp [emptyGeometry])
  · intro j a b _ _ _ h; exact absurd h (by simp [emptyGeometry])
  · intro j a b h; exact absurd h (by simp [emptyGeometry])

/-- The trace always finds new points. -/
theorem grows {g : Geometry} (hg : P106.Gen g) {s t : ℝ≥0} (h : s < t) : ¬ g.full '' Icc 0 t ⊆ g.full '' Icc 0 s := by
  intro hs
  have e : g.full '' Icc 0 t = g.full '' Icc 0 s := hs.antisymm (image_mono (Icc_subset_Icc_right h.le))
  obtain ⟨z, hz, -⟩ := P106.dom_comp hg t
  have h1 := P114.dom_component hg t hz
  have h2 := P114.dom_component hg s (P212.hull_mono g h.le hz)
  rw [e] at h1
  exact P212.dom_ne hg h (h2.symm.trans h1)

theorem one_aux {g : Geometry} (hg : P106.Gen g) {a b a' b' : ℝ≥0} (h1 : a < b) (h2 : a' < b')
    (c1 : g.full a = g.full b) (c2 : g.full a' = g.full b') (i1 : InjOn g.full (Ico a b))
    (e : g.full '' Icc a b = g.full '' Icc a' b') (hl : a ≤ a') : a = a' ∧ b = b' := by
  rcases lt_or_ge b b' with hb | hb
  · exfalso
    refine grows hg (max_lt hb h2) ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt u (max b a') with k | k
    · exact ⟨u, ⟨hu.1, k⟩, rfl⟩
    · have : g.full u ∈ g.full '' Icc a b := by rw [e]; exact ⟨u, ⟨(le_max_right _ _).trans k.le, hu.2⟩, rfl⟩
      obtain ⟨v, hv, h⟩ := this
      exact ⟨v, ⟨zero_le, hv.2.trans (le_max_left _ _)⟩, h⟩
  · rcases hl.eq_or_lt with rfl | hl
    · refine ⟨rfl, ?_⟩
      by_contra hn
      have hb' : b' < b := lt_of_le_of_ne hb (Ne.symm hn)
      exact h2.ne (i1 ⟨le_rfl, h1⟩ ⟨h2.le, hb'⟩ c2)
    · exfalso
      rcases hb.eq_or_lt with rfl | hb
      · exact hl.ne (i1 ⟨le_rfl, h1⟩ ⟨hl.le, h2⟩ (c1.trans c2.symm))
      · exact h2.ne (i1 ⟨hl.le, h2.trans hb⟩ ⟨hl.le.trans h2.le, hb⟩ c2)

theorem reg_tour {d : MarkedD} (hd : Marks d) {h : HField} {g : Geometry} (H : IsTour h g) : Reg d g := by
  have hg : P106.Gen g := H.fine.gen
  have ht := hg.tame
  refine ⟨P103.parentTrace_continuous d ht, P212.parentTrace_mem hd.1 hd.2.1 hd.2.2 ht, fun t => ?_, ?_, ?_, ?_⟩
  · exact P112.comp_ne (P112.target_spec hd ht t).1 |>.mono (P112.comp_sub (P112.target_spec hd ht t).1)
  · intro j a b hj
    obtain ⟨n, -, hn⟩ := H.tours j a b hj
    exact ⟨hn.lt, fun t k h0 => (H.zeroGap_iff t).1 h0 ⟨j, a, b, hj, k⟩⟩
  · intro j a b j' a' b' hj hj' e
    obtain ⟨n, -, hn⟩ := H.tours j a b hj
    obtain ⟨n', -, hn'⟩ := H.tours j' a' b' hj'
    have key : ∀ S : Set ℝ≥0, parentTrace d g '' S = P114.Ma d '' (g.full '' S) := fun S => by
      rw [image_image]; exact image_congr fun t _ => P114.ma_trace hd ht t
    rw [key, key] at e
    have hsub : ∀ S : Set ℝ≥0, g.full '' S ⊆ {z | 0 ≤ z.im} := fun S => by rintro _ ⟨t, -, rfl⟩; exact ht.2 t
    have e := ((P114.ma_inj hd).image_eq_image_iff (hsub _) (hsub _)).1 e
    rcases le_total a a' with l | l
    · exact one_aux hg hn.lt hn'.lt hn.closed hn'.closed hn.once e l
    · obtain ⟨k1, k2⟩ := one_aux hg hn'.lt hn.lt hn'.closed hn.closed hn'.once e.symm l
      exact ⟨k1.symm, k2.symm⟩
  · intro j a b hj s hs U hU hf t hbt
    have hc := P103.parentTrace_continuous d ht
    have hK : ∀ r : ℝ≥0, IsClosed (parentTrace d g '' Icc 0 r) := fun r => (isCompact_Icc.image hc).isClosed
    have ho := P112.comp_open (hK s) hU
    have hsub := P112.comp_sub hU
    -- `U` is a component at the time `b` too
    refine P212.no_return hd hg hbt ho (disjoint_left.2 fun z hz hzT => ?_)
    have hT := (P112.target_spec hd ht b)
    -- the target component is connected, it does not meet the frontier of `U`, and it meets `U`
    have h1 : targetComponent d g b ⊆ U := by
      have hcon := P112.comp_conn hT.1
      refine hcon.subset_of_closure_inter_subset ho ⟨z, hzT, hz⟩ fun w hw => ?_
      by_contra hwU
      have : w ∈ frontier U := ⟨hw.1, by rwa [ho.interior_eq]⟩
      rw [hf] at this
      obtain ⟨u, hu, rfl⟩ := this
      exact (P112.comp_sub hT.1 hw.2).2 ⟨u, ⟨zero_le, hu.2⟩, rfl⟩
    -- so the target is on the frontier of `U`
    obtain ⟨ε, hε, hr⟩ := hT.2
    have h2 : d.2 ∈ closure U := by
      have h3 : Tendsto (fun r : ℝ => (r : ℂ) * d.2) (𝓝[<] 1) (𝓝 d.2) := by
        have : Tendsto (fun r : ℝ => (r : ℂ) * d.2) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * d.2)) :=
          (Continuous.tendsto (by fun_prop) 1)
        rw [Complex.ofReal_one, one_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h3 ?_
      have : Ioo (max 0 (1 - ε)) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (max_lt one_pos (by linarith))
      filter_upwards [this] with r hr' using h1 (hr r hr')
    have h4 : d.2 ∈ frontier U := by
      refine ⟨h2, ?_⟩
      rw [ho.interior_eq]
      intro h5
      have h6 := (hsub h5).1
      have h7 : ‖d.2‖ = 1 := hd.2.1
      rw [IGBlueprint.D, Metric.mem_ball, dist_zero_right, h7] at h6
      exact lt_irrefl _ h6
    rw [hf] at h4
    obtain ⟨u, -, hu⟩ := h4
    exact P112.trace_ne hd ht u hu

end CriticalFK.P464
