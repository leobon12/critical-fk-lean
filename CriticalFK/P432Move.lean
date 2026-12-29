import CriticalFK.P432Nest

/-! P432, part 2 (geometry): the pieces of `W` go under `Φ` to the pieces of `c` on the same side; times, marks and charts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1 MoT.S13G
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {W c : Curve} {s : Side} {p q : Piece} {Φ : SphereMap} {t' : ℝ} {θ : ℝ → ℝ}

/-- `Φ` maps the half-plane onto a component of the half-plane without `c[0,t']`, and the chord `W` onto the rest of `c`. The time `t'` is a contact
of `c` with the right ray. -/
structure Nest (Φ : SphereMap) (W c : Curve) (t' : ℝ) (θ : ℝ → ℝ) : Prop where
  gW : Good W
  gc : Good c
  t0 : 0 < t'
  t1 : t' < 1
  comp : IsComp (half \ (c.run '' Icc 0 t')) (Φ '' half)
  chart : ChordChart Φ (Φ '' half) (Φ (pt 0)) (Φ pole)
  inj : InjOn Φ (closure half)
  mono : StrictMonoOn θ (Icc 0 1)
  zero : θ 0 = t'
  one : θ 1 = 1
  surj : SurjOn θ (Icc 0 1) (Icc t' 1)
  run : ∀ t ∈ Icc (0 : ℝ) 1, Φ (W.run t) = c.run (θ t)
  con : ∀ s : Side, ∀ t ∈ Ioc (0 : ℝ) 1, c.run (θ t) ∈ shore s ↔ W.run t ∈ shore s
  right : c.run t' ∈ shore .right
  left : c.run t' ∉ shore .left
  far : ∀ s : Side, ∃ R : ℝ, 0 ≤ R ∧ (∀ x > R, Φ (realPt (s.sign * x)) ∈ s.physicalRay ∧ Φ (realPt (s.sign * x)) ∉ c.run '' Ico 0 t') ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x > 0, W.run t = realPt (s.sign * x) → R < x

theorem run_closed (hW : Good W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : W.run t ∈ closure half := hW.2.2.2 ⟨t, ht, rfl⟩

/-- Where the points of the closed half-plane go under the chart of a piece. -/
theorem bdry (hW : Good W) (hp : Pc W s p) {y : Sph} (hy : y ∈ closure half) :
    (y ∈ half ∧ p.F y ∈ p.U) ∨ (∃ t ∈ Icc (0 : ℝ) 1, p.F y = W.run t ∧ p.F y ∈ shore s) ∨ (p.F y ∈ s.physicalRay ∧ p.F y ∉ W.trace) ∨
      ∃ t ∈ Ioo (p.a s.opp) (p.b s.opp), p.F y = W.run t := by
  by_cases hh : y ∈ half
  · exact Or.inl ⟨hh, (hp.2 .left).1.1.1.2.2.1.mapsTo hh⟩
  right
  have sg : ∀ s : Side, s.sign * s.sign = 1 := fun s => by cases s <;> simp [Side.sign]
  rcases Lib.N5_3Fin.closed_half_cases hy with rfl | ⟨w, hw, rfl⟩
  · refine Or.inl ⟨_, time_b hp s.opp, (inn hp).1.2.2, ?_⟩
    rw [(out hp).1.2.2]; exact ray_mem_shore s (time_b hp s)
  have h0 : w.im = 0 := le_antisymm (not_lt.1 fun h1 => hh ⟨w, h1, rfl⟩) hw
  have e : pt w = realPt w.re := congrArg pt (Complex.ext rfl (by simpa using h0))
  rw [e]
  rcases eq_or_ne w.re 0 with h | h
  · rw [h, real_zero]
    refine Or.inl ⟨_, time_a hp s.opp, (inn hp).1.2.1, ?_⟩
    rw [(out hp).1.2.1]; exact ray_mem_shore s (time_a hp s)
  have key : 0 < s.sign * w.re ∨ 0 < s.opp.sign * w.re := by
    rcases lt_or_gt_of_ne h with h | h <;> cases s <;> simp [Side.sign, Side.opp, h]
  rcases key with h | h
  · refine Or.inr (Or.inl ?_)
    have h2 := (out hp).2.2.2.2.2.2.2 _ h
    rw [← mul_assoc, sg, one_mul] at h2
    have h3 : p.u s (s.sign * w.re) ∈ Ioo (p.a s) (p.b s) := (out hp).2.2.2.2.2.2.1 ▸ mem_image_of_mem _ h
    have h4 : p.u s (s.sign * w.re) ∈ Ioo (0 : ℝ) 1 := ⟨(times hp s).1.trans_lt h3.1, h3.2.trans_le (times hp s).2.2⟩
    rw [h2]
    exact ⟨ray_open s ▸ mem_image_of_mem _ h4, (ray_iff hW (Ioo_subset_Icc_self h4)).2 ⟨p, hp, h3⟩⟩
  · refine Or.inr (Or.inr ?_)
    have h2 := (inn hp).2.2.2.2.2.2.2 _ h
    rw [← mul_assoc, sg, one_mul] at h2
    exact ⟨_, (inn hp).2.2.2.2.2.2.1 ▸ mem_image_of_mem _ h, h2⟩

/-- The closed domain is the image of the closed half-plane. -/
theorem closure_image {F : SphereMap} {U : Region} {x y : Sph} (h : ChordChart F U x y) : closure U ⊆ F '' closure half := by
  have h1 : IsCompact (F '' closure half) := isClosed_closure.isCompact.image_of_continuousOn h.1.2
  refine closure_minimal ?_ h1.isClosed
  rw [← h.1.1.2.2.1.image_eq]; exact image_mono subset_closure

theorem ray_disj {s s' : Side} {z : Sph} (h : z ∈ s.physicalRay) (h' : z ∈ s'.physicalRay) : s = s' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, e⟩ := h'
  rw [real_inj e] at hy
  have hx : 0 < s.sign * x := hx
  have hy : 0 < s'.sign * x := hy
  cases s <;> cases s' <;> simp [Side.sign] at hx hy ⊢ <;> linarith

theorem ray_shore {z : Sph} (h : z ∈ s.physicalRay) : z ∈ shore s := by
  rw [← ray_open] at h
  obtain ⟨v, hv, rfl⟩ := h
  exact ray_mem_shore s (Ioo_subset_Icc_self hv)

theorem pole_not_half : pole ∉ half := pole_notMem_half

namespace Nest
variable (N : Nest Φ W c t' θ)
include N

theorem sub : Φ '' half ⊆ half := by
  obtain ⟨z, -, e⟩ := N.comp
  rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem dom_pole : pole ∉ Φ '' half := fun h => pole_not_half (N.sub h)

theorem mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : θ t ∈ Icc t' 1 := by
  constructor
  · rw [← N.zero]; exact N.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1
  · rw [← N.one]; exact N.mono.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2

theorem mem1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : θ t ∈ Icc (0 : ℝ) 1 := ⟨N.t0.le.trans (N.mem ht).1, (N.mem ht).2⟩

/-- A point which goes to the late part of `c` is on `W`. -/
theorem hit {z : Sph} (hz : z ∈ closure half) {u : ℝ} (hu : u ∈ Icc t' 1) (h : Φ z = c.run u) : z ∈ W.trace := by
  obtain ⟨t, ht, rfl⟩ := N.surj hu
  rw [← N.run t ht] at h
  exact N.inj hz (run_closed N.gW ht) h ▸ ⟨t, ht, rfl⟩

theorem mem_iff {z : Sph} (hz : z ∈ half) : Φ z ∈ c.trace ↔ z ∈ W.trace := by
  constructor
  · rintro ⟨u, hu, e⟩
    refine N.hit (subset_closure hz) (u := u) ⟨not_lt.1 fun h => ?_, hu.2⟩ e.symm
    obtain ⟨w, -, e'⟩ := N.comp
    have h1 : Φ z ∈ Φ '' half := mem_image_of_mem _ hz
    rw [e'] at h1
    exact (connectedComponentIn_subset _ _ h1).2 ⟨u, ⟨hu.1, h.le⟩, e⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨θ t, N.mem1 ht, (N.run t ht).symm⟩

/-- Components go to components. -/
theorem comp_image {U : Region} (hU : IsComp (half \ W.trace) U) : IsComp (half \ c.trace) (Φ '' U) := by
  obtain ⟨z, hz, rfl⟩ := hU
  obtain ⟨g, g1, g2, g3, g4⟩ := S16C3A.chart_back N.chart N.dom_pole
  have hzc : Φ z ∈ half \ c.trace := ⟨N.sub (mem_image_of_mem _ hz.1), fun h => hz.2 ((N.mem_iff hz.1).1 h)⟩
  refine ⟨Φ z, hzc, ?_⟩
  have e1 : Φ '' connectedComponentIn (half \ W.trace) z = connectedComponentIn (Φ '' half \ c.trace) (Φ z) := by
    refine S28C3.comp_move (g := g) (N.chart.1.1.2.2.2.1.mono sdiff_subset) (g1.mono sdiff_subset) (fun v hv => ⟨mem_image_of_mem _ hv.1, fun h =>
      hv.2 ((N.mem_iff hv.1).1 h)⟩) (fun v hv => ⟨g2 hv.1, fun h => hv.2 ?_⟩) (fun v hv => g3 v hv.1) (fun v hv => g4 v hv.1) hz
    have := (N.mem_iff (g2 hv.1)).2 h
    rwa [g4 v hv.1] at this
  rw [e1]
  refine Subset.antisymm (connectedComponentIn_mono _ fun v hv => ⟨N.sub hv.1, hv.2⟩) ?_
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hzc) fun v hv => ?_
  refine ⟨?_, (connectedComponentIn_subset _ _ hv).2⟩
  obtain ⟨w, -, e'⟩ := N.comp
  have h1 : Φ z ∈ Φ '' half := mem_image_of_mem _ hz.1
  have hsub : half \ c.trace ⊆ half \ (c.run '' Icc 0 t') := by
    rintro u ⟨hu, hu'⟩
    refine ⟨hu, ?_⟩
    rintro ⟨r, hr, rfl⟩
    exact hu' ⟨r, ⟨hr.1, hr.2.trans N.t1.le⟩, rfl⟩
  rw [e'] at h1 ⊢
  rw [connectedComponentIn_eq h1]
  exact connectedComponentIn_mono _ hsub hv

theorem chart_q (hq : Pc W s q) : ChordChart (Φ ∘ q.F) (Φ '' q.U) (Φ (q.F (pt 0))) (Φ (q.F pole)) := by
  have h := S16C3A.chart_comp N.chart N.dom_pole (hq.2 .left).1 ((piece_sub hq).trans sdiff_subset)
  rwa [← (hq.2 .left).1.2.1, ← (hq.2 .left).1.2.2] at h

omit N in
theorem closed_q (hq : Pc W s q) {z : Sph} (hz : z ∈ closure half) : q.F z ∈ closure half :=
  closure_mono ((piece_sub hq).trans sdiff_subset) (closure_chart (hq.2 .left).1 hz)

theorem inj_q (hq : Pc W s q) : InjOn (Φ ∘ q.F) (closure half) :=
  N.inj.comp (piece_inj N.gW hq) fun _ hz => closed_q hq hz

/-- The outer bank of a piece has a point which `Φ` sends to the same ray, off `c`. -/
theorem outer_point (hq : Pc W s q) : ∃ z ∈ closure half, z ∉ half ∧ Φ (q.F z) ∈ s.physicalRay ∧ Φ (q.F z) ∉ c.trace := by
  obtain ⟨R, hR, h1, h2⟩ := N.far s
  set O : Set Sph := ((fun x : ℝ => realPt x) '' Icc (-R) R)ᶜ with hO
  have hOo : IsOpen O := ((isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed).isOpen_compl
  have hb := times hq s.opp
  have hbO : q.F pole ∈ O := by
    rintro ⟨x, hx, e⟩
    have e1 : W.run (q.b s.opp) = realPt x := (inn hq).1.2.2.symm.trans e.symm
    have hs : W.run (q.b s.opp) ∈ shore s := by rw [(marks hq).2]; exact ray_mem_shore s (time_b hq s)
    rcases shore_cases hs with h | ⟨a, ha, h⟩
    · exact real_ne_pole x (e1.symm.trans h)
    have ex : x = a := real_inj (e1.symm.trans h)
    have sg : s.sign * (s.sign * a) = a := by rw [← mul_assoc, show s.sign * s.sign = 1 by cases s <;> simp [Side.sign], one_mul]
    rcases ha.eq_or_lt with h0 | h0
    · have ha0 : a = 0 := by rw [← sg, ← h0, mul_zero]
      have : W.run (q.b s.opp) = W.run 0 := by rw [h, ha0, real_zero]; exact N.gW.2.1.symm
      have := N.gW.1 (time_b hq s.opp) ⟨le_rfl, zero_le_one⟩ this
      linarith
    · have := h2 _ ⟨by linarith, hb.2.2⟩ (s.sign * a) h0 (by rw [sg]; exact h)
      have hx' : |x| ≤ R := abs_le.2 hx
      rw [ex, ← sg, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul, abs_of_pos h0] at hx'
      linarith
  have ht : Tendsto (fun t : ℝ => q.F (realPt (s.sign * t))) atTop (𝓝 (q.F pole)) := by
    refine ((hq.2 .left).1.1.2 _ pole_closed).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => real_closed _⟩)
    cases s
    · have h3 : Tendsto (fun t : ℝ => ((Side.left.sign * t : ℝ) : ℂ)) atTop (cocompact ℂ) := by
        have k : Tendsto (fun t : ℝ => Side.left.sign * t) atTop atBot := by
          simpa [Side.sign] using tendsto_neg_atTop_atBot (G := ℝ)
        exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.comp (k.mono_right atBot_le_cocompact)
      rw [← Filter.coclosedCompact_eq_cocompact] at h3
      exact OnePoint.tendsto_coe_infty.comp h3
    · simpa [Side.sign] using tendsto_real_pole
  obtain ⟨t, htO, ht0⟩ := ((ht.eventually (hOo.mem_nhds hbO)).and (eventually_gt_atTop (0 : ℝ))).exists
  have e2 := (out hq).2.2.2.2.2.2.2 t ht0
  have h3 : q.u s t ∈ Ioo (q.a s) (q.b s) := (out hq).2.2.2.2.2.2.1 ▸ mem_image_of_mem _ (show t ∈ Ioi (0 : ℝ) from ht0)
  have h4 : q.u s t ∈ Ioo (0 : ℝ) 1 := ⟨(times hq s).1.trans_lt h3.1, h3.2.trans_le (times hq s).2.2⟩
  have h5 : (rayCurve s).run (q.u s t) ∈ s.physicalRay := ray_open s ▸ mem_image_of_mem _ h4
  have h6 := (ray_iff N.gW (Ioo_subset_Icc_self h4)).2 ⟨q, hq, h3⟩
  rw [← e2] at h5 h6
  refine ⟨realPt (s.sign * t), real_closed _, real_not_half _, ?_⟩
  have h5' := h5
  obtain ⟨y, hy, ey⟩ := h5
  have hy : 0 < s.sign * y := hy
  have sg : s.sign * (s.sign * y) = y := by rw [← mul_assoc, show s.sign * s.sign = 1 by cases s <;> simp [Side.sign], one_mul]
  have hyR : R < s.sign * y := by
    by_contra hn
    refine htO ⟨y, abs_le.1 ?_, ey⟩
    rw [← sg, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul, abs_of_pos hy]; exact not_lt.1 hn
  obtain ⟨k1, k2⟩ := h1 _ hyR
  rw [sg] at k1 k2
  have ey : realPt y = q.F (realPt (s.sign * t)) := ey
  rw [ey] at k1 k2
  refine ⟨k1, ?_⟩
  rintro ⟨u, hu, e⟩
  rcases lt_or_ge u t' with h | h
  · exact k2 ⟨u, ⟨hu.1, h⟩, e⟩
  · exact h6 (N.hit (closed_q hq (real_closed _)) ⟨h, hu.2⟩ e.symm)

/-- **A piece of `W` goes to a piece of `c` on the same side**, and its times go into the times of that piece. -/
theorem piece (hq : Pc W s q) : ∃ p, Pc c s p ∧ p.U = Φ '' q.U ∧
    ∀ t ∈ Ioo (q.a s.opp) (q.b s.opp), θ t ∈ Ioo (p.a s.opp) (p.b s.opp) := by
  obtain ⟨s', ⟨p, hp, hU⟩, -⟩ := comp_side N.gc (N.comp_image (piece_comp hq))
  have G := N.chart_q hq
  have sub : closure p.U ⊆ p.F '' closure half := closure_image (hp.2 .left).1
  have cl : ∀ z ∈ closure half, Φ (q.F z) ∈ closure p.U := fun z hz => by rw [hU]; exact closure_chart G hz
  obtain ⟨z, hz, -, z1, z2⟩ := N.outer_point hq
  have hs : s' = s := by
    obtain ⟨y, hy, e⟩ := sub (cl z hz)
    rw [← e] at z1 z2
    rcases bdry N.gc hp hy with ⟨-, h⟩ | ⟨t, ht, h, -⟩ | ⟨h, -⟩ | ⟨t, ht, h⟩
    · obtain ⟨x, -, ex⟩ := z1
      exact absurd (((piece_sub hp) h).1) (ex ▸ real_not_half x)
    · exact absurd ⟨t, ht, h.symm⟩ z2
    · exact ray_disj h z1
    · exact absurd ⟨t, ⟨(time_a hp s'.opp).1.trans ht.1.le, ht.2.le.trans (time_b hp s'.opp).2⟩, h.symm⟩ z2
  subst hs
  refine ⟨p, hp, hU, fun t ht => ?_⟩
  have ht0 : t ∈ Ioc (0 : ℝ) 1 := ⟨(times hq _).1.trans_lt ht.1, ht.2.le.trans (times hq _).2.2⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.1.le, ht0.2⟩
  have hns : c.run (θ t) ∉ shore s' := fun h => gap N.gW hq ht ((N.con s' t ht0).1 h)
  obtain ⟨x, hx, ex⟩ : t ∈ q.u s'.opp '' Ioi 0 := (inn hq).2.2.2.2.2.2.1 ▸ ht
  have e1 : Φ (q.F (realPt (s'.opp.sign * x))) = c.run (θ t) := by
    rw [(inn hq).2.2.2.2.2.2.2 x hx, ex]; exact N.run t htI
  obtain ⟨y, hy, e⟩ := sub (cl _ (real_closed (s'.opp.sign * x)))
  rw [e1] at e
  have hct : c.run (θ t) ∈ c.trace := ⟨_, N.mem1 htI, rfl⟩
  rcases bdry N.gc hp hy with ⟨-, h⟩ | ⟨r, -, -, h⟩ | ⟨-, h⟩ | ⟨r, hr, h⟩
  · exact absurd hct (e ▸ (piece_sub hp h).2)
  · exact absurd (e ▸ h) hns
  · exact absurd hct (e ▸ h)
  · have : θ t = r := N.gc.1 (N.mem1 htI) ⟨(time_a hp s'.opp).1.trans hr.1.le, hr.2.le.trans (time_b hp s'.opp).2⟩ (e.symm.trans h)
    rwa [this]

end Nest
end CriticalFK.P432
