import CriticalFK.P2141
import CriticalFK.P2142Row
import CriticalFK.P2142Cells
import CriticalFK.P1772

/-! P2142: what is used at almost every sample: sizes which fit the table (`sized_ae`), the sequence of maps with its limit cut (`Setting`, `setting_ae`),
and the places of the callers below the entry (`places_near`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2142
open I01 P1856 P2046 P2141
open P1295 (nodePerim)
open P1159 (seqData limitOf Placement)

/-- Sizes fit the table for large sizes; the proof is the one in `P2141.Gap4_of`. -/
theorem sized_ae (hB : Base) (C : Case) (e : ℕ) (h : Table) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Shown h (Case.look C e s) →
    ∀ᶠ j in atTop, ∀ d, entryOf (C.scene j s) e = some d → Sized (C.scene j s).real.sample.2.1 h d := by
  filter_upwards [born_ae hB C e, size_ae hB C e, fit_ae C, bit_ae hB C] with s hborn hsize hfit hbit hS
  have hP := scale_atTop C
  -- sizes of the listed callers
  have hpos : ∀ᶠ j in atTop, ∀ r ∈ h, 0 < size C e s j r.1 := by
    refine (Filter.eventually_all_finite h.finite_toSet).2 fun r hr => ?_
    filter_upwards [(hsize r.1).eventually_const_lt (hS.nodes r hr), hP.eventually_gt_atTop 0] with j h1 h2
    simpa using (lt_div_iff₀ h2).1 h1
  have split : ∀ {Q : ℕ → Row → S12.Address → ℕ → Prop}, (∀ r ∈ h, ∀ a i, r.1 = a ++ [i] → ∀ᶠ j in atTop, Q j r a i) →
      ∀ᶠ j in atTop, ∀ r ∈ h, ∀ a i, r.1 = a ++ [i] → Q j r a i := fun {Q} hQ => by
    refine (Filter.eventually_all_finite h.finite_toSet).2 fun r hr => ?_
    rcases List.eq_nil_or_concat r.1 with h0 | ⟨a, i, h0⟩
    · exact .of_forall fun j a i h1 => by rw [h0] at h1; simp at h1
    · rw [List.concat_eq_append] at h0
      filter_upwards [hQ r hr a i h0] with j hj a' i' h1
      obtain ⟨rfl, h2⟩ := List.append_inj' (h0.symm.trans h1) rfl
      cases h2
      exact hj
  have hb := split (Q := fun j _ a i => ∀ d ca, entryOf (C.scene j s) e = some d → descendCaller (C.scene j s).real.sample.2.1 d a = some ca →
    Born (C.scene j s).real.sample.2.1 ca i) fun r _ a i _ => hborn a i
  have hw := split (Q := fun j r a i => (r.2.1.1 : ℝ) * size C e s j a < size C e s j (a ++ [i]) ∧ size C e s j (a ++ [i]) < r.2.1.2 * size C e s j a ∧
      ∀ k ≤ i + 1, k ≠ i → size C e s j (a ++ [k]) < r.2.1.1 * size C e s j a ∨ (r.2.1.2 : ℝ) * size C e s j a < size C e s j (a ++ [k])) fun r hr a i h0 => by
    obtain ⟨a', ⟨p, q⟩, Bs⟩ := r
    dsimp only at h0
    subst h0
    obtain ⟨-, hwin⟩ := hS.window a i p q Bs hr
    have low : ∀ {u : ℚ} {A A' : S12.Address}, (u : ℝ) * nodePerim ((Case.look C e s).2.1 A) < nodePerim ((Case.look C e s).2.1 A') →
        ∀ᶠ j in atTop, (u : ℝ) * size C e s j A < size C e s j A' := fun {u A A'} h1 => by
      filter_upwards [((hsize A).const_mul (u : ℝ)).eventually_lt (hsize A') h1, hP.eventually_gt_atTop 0] with j h2 h3
      rw [← mul_div_assoc] at h2
      exact (div_lt_div_iff_of_pos_right h3).1 h2
    have high : ∀ {u : ℚ} {A A' : S12.Address}, nodePerim ((Case.look C e s).2.1 A') < (u : ℝ) * nodePerim ((Case.look C e s).2.1 A) →
        ∀ᶠ j in atTop, size C e s j A' < (u : ℝ) * size C e s j A := fun {u A A'} h1 => by
      filter_upwards [(hsize A').eventually_lt ((hsize A).const_mul (u : ℝ)) h1, hP.eventually_gt_atTop 0] with j h2 h3
      rw [← mul_div_assoc] at h2
      exact (div_lt_div_iff_of_pos_right h3).1 h2
    have hi := hwin i
    rw [ite_eq_left rfl] at hi
    refine (low hi.1).and ((high hi.2).and ((Filter.eventually_all_finite (finite_Iic (i + 1))).2 fun k _ => ?_))
    by_cases hk : k = i
    · exact .of_forall fun j h1 => absurd hk h1
    have h1 := hwin k
    rw [ite_eq_right hk] at h1
    rcases h1 with h1 | h1
    · exact (high h1).mono fun j hj _ => .inl hj
    · exact (low h1).mono fun j hj _ => .inr hj
  filter_upwards [hpos, hb, hw, hfit] with j j1 j2 j3 j4 d hd
  have hg := (disk_of_entry (hbit j) j4.2 hd).1
  simp only [size_entry hd] at j1 j3
  have H : Sized (C.scene j s).real.sample.2.1 h d := by
    refine ⟨exact_of_good hg.2, j1, fun a i hi c hc => ?_, fun a i p q Bs hr => ?_⟩
    · obtain ⟨w, Bs, hr⟩ := hi
      exact j2 _ hr a i rfl d c hd hc
    · exact ⟨(hS.window a i p q Bs hr).1, j3 _ hr a i rfl⟩
  exact H

/-- The late maps of a sample: a line and a run with the limit cut. -/
structure Setting (C : Case) (s : C.Ω × MosaicMarks) (N : ℕ) : Prop where
  line : P1471.Line C.c (fun j => C.x.primary.scale (j + N)) (fun j => C.x.primary.finite (j + N) s.1) (C.x.primary.limit s.1).tree
    (fun j => C.x.primary.placement s.1 (j + N)) s.2
  run : P560.Run C.c (fun j => C.x.primary.scale (j + N)) (fun j => C.x.primary.finite (j + N) s.1) (fun _ => s.2) (C.x.primary.limit s.1).tree (C.L.cut C.c s)
  proper : P1694.Proper (C.x.primary.limit s.1).tree
  route : ∀ a v, (C.x.primary.limit s.1).tree a = .inr v → P1772.Route (P1153.path v) (P1153.life v)
  fine : P1587.Fine (seqData (fun j => C.x.primary.scale (j + N)) (fun j => C.x.primary.finite (j + N) s.1) (C.x.primary.limit s.1).tree
    (fun j => C.x.primary.placement s.1 (j + N))) ()

theorem setting_ae (hB : Base) (C : Case) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∃ N, Setting C s N := by
  have h1 := hB.1
  have h3 := hB.2.1
  have hp := P599.marked_of_surface C.kind C.x C.blocks.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB'⟩ := P1469.good_set h1 h3 hp
  have up : ∀ {q : C.Ω → Prop}, (∀ᵐ ω ∂C.x.primary.law, q ω) → ∀ᵐ s ∂allChartMeasure C.x.primary C.c, q s.1 := fun h =>
    (P1621.charts_ac C.x C.c).ae_le (Measure.quasiMeasurePreserving_fst.ae h)
  have hs : ∀ᵐ s ∂allChartMeasure C.x.primary C.c,
      P1469.Strong C.c C.x.primary.scale (fun j => C.x.primary.finite j s.1) (C.x.primary.limit s.1).tree s.2 := by
    refine (ae_allCharts C.x.primary C.c _).2 fun bound => ?_
    have hS : MeasurableSet (stableChartEvent C.x.primary C.c bound) := measurableSet_setOfPred.2
      (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable C.x.primary C.c bound j (X.finite j)))
    filter_upwards [P1469.whole_ae h1 h3 hp C.sep hg hB' bound, ae_restrict_mem hS] with z a1 hz
    obtain ⟨w, hw⟩ := a1 hz
    exact hw.strong hg X.scale
  filter_upwards [hs, P1772.cut_limit h1 h3 C.blocks C.sep, rope_ae h1 h3 C, up (P1772.nodes_route h1 h3 hp), up (P1471.spot_ae h1 h3 hp)] with s a1 a2 a3 a4 a5
  obtain ⟨N, T, r⟩ := P1772.late_run a1 a2
  have F := T.fit fun j => C.x.primary.placement s.1 (j + N)
  have L : P1471.Line C.c (fun j => C.x.primary.scale (j + N)) (fun j => C.x.primary.finite (j + N) s.1) (C.x.primary.limit s.1).tree
    (fun j => C.x.primary.placement s.1 (j + N)) s.2 := ⟨⟨F.base, F.full, r.fine, r.big⟩, T, a3.off, r.real⟩
  have hN : Tendsto (fun j : ℕ => j + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨N, L, r, a1.proper, a4, F.base, L.vals, fun ε hε => hN.eventually (a5.fine.flags ε hε), fun a ε hε => ?_, fun a ε hε v hv => ?_, fun a i h0 hv => ?_⟩
  · obtain ⟨u, h2, h4⟩ := a5.fine.sweep a ε hε
    exact ⟨u, h2, hN.eventually h4⟩
  · obtain ⟨h2, u, h4, h5, h6⟩ := a5.fine.stop a ε hε v hv
    exact ⟨h2, u, h4, h5, hN.eventually h6⟩
  · obtain ⟨face, ε, ε', rank, rank', u, η, b1, b2, b3, b4, b5⟩ := a5.fine.requests a i h0 hv
    exact ⟨face, ε, ε', rank, rank', u, η, b1, b2, b3, b4, hN.eventually b5⟩

/-- The chart of the case, on the sphere of the uniformized maps. -/
def chart (C : Case) (s : C.Ω × MosaicMarks) : ST1.Sphere ≃ₜ ST1.Sphere := (gaugeMap C.g (C.x.sphere s.1).1).trans C.move.symm

/-- The points which the chart sends into the closed ball. -/
def zone (C : Case) (s : C.Ω × MosaicMarks) (B : RationalBall) : Set ST3.Sphere := chart C s ⁻¹' Metric.closedBall (rationalCenter B) B.2.2

/-- **Callers with places in a ball are near its zone.** -/
theorem places_near (C : Case) (e : ℕ) (s : C.Ω × MosaicMarks) {a : S12.Address} {B : RationalBall} (h : P2046.Within ((Case.look C e s).2.2 a) B)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ d c, entryOf (C.scene j s) e = some d → descendCaller (C.scene j s).real.sample.2.1 d a = some c →
      ∀ y ∈ c.disk.cell, Nigh (zone C s B) ε (C.x.primary.placement s.1 j y) := by
  have hr : refineCode (Encodable.encode (Sum.inl (e, a) : RefineCode)) = .inl (e, a) := by unfold refineCode; rw [Encodable.encodek]; rfl
  have h1 : spatialUpperLimit (fun j => gaugePlacement C.g C.x s.1 j '' refinedCell C.c C.b (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (.inl (e, a))) ⊆
      C.move '' Metric.closedBall (rationalCenter B) B.2.2 := by
    refine limit_of_within (w := (Case.look C e s).2.2 a) (fun i hi i' hi' hne => ?_) h
    have hi : P1625.movedPlaces C.z C.a (I01.blockPlaces C.g C.x C.c C.b s) (Encodable.encode (Sum.inl (e, a) : RefineCode)) i = false := hi
    refine of_decide_eq_false hi ⟨i', ?_, ?_⟩
    · rw [← C.move_eq]; exact hi'
    · unfold I01.blockPlaces
      rw [hr]
      exact decide_eq_true hne
  rw [P591.gaugePlacement_image] at h1
  have h2 : spatialUpperLimit (fun j => C.x.primary.placement s.1 j '' refinedCell C.c C.b (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (.inl (e, a))) ⊆
      zone C s B := fun q hq => by
    obtain ⟨p, hp, hpq⟩ := h1 (mem_image_of_mem _ hq)
    change C.move.symm (gaugeMap C.g (C.x.sphere s.1).1 q) ∈ Metric.closedBall (rationalCenter B) (B.2.2 : ℝ)
    rw [← hpq, C.move.symm_apply_apply]
    exact hp
  filter_upwards [near_limit h2 hε] with j hj d c hd hc y hy
  refine hj _ (mem_image_of_mem _ ?_)
  have hd : cutEntry C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (some C.b) e = some d := hd
  have hc : descendCaller (C.x.primary.finite j s.1).2.1 d a = some c := hc
  have h3 : P1822.entryAt C.c C.b e a (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 = some c := by
    unfold P1822.entryAt; rw [hd]; exact hc
  rw [P1471.refined_eq, h3]
  exact hy

end CriticalFK.P2142
#print axioms CriticalFK.P2142.setting_ae
#print axioms CriticalFK.P2142.places_near
