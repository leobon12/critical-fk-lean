import CriticalFK.P1761Found
import CriticalFK.P1761Source
import CriticalFK.P1761Cores
import CriticalFK.P1761Code
import CriticalFK.P1761Small
import CriticalFK.P1761Germ
import CriticalFK.P1761Nested

/-! P1761: `LoopsAreCores`, and with it the repaired text of `P556.Gap1` from earlier statements only. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1761
open I01 S03 S08 ST3 P1587

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

theorem near_trace {A B : Loop} {ε : ℝ} (h : dLoop A B < ε) {p : ST3.Sphere} (hp : p ∈ B.trace) : ∃ q ∈ A.trace, dist q p < ε := by
  have h1 : Tendsto (fun _ : ℕ => dLoop A B - dLoop A B) atTop (𝓝 0) := by simp
  obtain ⟨e, he⟩ := P12.frechet_exists_lt h
  obtain ⟨u, rfl⟩ := hp
  refine ⟨_, ⟨e.symm u, rfl⟩, ?_⟩
  have := (ContinuousMap.dist_apply_le_dist (f := Quot.out A) (g := P12.reparam (Quot.out B) e) (e.symm u)).trans_lt he
  simpa [P12.reparam] using this

/-- Limits of loops with the same traces have the same traces. -/
theorem trace_sub {F : Filter ℕ} [F.NeBot] {S T : ℕ → Loop} {A B : Loop} (h1 : Tendsto (fun j => dLoop (S j) A) F (𝓝 0))
    (h2 : Tendsto (fun j => dLoop (T j) B) F (𝓝 0)) (h : ∀ᶠ j in F, (S j).trace = (T j).trace) : A.trace ⊆ B.trace := by
  intro p hp
  have hB : IsClosed B.trace := (isCompact_range (Quot.out B).continuous).isClosed
  refine hB.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨j, h3, h4, h5⟩ := ((h1.eventually_lt_const (half_pos hε)).and ((h2.eventually_lt_const (half_pos hε)).and h)).exists
  obtain ⟨q, hq, h6⟩ := near_trace h3 hp
  have h4' : dLoop B (T j) < ε / 2 := by
    have e : dLoop B (T j) = dLoop (T j) B := dist_comm B (T j)
    rwa [e]
  obtain ⟨r, hr, h7⟩ := near_trace h4' (h5 ▸ hq)
  exact ⟨r, hr, by linarith [dist_triangle p q r, dist_comm p q, dist_comm q r]⟩

theorem perim_pos (H : Fine x.primary ω) {a : S12.Address} {v} (hv : (x.primary.limit ω).tree a = .inr v) : 0 < P598.perimOf v := by
  have h := P1160.perimeter_pos H.good a
  unfold PrimaryLimit.perimeter PrimaryLimit.node at h
  rw [hv] at h
  exact h

/-- **At one sample**: a loop with another trace than the central one is a side around a core. -/
theorem loop_core (H : Sound x ω)
    (hm : S12.UniformCellMeshExact ((primaryExperiment x.primary).cell ω) ((primaryExperiment x.primary).remaining ω))
    (hc : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j a, ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε)
    (hg : ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ j in atTop, P560.SeedGap (x.primary.finite j ω) a δ)
    (o : Occurrence (x.sphere ω).1.1.2) (ho : (occurrenceLoop o).trace ≠ (x.sphere ω).2.1.trace) :
    ∃ a D, RingOf (surfaceInput x ω) a o D := by
  obtain ⟨-, -, -, ⟨η, hη1, hη2⟩, -, ⟨ζ, hζ1, hζ2⟩, -⟩ := H.spatial
  have hd : 0 < (occurrenceLoop o).diameter := o.val.1.2
  set d := (occurrenceLoop o).diameter
  have hfin : ∀ j, Finite (S09.SourceLoop (x.finiteMarked j ω).1) := fun j => by
    unfold S09.SourceLoop ST1.Interface; infer_instance
  have hne : ∀ j, Nonempty (S09.SourceLoop (x.finiteMarked j ω).1) := fun j => ⟨(markedLoop (x.primary.finite j ω)).loop⟩
  choose ℓ hℓ using fun j => Finite.exists_min fun i => dLoop (loopOf (η j i)) (occurrenceLoop o)
  have ht : Tendsto (fun j => dLoop (loopOf (η j (ℓ j))) (occurrenceLoop o)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hη2 (min ε (d / 2)) (lt_min hε (half_pos hd))] with j ⟨A', B', e, h1, _, h2⟩
    have hB : o ∈ B' := by
      by_contra h
      have := (h2 o h).trans (min_le_right _ _)
      change d ≤ d / 2 at this
      linarith
    have h3 := (h1 (e.symm ⟨o, hB⟩)).1
    rw [e.apply_symm_apply] at h3
    have h0 : 0 ≤ dLoop (loopOf (η j (ℓ j))) (occurrenceLoop o) := dist_nonneg (x := loopOf (η j (ℓ j))) (y := occurrenceLoop o)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact (hℓ j _).trans_lt (h3.trans_le (min_le_left _ _))
  have hto : Tendsto (fun j => loopOf (η j (ℓ j))) atTop (𝓝 (occurrenceLoop o)) := tendsto_iff_dist_tendsto_zero.2 ht
  have hT : ∀ j, (loopOf (η j (ℓ j))).trace = shown x.primary ω j (ℓ j) := fun j => (trace_loopOf _).trans (hη1 j (ℓ j)).2
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hbig : ∀ᶠ j in (V : Filter ℕ), ¬ Small (d / 4) (shown x.primary ω j (ℓ j)) := by
    filter_upwards [hV (ht.eventually_lt_const (show 0 < d / 8 by positivity))] with j hj hs
    have h1 := (abs_le.1 (diameter_lipschitz (loopOf (η j (ℓ j))) (occurrenceLoop o))).1
    have h2 : (loopOf (η j (ℓ j))).diameter ≤ d / 4 := by
      unfold ST3.Loop.diameter
      rw [hT]
      exact Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv => (hs u hu v hv).le
    change -(2 * _) ≤ _ - d at h1
    linarith
  have hmark : ∀ᶠ j in (V : Filter ℕ), ℓ j ≠ (markedLoop (x.primary.finite j ω)).loop := by
    refine Ultrafilter.eventually_not.2 fun h => ho ?_
    have h1 : ∀ᶠ j in (V : Filter ℕ), (loopOf (η j (ℓ j))).trace = (loopOf (ζ j)).trace := by
      filter_upwards [h] with j hj
      rw [hT, trace_loopOf, (hζ1 j).2, hj]; rfl
    exact (trace_sub (ht.mono_left hV) (hζ2.mono_left hV) h1).antisymm
      (trace_sub (hζ2.mono_left hV) (ht.mono_left hV) (h1.mono fun _ h => h.symm))
  obtain ⟨a, h1, h2, h3⟩ := found H.fine hm hc (show 0 < d / 4 by positivity) (J := id) (tendsto_id.mono_left hV) hbig hmark
  obtain ⟨v, hv⟩ := P1160.present_all H.fine.good a
  have hs : v.2.1 = true := by
    obtain ⟨j, ⟨c, hc1, hc2, -⟩, h4⟩ := (h3.and (hV (signs_ev hv (H.labels a)))).exists
    exact (h4 c hc1).1.symm.trans hc2
  have hpos : Positive (surfaceInput x ω) a := by
    refine ⟨h1, h2, v, ?_, hs, perim_pos H.fine hv, source_ne H.fine hg h1 h2 hv hs⟩
    unfold P598.nodeAt
    rw [show (surfaceInput x ω).1 a = .inr v from hv]
  exact ⟨a, (core_side H hη1 (fun ε hε => (hη2 ε hε).mono fun j ⟨A', B', e, h3, h4, _⟩ => ⟨A', B', e, fun i => (h3 i).1, h4⟩) hpos ℓ).2
    V hV (h3.mono fun j hj => hj.ringed h1 h2 (H.bit j)) o (hto.mono_left hV)⟩

/-- **All loops but finitely many are rings of positive disks.** -/
theorem loopsAreCores (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) : LoopsAreCores := by
  intro Ω _ x hx
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hx
  filter_upwards [sound_ae h1 h3 hC h9 hx, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2.2.1, gap_ae (.inl hp)] with ω H hm hc hg
  obtain ⟨i, hi⟩ := H.central
  have h0 : 0 < (occurrenceLoop i).diameter := i.val.1.2
  refine (finite_large_occurrences (x.sphere ω).1.1.2 _ (half_pos h0)).subset fun o ho => ?_
  have h4 : (occurrenceLoop o).trace = (x.sphere ω).2.1.trace := by
    by_contra h
    exact ho (loop_core H hm hc.1 hg o h)
  have h5 : (occurrenceLoop o).diameter = (occurrenceLoop i).diameter := by
    unfold ST3.Loop.diameter; rw [h4, hi]
  change _ < (occurrenceLoop o).diameter
  rw [h5]; exact half_lt_self h0

/-- **The repaired text of `P556.Gap1`**, from named earlier statements only. -/
theorem GermZeroOne_repaired_of (hC : CriticalFK.S02.CLE4SphereLaw) (hC' : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (h6 : CriticalFK.S10.P6_1) (hd : CriticalFK.S10.U6_1c_disk) (hr : CriticalFK.S10.U6_1c_removal) (hs : CriticalFK.S43.U6_1a)
    (ht : CriticalFK.S43.U6_1a_signs) (hm : CriticalFK.S43.WholePlaneMobius) (h1 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1761.GermZeroOne_repaired :=
  have hw := disksAreWalls_of ⟨hs, ht, hC, hd, hr, h6⟩ (coresAreSides h1 h3 hC' h9) (loopsAreCores h1 h3 hC' h9)
  have hn := nested_of (P1587.outsideStaysOut h1 h3 hC' h9)
  repaired_of_facts hC h6.1 fieldGerm (smallDisks_of hC h6.1 (smallWalls h6 (P801.WholePlane_of hs ht) hm) hw) hn
    (wallRule_of hC h6.1 (wallCode h6) hw hn)

end CriticalFK.P1761
#print axioms CriticalFK.P1761.loopsAreCores
#print axioms CriticalFK.P1761.GermZeroOne_repaired_of
