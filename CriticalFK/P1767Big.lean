import CriticalFK.P1767Centre
import CriticalFK.P705Parity
import CriticalFK.P706Final
import CriticalFK.P1855Assemble

/-! P1767: around every ball there is a loop of matching colour (`big_loop`), and the recentring of casts (`recentre`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1767
open I01 S10 P705 P1855 ST3 P1827
open K13 (Sphered)

/-- L is a loop of J around the ball of radius n. -/
def Around (J : AuxiliaryField) (n : ℕ) (T : Set ST1.Sphere) : Prop := ∃ (V : S10.Wall) (s : Side), Occurs (walls false J) V ∧ V.Valid ∧ V.loop.trace = T ∧
  pole ∉ V.side s ∧ pt '' Metric.closedBall (0:ℂ) n ⊆ V.side s

theorem big_loop {y : S09.SphereSample} (hy : GoodSample y) {w : WallSample} (hw : Good w) (hl : (gaugeTarget .marks y).2 = unmarked w.2)
    (hM : P357.More false w.1) (hE : Exhausted w.1) (n : ℕ) : ∃ i : Occurrence y.1.2, Fit (y,occurrenceLoop i,false) w ∧
      Around w.1 n (gaugeLoop .marks (y,occurrenceLoop i,false)).trace := by
  set f := gaugeMap .marks y with hf
  have hff : f = S16.prescribedNormalization y.2 := gaugeMap_marks y
  have hn := (ST2.normalizingMap_spec hy.1).2
  have h0 : f (y.2 0) = pt 0 := by
    rw [hff, ← hn 0]; exact (ST2.normalizingMap y.2).symm_apply_apply _
  set Q := f OnePoint.infty with hQ
  obtain ⟨m, c, hc⟩ : ∃ (n : ℕ) (c : Prop), ∀ (V : S10.Wall) (s : Side), V.Valid → pole ∉ V.side s →
      pt '' Metric.closedBall (0:ℂ) n ⊆ V.side s → (pt 0 ∉ connectedComponentIn V.loop.traceᶜ Q ↔ c) := by
    have h0 (n : ℕ) : pt 0 ∈ pt '' Metric.closedBall (0:ℂ) n := ⟨0, by simp, rfl⟩
    induction Q using OnePoint.rec with
    | infty => exact ⟨0, True, fun V s hV hp hs => iff_true_intro (not_component hV (hs (h0 0)) hp)⟩
    | coe q =>
      obtain ⟨n, hn⟩ := exists_nat_ge ‖q‖
      refine ⟨n, False, fun V s hV hp hs => iff_false_intro (not_not.2 ?_)⟩
      have h2 : (q : ST1.Sphere) ∈ V.side s := hs ⟨q, by simpa using hn, rfl⟩
      rw [side_component hV h2]
      exact hs (h0 n)
  obtain ⟨W, s, b1, b2, b3, b4⟩ := parity_pair hw.nice hM hE (max n m) c
  have sub {k : ℕ} (hk : k ≤ max n m) : pt '' Metric.closedBall (0:ℂ) k ⊆ W.side s :=
    (image_mono (Metric.closedBall_subset_closedBall (by exact_mod_cast hk))).trans b3
  have hWv := ((hw.nice.valid false).1 W b1).1
  obtain ⟨V, hV, hVW⟩ := hw.same.2 W b1
  have hVl : V.loop = W.loop := hVW.1
  have hd : 0 < V.loop.diameter := by
    rw [hVl]; exact Metric.diam_pos (P209.simple_trace_nontrivial hWv.1) (P170.trace_isClosed _).isCompact.isBounded
  obtain ⟨e,he⟩ := gauge_loops .marks y
  have h6 : 0 < (gaugeTarget .marks y).2.multiplicity ⟨V.loop, hd⟩ := by
    rw [hl]
    have h7 := hw.enum ⟨V.loop, hd⟩
    have h8 : 0 < ({n | ∃ W', w.2 n = some W' ∧ W'.loop = V.loop} : Set ℕ).encard := by
      obtain ⟨n, hn⟩ := hV
      exact encard_pos.2 ⟨n, V, hn, rfl⟩
    rw [← h7] at h8
    exact_mod_cast h8
  let j : Occurrence (gaugeTarget .marks y).2 := ⟨(⟨V.loop, hd⟩, 0), h6⟩
  have hi : gaugeLoop .marks (y,occurrenceLoop (e.symm j),false) = V.loop := by
    change (occurrenceLoop (e.symm j)).map f = _
    rw [← he, e.apply_symm_apply]; rfl
  have hz : pt 0 ∈ W.side s := sub (Nat.zero_le _) ⟨0, by simp, rfl⟩
  refine ⟨e.symm j, ?_, W, s, b1, hWv, by rw [hi, hVl], b2, sub (le_max_left _ _)⟩
  unfold Fit
  obtain ⟨k1, k2, k3, -⟩ := hy.2 (e.symm j)
  have hb : I01.markBlue (y,occurrenceLoop (e.symm j),false) ↔ pt 0 ∉ connectedComponentIn (gaugeLoop .marks (y,occurrenceLoop (e.symm j),false)).traceᶜ Q := by
    change y.2 0 ∈ ((occurrenceLoop (e.symm j)).trace ∪ connectedComponentIn (occurrenceLoop (e.symm j)).traceᶜ (OnePoint.infty : ST3.Sphere))ᶜ ↔
      pt 0 ∉ connectedComponentIn ((occurrenceLoop (e.symm j)).map f).traceᶜ Q
    rw [P38.loop_map_trace, ← h0, ← image_compl_eq f.bijective, hQ, ← f.image_connectedComponentIn k2, f.injective.mem_set_image, mem_compl_iff, mem_union]
    tauto
  rw [hb, hi]
  change wallBlue V.loop (f (y.2 0)) w ↔ _
  rw [h0, wallBlue_iff hw.valid hV (s := s) (by rwa [P208.sameWall_side hVW]), P208.sameWall_datum hVW, b4, hVl, hc W s hWv b2 (sub (le_max_right _ _))]

/-! ### The law of the casts of a surface -/
/-- What `big_loop` asks of a cast. -/
def Core0 (X : Cast) : Prop := GoodSample X.1.1.1 ∧ Good X.2 ∧ (gaugeTarget .marks X.1.1.1).2 = unmarked X.2.2 ∧ P357.More false X.2.1 ∧ Exhausted X.2.1

section law
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- The cast of a painted input. -/
def castOfInput (s : FieldInput) : Cast := (s.1.2.1,s.2)
theorem castOfInput_measurable : Measurable castOfInput := by unfold castOfInput; fun_prop

def castLaw (x : RawSurfaceData Ω) : Measure Cast := (P1761.painted (inputLaw x)).map castOfInput

/-- The law of the casts has the null sets of the reference law. -/
theorem cast_class (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) : castLaw x ≪ refCast ∧ refCast ≪ castLaw x := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6).1
  have := K13.surface_finite hx
  let K : Kernel Sphered WallSample := (paintedKernel .marks).comap Prod.fst measurable_fst
  have e : castLaw x = (inputLaw x).map K13.sphered ⊗ₘ K := by
    rw [← P705.push_compProd K13.sphered_measurable]; rfl
  obtain ⟨h1,h2⟩ : (inputLaw x).map K13.sphered ≪ pairContinuumClass ∧ pairContinuumClass ≪ (inputLaw x).map K13.sphered := K13.surface_class hx
  rw [e]
  exact ⟨Measure.AbsolutelyContinuous.compProd_left h1 K,Measure.AbsolutelyContinuous.compProd_left h2 K⟩

theorem cast_ae (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) {p : Cast → Prop} (h : ∀ᵐ s ∂P1761.painted (inputLaw x), p (castOfInput s)) :
    ∀ᵐ X ∂castLaw x, p X := by
  have := P1761.painted_prob hC h6 hx
  exact P192.ae_map_push castOfInput_measurable h

/-- **The central loop can be moved out of every ball**, with sphere, marks, height and added field kept. -/
theorem recentre (H : P1761.WallInputs) (h9 : S08.P5_9) (hX : I01.WholeWallExhaustion) (hx : IsSurface .free x) {G : Set Cast}
    (hG : ∀ᵐ X ∂castLaw x, X ∈ G) : ∀ᵐ X ∂castLaw x, ∀ n : ℕ, ∃ X' ∈ G, X'.2 = X.2 ∧ X'.1.1.1 = X.1.1.1 ∧ X'.1.2 = X.1.2 ∧
      Around X.2.1 n (centre X'.1) := by
  have h6 := H.six.1
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of H.cle h6).1
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
  obtain ⟨c1,c2⟩ := cast_class H.cle h6 hx
  have a1 := c1.ae_le (all_loops H h9 hNm (c2 hN0))
  have a2 : ∀ᵐ s ∂P1761.painted (inputLaw x), Core0 (castOfInput s) := by
    have hJ : ∀ᵐ J ∂auxiliaryLaw, P357.More false J ∧ Exhausted J :=
      (P357.ae_more P201.U6_1a_new h6 H.six.2.1 false).and (ae_exhausted hX)
    have e1 : ∀ᵐ s ∂P1761.painted (inputLaw x), GoodSample s.1.2.1.1.1 := by
      refine P1761.painted_fst H.cle h6 hx (p := fun v => GoodSample v.2.1.1.1) ?_
      obtain ⟨N',m1,m2,m3⟩ := exists_measurable_superset_of_null (ae_iff.1 (P192.marked_of_sample (good_sample H.cle h9)))
      have hi := (K13.surface_input hx).2
      have : ∀ᵐ v ∂inputLaw x, v.2.1.1 ∉ N' := (ae_map_iff hi ((by fun_prop : Measurable fun v : SurfaceInput => v.2.1.1) m2.compl)).2
        (sphere_ae hx (p := fun s => s ∉ N') ((measure_eq_zero_iff_ae_notMem.1 m3).mono fun z hz _ => hz))
      exact this.mono fun v hv => by by_contra hc; exact hv (m1 hc)
    obtain ⟨Gd,g1,g2,g3⟩ := P1889.painted_core H h9
    have hu : Measurable fun w : WallSample => unmarked w.2 := (h6 false).1.2.2.2.1
    have e2 : ∀ᵐ X ∂refCast, P1889.Core Gd X.1.1 X.2 := by
      have mc : MeasurableSet {X : Cast | P1889.Core Gd X.1.1 X.2} :=
        (by fun_prop : Measurable fun X : Cast => ((X.1.1,X.2) : S09.SphereMarked × WallSample)) (P1889.core_measurable g1 hu)
      have := P192.marked_sfinite
      refine (Measure.ae_compProd_iff mc).2 ?_
      have h1 : ∀ᵐ u ∂pairContinuumClass, ∀ᵐ w ∂paintedKernel .marks u.1, P1889.Core Gd u.1 w :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae g3)
      exact h1
    have e3 := ae_of_ae_map castOfInput_measurable.aemeasurable (c1.ae_le e2)
    filter_upwards [e1, e3, P1761.painted_aux H.cle h6 hx hJ] with s q1 q2 q3
    exact ⟨q1,g2 _ q2.1.1,q2.1.2,q3.1,q3.2⟩
  filter_upwards [a1, cast_ae H.cle h6 hx a2] with X b1 ⟨b2,b3,b4,b5,b6⟩ n
  obtain ⟨i,hi1,hi2⟩ := big_loop b2 b3 b4 b5 b6 n
  refine ⟨swapLoop X (occurrenceLoop i),by_contra fun hc => b1 i hi1 (hN hc),rfl,rfl,rfl,?_⟩
  have e : centre (swapLoop X (occurrenceLoop i)).1 = (gaugeLoop .marks (X.1.1.1,occurrenceLoop i,false)).trace := by
    change K13.frame X.1.1.1 '' (occurrenceLoop i).trace = ((occurrenceLoop i).map (gaugeMap .marks X.1.1.1)).trace
    rw [P38.loop_map_trace, gaugeMap_marks]; rfl
  rw [e]; exact hi2

end law
end CriticalFK.P1767
#print axioms CriticalFK.P1767.recentre
