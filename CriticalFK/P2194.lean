import CriticalFK.P2194Read

/-! P2194: **`P2024.Gap3`**. The trunk of the tree is the curve of the caller, also up to its end (`curve_eq`); one good surface is `Walked` (`Ground.walked`); almost every surface is good. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2194
open I01 P2024 P2036
open P598 (nodeAt kid core perimOf sideOf lifeOf BornAt)
open S07 (completedTrunk)
open P1552 (sideIx track)

variable {v : SurfaceInput} {D : K13.Data} {V : S12.Address → K13.Visit}

namespace Ground
variable (G : Ground v D V)
include G

theorem few (a : S12.Address) {ε : ℝ} (hε : 0 < ε) : {i | ∃ p, nodeAt v (kid a i) = some p ∧ ε ≤ perimOf p}.Finite := by
  choose τ h1 h2 using G.facts.kid a
  have hanti := strictAnti_nat_of_succ_lt (f := fun k => P594.perimOf (v.1 (P873.child a k))) (G.facts.anti a)
  refine ((P1153.finite_big (P1153.path (nd v a)) (dur D V a) hε).preimage (f := τ) fun i _ i' _ e => hanti.injective ?_).subset ?_
  · show P594.perimOf (v.1 (P873.child a i)) = P594.perimOf (v.1 (P873.child a i'))
    rw [h2 i, h2 i', e]
  · rintro i ⟨p, hp, hle⟩
    cases Option.some.inj ((G.at_kid a i).symm.trans hp)
    have h3 : P598.perimOf (nd v (kid a i)) = P594.perimOf (v.1 (P873.child a i)) := by
      rw [show kid a i = P873.child a i from P1860.kid_child a i]; exact G.ready.perim_kid a i
    rw [h3, h2 i] at hle
    have h4 : ((τ i : ℝ≥0) : ℝ≥0∞) < lifeOf (nd v a) := G.facts.last a (τ i) (h1 i)
    rw [G.life_eq] at h4
    exact ⟨(ENNReal.coe_lt_coe.1 h4).le, hle⟩

/-- Small children lie near the curve: the proof of `P2036.Ready.trunk`, up to the end. -/
theorem trunk_sub (a : S12.Address) {s t : ℝ≥0} (hst : s < t) (ht : t ≤ dur D V a) : P598.trunk .marks v a s t ⊆ cur D V a '' Icc s t := by
  have hcont : ContinuousOn (cur D V a) (Icc s t) := (G.cur_cont a).mono fun u hu => ⟨zero_le, hu.2.trans ht⟩
  have hK : IsCompact (cur D V a '' Icc s t) := isCompact_Icc.image_of_continuousOn hcont
  intro z hz
  by_contra hn
  have hd := (hK.isClosed.notMem_iff_infDist_pos ⟨_, mem_image_of_mem _ ⟨le_rfl, hst.le⟩⟩).1 hn
  set d := Metric.infDist z (cur D V a '' Icc s t)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (K13.frame v.2.1.1.1).continuous) (d / 2) (half_pos hd)
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn hδ
  obtain ⟨A, hA⟩ := G.facts.mesh r (by exact_mod_cast hr0)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b ∈ A, 0 < P594.perimOf (v.1 b) → ε < P594.perimOf (v.1 b) :=
    (Filter.eventually_all_finset A).2 fun b _ => by
      by_cases hb : 0 < P594.perimOf (v.1 b)
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with ε h _ using h
      · exact .of_forall fun ε h => absurd h hb
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have h1 := mem_iInter₂.1 hz ε hε0
  have hsub : (⋃ i ∈ {i | ∃ k τ c, BornAt v a i k τ ∧ s < τ ∧ τ < t ∧ nodeAt v (kid a i) = some c ∧ perimOf c < ε}, core .marks v (kid a i)) ⊆ Metric.cthickening (d / 2) (cur D V a '' Icc s t) := by
    refine iUnion₂_subset ?_
    rintro i ⟨k, τ, c, hb, h2, h3, h4, h5⟩ y hy
    cases Option.some.inj ((G.at_kid a i).symm.trans h4)
    have h7 := G.touch hb
    rw [show kid a i = P873.child a i from P1860.kid_child a i] at h5
    rw [G.ready.perim_kid] at h5
    have h6 : P873.child a i ∉ A := fun h => absurd (hε _ h (G.ready.perim_pos a i)) (not_lt.2 h5.le)
    have hP : K13.core v (P873.child a i) = K13.frame v.2.1.1.1 '' K13.placed v (P873.child a i) := (G.core_eq _).trans (G.toured.nodes _).2.2.symm
    rw [core_kid, hP] at hy h7
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨x', hx', hx⟩ := h7
    refine Metric.mem_cthickening_of_dist_le _ (cur D V a τ) _ _ (mem_image_of_mem _ ⟨h2.le, h3.le⟩) ?_
    rw [← hx]
    exact (hu ((hA _ h6 (y', x') hy' hx').trans_lt hr)).le
  have h2 := closure_minimal hsub Metric.isClosed_cthickening h1
  rw [Metric.cthickening_eq_preimage_infEDist] at h2
  have h3 : d ≤ d / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos hd).le h2
  linarith

theorem curve_lt (a : S12.Address) {s t : ℝ≥0} (hst : s < t) (ht : t < dur D V a) : P598.trunk .marks v a s t = cur D V a '' Icc s t := by
  refine (G.ready.trunk G.core_eq (fun b => (G.toured.nodes b).2.2) a hst (G.before_end ht)).trans ?_
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨u', rfl⟩ : ∃ u', u = (V a).start + u' := ⟨u - (V a).start, (add_tsub_cancel_of_le (le_self_add.trans hu.1)).symm⟩
    have h2 : u' ≤ t := le_of_add_le_add_left hu.2
    exact ⟨u', ⟨le_of_add_le_add_left hu.1, h2⟩, G.cur_track (h2.trans_lt ht)⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(V a).start + u, ⟨by gcongr; exact hu.1, by gcongr; exact hu.2⟩, (G.cur_track (hu.2.trans_lt ht)).symm⟩

omit G in
theorem trunk_mono (a : S12.Address) {s t t' : ℝ≥0} (h : t ≤ t') : P598.trunk .marks v a s t ⊆ P598.trunk .marks v a s t' :=
  iInter₂_mono fun _ _ => closure_mono (biUnion_mono (fun _ ⟨k, τ, c, h1, h2, h3, h4⟩ => ⟨k, τ, c, h1, h2, h3.trans_le h, h4⟩) fun _ _ => Subset.rfl)

/-- **The trunk of the tree is the curve**, also up to the end. -/
theorem curve_eq (a : S12.Address) {s t : ℝ≥0} (hst : s < t) (ht : t ≤ dur D V a) : P598.trunk .marks v a s t = cur D V a '' Icc s t := by
  refine (G.trunk_sub a hst ht).antisymm ?_
  have hcl : IsClosed (P598.trunk .marks v a s t) := isClosed_biInter fun _ _ => isClosed_closure
  have h1 : cur D V a '' Ico s t ⊆ P598.trunk .marks v a s t := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨t', h2, h3⟩ := exists_between hu.2
    refine trunk_mono a h3.le ?_
    rw [G.curve_lt a (hu.1.trans_lt h2) (h3.trans_le ht)]
    exact mem_image_of_mem _ ⟨hu.1, h2.le⟩
  have hc : ContinuousOn (cur D V a) (closure (Ico s t)) := by
    rw [closure_Ico hst.ne]; exact (G.cur_cont a).mono fun u hu => ⟨zero_le, hu.2.trans ht⟩
  rw [← closure_Ico hst.ne]
  exact hc.image_closure.trans (closure_minimal h1 hcl)

/-- The sides of a caller are the sides of its branch. -/
theorem side_eq {a : S12.Address} {q : S12.PrimaryNode} (h : nodeAt v a = some q) (k : Fin 2) (t : ℝ≥0) :
    sideOf q k t = S07.sidePath (S07.branchPath (br D V a)) (sideIx k) ((V a).start + t) := by
  cases Option.some.inj ((G.ready.at_nd a).symm.trans h)
  exact G.ready.side a k t

theorem node_eq {a : S12.Address} {i : ℕ} {p : S12.PrimaryNode} (h : nodeAt v (kid a i) = some p) : nd v (kid a i) = p := Option.some.inj ((G.at_kid a i).symm.trans h)

/-- **One caller has its curve.** -/
theorem walk (a : S12.Address) : Walk v a (dur D V a) (cur D V a) where
  cont := G.cur_cont a
  inj := G.cur_inj a
  curve _ _ hst ht := G.curve_eq a hst ht
  few _ hε := G.few a hε
  once i k τ k' τ' h h' := by
    have e := K13.cut_unique ((G.ready.born a i k τ).1 h) ((G.ready.born a i k' τ').1 h')
    exact ⟨P2067.sideIx_inj (congrArg Prod.snd e), add_left_cancel (congrArg Prod.fst e)⟩
  touch _ _ _ h := G.touch h
  before i k τ p h hp hs u hu hc := by
    obtain ⟨n, d, h1, h2, h3, h4, h5, -⟩ := G.child_at h
    rw [G.node_eq hp, hs] at h5
    rw [h4] at hc
    have := (G.good a).contacts.before n d h1 h5.symm _ (G.within' hu) (G.mem_shut h1 hc)
    rw [h2] at this
    exact le_of_add_le_add_left this
  after i k τ p h hp hs u hu hc := by
    obtain ⟨n, d, h1, h2, h3, h4, h5, -⟩ := G.child_at h
    rw [G.node_eq hp, hs] at h5
    rw [h4] at hc
    have := (G.good a).contacts.after n d h1 h5.symm _ (G.within' hu) (G.mem_shut h1 hc)
    rw [h2] at this
    exact le_of_add_le_add_left this
  turn i k τ p h hp hs := by
    obtain ⟨n, d, h1, h2, h3, h4, h5, h6⟩ := G.child_at h
    rw [G.node_eq hp] at h5 h6
    rw [h6 (h5.symm.trans hs)]
    fin_cases k <;> simp [sideIx, S07.toBool]
  apart i k τ i' k' τ' h h' hk := by
    obtain ⟨n, d, h1, h2, h3, h4, -⟩ := G.child_at h
    obtain ⟨n', d', h1', h2', h3', h4', -⟩ := G.child_at h'
    rw [h4, h4', ← (G.emb_inj a).image_inter (G.shut_ball h1) (G.shut_ball h1')]
    have hs : d.side ≠ d'.side := fun e => hk (P2067.sideIx_inj (bool_inj (h3.symm.trans (e.trans h3'))))
    refine (image_mono ((G.good a).contacts.apart n d n' d' h1 h1' hs)).trans ?_
    rw [image_pair, h2, h2']
    exact Subset.rfl
  near i k τ p h hp hs s hsτ := by
    obtain ⟨n, d, h1, h2, h3, h4, h5, -⟩ := G.child_at h
    rw [G.node_eq hp, hs] at h5
    obtain ⟨n', d', e1, e2, e3, e4, e5, e6⟩ := (G.good a).near n d h1 h5.symm ((V a).start + s) (by rw [h2]; gcongr)
    obtain ⟨i', τ', f1, f2, f3, f4⟩ := G.born_of e1 (e3.trans h3) (le_self_add.trans_lt e4)
    rw [f1] at e4 e5
    rw [h2] at e5
    refine ⟨i', τ', _, f2, G.at_kid a i', f4.trans e2, lt_of_add_lt_add_left e4, lt_of_add_lt_add_left e5, fun hsub => e6 fun x hx => ?_⟩
    obtain ⟨u, hu, e⟩ := hsub ⟨h4 ▸ mem_image_of_mem _ hx.1, f3 ▸ mem_image_of_mem _ hx.2⟩
    exact ⟨(V a).start + u, G.within' hu.2, G.emb_inj a ((G.good a).ball _) (G.shut_ball h1 hx.1) e⟩
  late i i' k τ τ' p p' q h h' hp hp' hs hs' hq hlt s u hsu hu hr hc := by
    obtain ⟨n, d, h1, h2, h3, h4, h5, -⟩ := G.child_at h
    obtain ⟨n', d', h1', h2', h3', h4', h5', -⟩ := G.child_at h'
    rw [G.node_eq hp, hs] at h5
    rw [G.node_eq hp', hs'] at h5'
    rw [h4'] at hc
    have := (G.good a).contacts.late n d n' d' (sideIx k) h1 h1' h5.symm h5'.symm h3 h3' (by rw [h2, h2']; gcongr) ((V a).start + s) ((V a).start + u) (by gcongr) (G.within' hu)
      (fun r r1 r2 => by
        obtain ⟨r', rfl⟩ : ∃ r', r = (V a).start + r' := ⟨r - (V a).start, (add_tsub_cancel_of_le (le_self_add.trans r1.le)).symm⟩
        rw [h2] at r2 ⊢
        rw [← G.side_eq hq, ← G.side_eq hq]
        exact hr r' (lt_of_add_lt_add_left r1) (lt_of_add_lt_add_left r2)) (G.mem_shut h1' hc)
    rw [h2] at this
    exact le_of_add_le_add_left this

theorem walked : Walked v := fun a p hp => by
  cases Option.some.inj ((G.ready.at_nd a).symm.trans hp)
  exact ⟨_, _, G.life_eq a, G.walk a⟩

end Ground

/-- **Almost every surface has an exploration with all facts.** -/
theorem ground_ae (H : P1860.CutInputs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (g1 : P2024.Gap1) (g2 : P2024.Gap2) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, ∃ D V, Ground (surfaceInput x ω) D V := by
  obtain ⟨q, hq⟩ : K13.HasExploration (inputLaw x) := P589.surface_explored hx
  have := hq.markov
  have hS := K13.surface_input hx
  have hp : IsProbabilityMeasure (inputLaw x) := (Measure.isProbabilityMeasure_map_iff hS.2).2 hS.1
  have h := Measure.ae_ae_of_ae_compProd (μ := inputLaw x) (hq.shown.and ((P1860.nice_ae H hq).and (sure_ae H g1 g2 hq)))
  filter_upwards [ae_of_ae_map hS.2 h, facts_sample h1 h3 hx] with ω a b
  obtain ⟨D, a1, a2, a3⟩ := a.exists
  obtain ⟨V, hV⟩ := P2067.toured a1 a2
  exact ⟨D, V, hV, b, a3⟩

/-- **The task**: every caller of almost every surface has its curve. All hypotheses are named statements. -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2024.Gap3 := by
  intro g1 g2 κ Ω _ x hx
  exact (ground_ae ⟨h53, h53', h57, mixed, dense, clock⟩ h1 h3 g1 g2 hx).mono fun ω ⟨_, _, G⟩ => G.walked

end CriticalFK.P2194
#print axioms CriticalFK.P2194.Gap3_of
#check (CriticalFK.P2194.Gap3_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired →
  CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2024.Gap3)
