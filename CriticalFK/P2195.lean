import CriticalFK.P2195Node
import CriticalFK.P2024Plan
import CriticalFK.P1772Ranks

/-! P2195: **`P2024.Gap4`** (`Gap4_of`). The entries of sweeps and the fresh terminals are callers of the surface; the root of any other terminal is a caller from its stop on, and its children are the later children (`P1694.kids`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2195
open I01 S08 P1153 P1159 P1624 P560
open P2036 (nd)
open P598 (BornAt)
open P873 (child)
open P2079 (Steps per Ready)
open P1996 (limitOf Located Spot terminalAt kidsAfter)
open P1694 (Site Ctx After Stops)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

/-- The finite maps from the size number N on. -/
abbrev Late (x : RawSurfaceData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (N : ℕ) (C : ChartCut c) : Prop :=
  Run c (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) (x.primary.limit z.1).tree C

theorem shows_of (S : P1860.Fit x z.1) {n : ℕ} {q : Unit ⊕ S12.PrimaryNode} {d : S12.Address}
    (h : P1163.rekey n q = P1163.rekey n ((x.primary.limit z.1).tree d)) : Shows (surfaceInput x z.1) q d := by
  rw [show (x.primary.limit z.1).tree d = _ from (P2066.facts_of S).tree.node d] at h
  obtain ⟨w, h1, h2⟩ := P1771.rekey_inr h
  exact ⟨w, h1, (Prod.ext_iff.1 h2).2.symm⟩

theorem shows_sub (S : P1860.Fit x z.1) {T : S12.PrimaryInput} {d : S12.Address} (h : T = P1163.subtree d (x.primary.limit z.1).tree) (e : S12.Address) :
    Shows (surfaceInput x z.1) (T ([] ++ e)) (P1163.below d e) := by
  refine shows_of S (n := Encodable.encode e) ?_
  rw [h, List.nil_append]
  unfold P1163.subtree
  cases (x.primary.limit z.1).tree (P1163.below d e) <;> rfl

theorem bind_nil {y : PalmSample} {o : Option (FanCaller (ST1.representative y.2.1.1.1))} : (o.bind fun D => descendCaller y.2.1 D []) = o := by cases o <;> rfl

/-- An entry which stands at a caller of the surface. -/
theorem found_whole (S : P1860.Fit x z.1) {N : ℕ} {C : ChartCut c} {i : ℕ} {d : S12.Address}
    (h1 : ∀ᶠ j in atTop, cutEntry c (x.primary.finite (j + N) z.1) (x.primary.scale (j + N)) z.2 (some b) i = finiteCaller (x.primary.finite (j + N) z.1) d)
    (h2 : C.2.2 (some b) i = P1163.subtree d (x.primary.limit z.1).tree) (a : S12.Address) : Found x c b z i (C.2.2 (some b) i) a := by
  have h3 := (P1471.shift_ev (Q := fun j => cutEntry c (x.primary.finite j z.1) (x.primary.scale j) z.2 (some b) i = finiteCaller (x.primary.finite j z.1) d) N).1 h1
  exact found_below S (q := []) (d := d) (shows_sub S h2) (h3.mono fun j hj => bind_nil.trans hj) a

/-- **Child n of a terminal** is from some size on one caller of the surface. -/
theorem kid_settles (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) {i : ℕ} (hi : i < (compiledLayout c b).terminals.length) (n : ℕ) :
    ∃ d, ∀ᶠ j in atTop, ((blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 i).bind fun D => descendCaller (x.primary.finite j z.1).2.1 D [n]) = finiteCaller (x.primary.finite j z.1) d := by
  have S := R.fit
  obtain ⟨k, h⟩ : ∃ k, terminalAt c b i = some k := by unfold terminalAt; rw [List.getElem?_eq_getElem hi]; exact ⟨_, rfl⟩
  have hk := (P2079.entries_terminal R L h).1
  obtain ⟨r, n₀, t₀, h1, h2, h3⟩ := P2079.terminal_place (by obtain ⟨j, hj⟩ := R.real.exists; exact ⟨_, _, _, hj⟩) h
  obtain ⟨f, hf, ev⟩ := P2079.terminal_entry R L h2 h3 h1
  have hlife : ((l k).2.1 : ℝ≥0∞) < P598.lifeOf (nd (surfaceInput x z.1) (l k).1) := by
    obtain ⟨p, q1, q2⟩ := (L.terminal k hk).1
    cases (P2079.node_some S _).symm.trans q1
    exact q2
  have hfin : P598.lifeOf (nd (surfaceInput x z.1) (l k).1) ≠ ⊤ := S.sam.fine.base.life _ _ ((P2066.facts_of S).tree.node (l k).1)
  obtain ⟨K, σ, T⟩ := P2079.steps_exist S
  have hD := P2079.after_eq S T (l k)
  obtain ⟨d, hd, -⟩ := P2079.exists_rank S (D := kidsAfter (surfaceInput x z.1) (l k)) (fun A hA B _ e => by
      rw [hD] at hA
      obtain ⟨m, rfl, -⟩ := hA
      exact P2079.child_alone S e)
    (by
      have h4 : (l k).2.1 < (P598.lifeOf (nd (surfaceInput x z.1) (l k).1)).toNNReal := ENNReal.coe_lt_coe.1 (by rwa [ENNReal.coe_toNNReal hfin])
      refine (P2079.window_infinite S T (l k).1 h4 (ENNReal.coe_toNNReal hfin).le).mono ?_
      rintro d ⟨m, h5, h6, -⟩
      rw [hD]; exact ⟨m, h5, h6⟩)
    (fun A hA => by
      rw [hD] at hA ⊢
      obtain ⟨m, rfl, -⟩ := hA
      refine (P2079.level_finite S R.good T (l k).1 (T.pos (l k).1 m)).subset ?_
      rintro B ⟨⟨m', h5, -⟩, h6⟩
      exact ⟨m', h5, h6⟩) n
  refine ⟨d, ?_⟩
  rw [hD] at hd
  filter_upwards [ev, P2079.route_rank S R.good T hf hd] with j ⟨D, C, y, q1, q2, q3, q4, q5⟩ q6
  rw [q1, ← q6 C q2, ← q5]
  show ((callerChildren _ D)[n]?).bind (fun d => some d) = _
  exact P2079.option_self _

/-- **A stopped caller.** -/
theorem found_site (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) {N : ℕ} {C : ChartCut c} {ι i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {θ : ℝ≥0}
    (Q : Site c (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) (x.primary.limit z.1).tree C i e s a v (some b) ι θ)
    (u : S12.Address) : Found x c b z ι (C.2.2 (some b) ι) u := by
  have S := R.fit
  have F := P2066.facts_of S
  obtain rfl : nd (surfaceInput x z.1) a = v := Sum.inr.inj ((F.tree.node a).symm.trans Q.ctx.node)
  set A := After c (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) e s a
  have hinf : {k | A k}.Infinite := P1694.after_infinite Q
  have hsub : ∀ r e, Shows (surfaceInput x z.1) (C.2.2 (some b) ι ([r] ++ e)) (P1163.below (child a (Nat.nth A r)) e) := fun r e => by
    refine shows_of S (n := Encodable.encode e) ?_
    have := congrFun (P1694.kids Q r) e
    simpa only [P1163.subtree, P1163.below, List.cons_ne_nil, ite_false] using this
  have hlim : ∀ r, ∀ᶠ j in atTop, ((blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 ι).bind fun D => descendCaller (x.primary.finite j z.1).2.1 D [r]) =
      finiteCaller (x.primary.finite j z.1) (child a (Nat.nth A r)) := fun r => by
    obtain ⟨d, hd⟩ := kid_settles R L Q.idx r
    have hd' := (P1471.shift_ev (Q := fun j => ((blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 ι).bind fun D => descendCaller (x.primary.finite j z.1).2.1 D [r]) =
      finiteCaller (x.primary.finite j z.1) d) N).2 hd
    have h1 := (P1696.along hd').and (P1694.kid_ev Q r)
    have h2 : ∃ᶠ j in atTop, finiteCaller (x.primary.finite (j + N) z.1) d = finiteCaller (x.primary.finite (j + N) z.1) (child a (Nat.nth A r)) := by
      refine Frequently.filter_mono (h1.mono fun j ⟨q1, ca, y, D, q2, q3, q4⟩ => ?_).frequently P1696.V_le
      have q5 : blockEntry c b (x.primary.finite (j + N) z.1) (x.primary.scale (j + N)) z.2 ι = _ := q2.2.2
      rw [← q1, q5]
      refine Eq.trans ?_ q4.symm
      show ((callerChildren _ _)[r]?).bind (fun d => some d) = _
      rw [q3]; rfl
    rw [← P1772.same Q.ctx.run h2]
    exact hd
  cases u with
  | cons r u => exact found_below S (q := [r]) (hsub r) (hlim r) u
  | nil =>
    obtain ⟨w, hw, -⟩ := Q.root
    refine ⟨a, θ, Nat.nth A, fun u => by rw [hw]; exact P1694.route Q hw u, Nat.nth_injective hinf, fun j k u hj hu => ?_, fun r => ?_⟩
    · obtain ⟨g1, g2⟩ := F.jump_of hj
      have hA : A j := by
        by_contra h
        exact absurd ((P1694.after_time Q.ctx Q.time g1 g2).2 h) (not_le.2 hu)
      exact ⟨Nat.count A j, Nat.nth_count hA⟩
    · have h1 := hsub r []
      have h2 := P2079.entry_limit S (hlim r) []
      rw [below_eq] at h2
      rw [P1697.below_nil, List.append_nil] at h1 h2
      exact ⟨h1, h2⟩

/-- **Every node of every entry**, or the entry is empty. -/
theorem found_all (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) {N : ℕ} {C : ChartCut c} (r : Late x c z N C) (K : P1771.Known (x.primary.limit z.1).tree) (i : ℕ) :
    C.2.2 (some b) i = S12.emptyPrimary ∨ ∀ a, Found x c b z i (C.2.2 (some b) i) a := by
  have S := R.fit
  by_cases hi : i < (compiledLayout c b).terminals.length
  · right
    obtain ⟨i', e, s, hreq, hread⟩ := P1694.read_both (b := some b) (r.real 0) hi
    have hn : e ∈ P1163.names c := P1578.names_of (List.mem_of_getElem? hreq) rfl .refl
    obtain ⟨a, v, h1, h2, -⟩ := P1694.common r r hn
    have Q : Ctx c _ _ _ _ C i' e s a v := ⟨r, K.proper, hreq, h1, h2⟩
    by_cases hf : s = .start ∧ sourceOf ((x.primary.limit z.1).tree a) ≠ 0
    · refine found_whole S (N := N) (d := a) ?_ (P1694.fresh_entry Q (fun x P m => (hread x P m).1) (fun x P m => (hread x P m).2) hf.1 hf.2).2
      filter_upwards [Q.spot, P1694.fresh_iff Q] with j q1 q2
      obtain ⟨ca, y, hc, ⟨h3, h4, h5⟩ | ⟨h3, -⟩⟩ := P1694.entry_split Q (fun x P m => (hread x P m).1) j
      · exact h5.trans (hc.symm.trans q1)
      · exact absurd ⟨by rw [hf.1]; rfl, (q2 ca hc).2 hf.2⟩ h3
    · obtain ⟨θ, Q'⟩ := P1694.site_of Q (b := some b) (ι := i) hi (fun x P m => (hread x P m).1) hf
      exact found_site R L Q'
  · have hi := not_lt.1 hi
    by_cases h0 : (compiledLayout c b).sweeps = []
    · left
      refine (P1693.entry_none r (.of_forall fun j => ?_) (.of_forall fun j => (P1693.block_entry (r.real j) b hi).2)).2
      rw [(P1693.block_entry (r.real j) b hi).1, h0, List.flatMap_nil, List.mergeSort_nil]; rfl
    · right
      obtain ⟨κ, d, h1, h2⟩ := P1693.ranks_long r (P1772.run_ranks r b) h0 (i - (compiledLayout c b).terminals.length)
      have hs : P1772.Stands _ C b i d := ⟨hi, κ, h1, h2⟩
      exact found_whole S (hs.at_ r) (hs.tree r)

theorem empty_perimeter (u : Unit) : nodePerimeter (.inl u) = 0 := by
  change stepWordPath 0 [] 0 0 + stepWordPath 0 [] 0 1 = 0
  simp [stepWordPath, GMCTilings.stepPath, F05.peelingTime]

/-- **`P2024.Gap4`: nodes of entries are callers of the surface.** -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P2024.Gap4 := by
  intro κ Ω _ x T F L hb c hc _
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB⟩ := P1469.good_set h1 h3 hp
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
  have hR : ∀ᵐ z ∂limitChartMeasure x.primary c bound, P1771.Known (x.primary.limit z.1).tree ∧ ∀ a, P1771.Level (P1771.seen ((x.primary.limit z.1).tree a)) :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (P1771.known_ae h1 h3 hp))
  filter_upwards [P1469.whole_ae h1 h3 hp hc hg hB bound, (ae_allCharts x.primary c _).1 (P1772.cut_limit h1 h3 hb hc) bound, hR, ae_restrict_mem hS,
    (ae_allCharts x.primary c _).1 (P2079.ready_ae h1 h3 hC h9 hb.1 c) bound, (ae_allCharts x.primary c _).1 (P1996.Locates_of h1 h3 κ Ω x hb.1 c) bound]
    with z a1 a2 a3 hz R a5 b i a C ζ τ σ h
  obtain ⟨w, hw⟩ := a1 hz
  obtain ⟨N, -, r⟩ := P1772.late_run (hw.strong hg X.scale) a2
  obtain ⟨l, hl⟩ := a5 b
  change IsRoute C univ (fun k => nodePositive (normalTree ((L.cut c z).2.1 (some b) i) ((L.cut c z).2.2 (some b) i) (a ++ [k])))
    (fun k => nodePerimeter (normalTree ((L.cut c z).2.1 (some b) i) ((L.cut c z).2.2 (some b) i) (a ++ [k]))) ζ
    (nodePath (normalTree ((L.cut c z).2.1 (some b) i) ((L.cut c z).2.2 (some b) i) a)) τ σ at h
  rcases found_all R hl r a3.1 i with h0 | h0
  · rw [h0] at h
    have h2 := h.size 0 (mem_univ _)
    rw [P1771.normal_perimeter] at h2
    change 0 < nodePerimeter (.inl _) at h2
    rw [empty_perimeter] at h2
    exact absurd h2 (lt_irrefl _)
  · exact place_of R.fit (h0 a) h

end CriticalFK.P2195
#check (CriticalFK.P2195.Gap4_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S02.T1_1 → CriticalFK.S08.P5_9 → CriticalFK.P2024.Gap4)
#print axioms CriticalFK.P2195.Gap4_of
