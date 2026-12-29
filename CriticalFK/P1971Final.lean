import CriticalFK.P1971Pieces

/-! P1971: births, lists and codes agree under the two tapes; `P1920.Gap1`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1971
open I01 S03 S08 S48 P656 P659 P873 P865 P1920 P564 P1404
open P1302 (callers entered readsTarget codeOf CallerCode setTape stopStep childStep targetIndex chartCode)
open P1596 (theCode code_some code_length)
open H22 (Shows poolLen)

theorem Twin.pool {c : FiniteChartCode} {x : PalmSample} {u : Seeds} {D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1)}
    {a : S12.Address} {d d'} (T : Twin c x u D a d d') : d'.poolKey = d.poolKey := by
  cases hf : d.fresh with
  | false => rw [T.same (.inl hf)]
  | true =>
    obtain ⟨E, b, h1⟩ := fresh_form T.old hf
    obtain ⟨F, b', h2⟩ := fresh_form (x := setTape x u) T.new (T.fresh.trans hf)
    have h3 := T.disk
    have e1 : d.poolKey = d.disk.key := by rw [h1]; rfl
    have e2 : d'.poolKey = d'.disk.key := by rw [h2]; rfl
    rw [e1, e2, h3]

theorem fresh_rim {x : PalmSample} {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (hf : d.fresh = true) :
    d.originalRim.length = d.disk.boundary.length := by
  obtain ⟨E, b, rfl⟩ := fresh_form hd hf
  simp [freshCaller]

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {w : Tape M} {u : Seeds}
  {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {D : Bool → EmbeddedDisk (ST1.representative M)}
  (S : Setting c P m (tapeAt M t w) u D)
include S

theorem birth_new {a : S12.Address} (ha : a ∈ callers c) :
    poolBirth (tapeAt M t (w.1, u)) a = poolBirth (tapeAt M t w) a := by
  obtain ⟨d, d', T⟩ := twin S ha
  rw [poolBirth_eq T.old, poolBirth_eq (x := tapeAt M t (w.1, u)) T.new]
  refine congrArg (fun o : Option ℕ => a.take (o.getD a.length)) (List.find?_congr fun j _ => ?_)
  have hj : a.take j ∈ callers c := by
    by_cases h : a.take j = []
    · rw [h]; exact blue_used S.whole
    · obtain ⟨r, hr, h1⟩ := P1596.mem_callers.1 ha
      exact P1596.mem_callers.2 ⟨r, hr, P1596.mem_ancestors.2
        ⟨(List.take_prefix _ _).trans (P1596.mem_ancestors.1 h1).1, .inl h⟩⟩
  obtain ⟨e, e', B⟩ := twin S hj
  rw [B.old, show mosaicCaller (tapeAt M t (w.1, u)) (a.take j) = some e' from B.new, T.pool]
  exact congrArg (fun k : List ℕ => decide (k = d.poolKey)) B.pool

theorem index_new {a : S12.Address} (ha : a ∈ callers c) (h : Shows c a (poolBirth (tapeAt M t w) a)) :
    targetPoolIndex (tapeAt M t (w.1, u)) a = targetPoolIndex (tapeAt M t w) a := by
  obtain ⟨d, T, h1, -⟩ := view S ha h
  rw [← P1598.index_eq T.old, ← P1598.index_eq (x := tapeAt M t (w.1, u)) T.new]
  exact h1

theorem marks_new : chartMarkKeys (tapeAt M t (w.1, u)) c.key.requests = chartMarkKeys (tapeAt M t w) c.key.requests := by
  unfold chartMarkKeys
  refine congrArg List.dedup ?_
  simp only [List.flatMap]
  refine congrArg List.flatten (List.map_congr_left fun r hr => ?_)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  split
  · rfl
  · rfl
  · rename_i h1 h2
    obtain ⟨h3, h4⟩ := request_reads hi (fun h => h1 _ h) (fun s v h => h2 s v h)
    unfold callerMarkKeys
    rw [birth_new S h3, index_new S h3 (.inl h4)]

theorem code_new : finiteChartCode (tapeAt M t (w.1, u)) P c.key.requests m c.groups =
    finiteChartCode (tapeAt M t w) P c.key.requests m c.groups := by
  have hi : chartInterface (tapeAt M t (w.1, u)) P c.key.requests m = chartInterface (tapeAt M t w) P c.key.requests m := by
    funext q
    have key : ∀ x : PalmSample, chartInterface x P c.key.requests m q =
        (((finiteMosaicPieces x P c.key.requests m)[q.1]?).map (P536.port q)).getD [] := by
      intro x
      unfold chartInterface
      cases (finiteMosaicPieces x P c.key.requests m)[q.1]? <;> rfl
    rw [key, key]
    exact soft_port (all_soft S) q
  unfold finiteChartCode transportRows chartKey
  simp only [hi, marks_new S]

theorem whole_new : H22.Whole c P m (tapeAt M t (w.1, u)) := by
  obtain ⟨⟨-, h2⟩, ⟨h3, h4, h5, -⟩, ⟨h6, h7⟩, h8, h9⟩ := S.whole
  have R := all_soft S
  suffices h : P1300.SidesBalanced c P (tapeAt M t (w.1, u)) m ∧ P1300.NoGap (finiteMosaicPieces (tapeAt M t (w.1, u)) P c.key.requests m) ∧
      P1751.Closed c P m (tapeAt M t (w.1, u)) ∧ H22.Tight (P1751.piecesOf c P m (tapeAt M t (w.1, u))) from
    ⟨⟨admissible_new S, (code_new S).trans h2⟩, ⟨h.1, h4, h.2.1, h.2.2.1, h.2.2.2, h9⟩, h.2.2.1, h.2.2.2, h9⟩
  refine ⟨?_, ?_, ⟨h6, ?_⟩, ?_⟩
  · intro p' hp' e he s runs hr
    obtain ⟨p, hp, h⟩ := rel_mem R hp'
    exact h3 p hp e (h.events ▸ he) s runs hr
  · intro p' hp' h0
    obtain ⟨p, hp, h⟩ := rel_mem R hp'
    rw [h.first] at h0
    obtain ⟨q, hq, e1, e2, e3⟩ := h5 p hp h0
    obtain ⟨q', hq', g⟩ := rel_mem' R hq
    exact ⟨q', hq', by rw [g.request, h.request]; exact e1, by rw [g.request]; exact e2, by rw [g.last, h.first]; exact e3⟩
  · intro p' hp' hj
    obtain ⟨p, hp, h⟩ := rel_mem R hp'
    rw [h.request] at hj ⊢
    rw [h.first]
    have := h7 p hp hj
    rwa [← entered_same S] at this
  · intro p' hp' hj
    obtain ⟨p, hp, h⟩ := rel_mem R hp'
    rw [h.request] at hj
    obtain ⟨q, hq, e1, e2⟩ := h8 p hp hj
    obtain ⟨q', hq', g⟩ := rel_mem' R hq
    exact ⟨q', hq', by rw [g.request, h.request]; exact e1, by rw [g.last, h.first]; exact e2⟩

theorem stop_new (a : S12.Address) : stopStep c (tapeAt M t (w.1, u)) P m a = stopStep c (tapeAt M t w) P m a := by
  have key : ∀ x : PalmSample, stopStep c x P m a =
      (((((finiteMosaicPieces x P c.key.requests m).map fun p : MosaicPiece x => (p.request.address, p.last)).filter
        fun q : S12.Address × ℕ => q.1 = a).map fun q : S12.Address × ℕ => q.2) ++ (entered c x a).map (· + 1)).foldr max 0 := by
    intro x
    unfold stopStep
    rw [List.filter_map, List.map_map]
    rfl
  rw [key, key, show entered c (tapeAt M t (w.1, u)) a = entered c (tapeAt M t w) a from entered_same S a]
  rw [P659.forall₂_map_eq (all_soft S) (fun p : MosaicPiece (tapeAt M t w) => (p.request.address, p.last))
    (fun p : MosaicPiece (tapeAt M t (w.1, u)) => (p.request.address, p.last)) fun p p' h => by rw [h.request, h.last]]

theorem chart_new : chartCode c (tapeAt M t (w.1, u)) P m = chartCode c (tapeAt M t w) P m := by
  refine Prod.ext rfl (List.map_congr_left fun a ha => ?_)
  obtain ⟨d, d', T⟩ := twin S ha
  rw [stop_new S, show entered c (tapeAt M t (w.1, u)) a = entered c (tapeAt M t w) a from entered_same S a,
    T.old, show mosaicCaller (tapeAt M t (w.1, u)) a = some d' from T.new]
  obtain ⟨f, g1, g2, -⟩ := S.shown a ha
  obtain rfl := Option.some.inj (T.step.symm.trans g1)
  have hl : (theCode c (tapeAt M t w) P m a).steps.length = stopStep c (tapeAt M t w) P m a := by
    rw [code_some T.old, code_length]
    have := stop_le S.whole a
    rw [mosaicTrace, T.old] at this
    exact min_eq_left this
  rw [hl, code_some T.old] at g2
  exact congrArg some g2

theorem pool_len (b : S12.Address) : poolLen c (tapeAt M t (w.1, u)) b = poolLen c (tapeAt M t w) b := by
  unfold H22.poolLen
  refine congrArg (List.foldr max 0) (List.filterMap_congr fun a ha => ?_)
  rw [birth_new S ha]
  split_ifs with h
  · rw [index_new S ha (h.1.symm ▸ h.2)]
  · rfl

theorem pool_new {b : S12.Address} (hb : b ∈ callers c) : H22.pool c (tapeAt M t (w.1, u)) b = H22.pool c (tapeAt M t w) b := by
  by_cases h : poolBirth (tapeAt M t w) b = b
  · obtain ⟨d, d', T⟩ := twin S hb
    have hn : mosaicCaller (tapeAt M t (w.1, u)) b = some d' := T.new
    have hf := (birth_iff S.whole hb).2 h
    have hf' : d.fresh = true := (freshAt_eq T.old).symm.trans hf
    obtain ⟨f, g1, -, -, g2⟩ := S.shown b hb
    obtain rfl := Option.some.inj (T.step.symm.trans g1)
    rw [P1920.pool_some T.old h, P1920.pool_some hn ((birth_new S hb).trans h)]
    refine congrArg some (Prod.ext ?_ ?_)
    · change P1751.rimLen (tapeAt M t (w.1, u)) b = P1751.rimLen (tapeAt M t w) b
      rw [P1751.rimLen, P1751.rimLen, T.old, hn]
      change d'.originalRim.length = d.originalRim.length
      rw [fresh_rim T.old hf', fresh_rim (x := tapeAt M t (w.1, u)) hn (T.fresh.trans hf'), T.disk]
    · refine Eq.trans ?_ (g2 hf)
      change poolOf c (tapeAt M t (w.1, u)) b = _
      rw [poolOf, hn, pool_len S]; rfl
  · unfold H22.pool
    rw [birth_new S hb, ite_eq_right h, ite_eq_right h]

theorem full_new : H22.full c P m (tapeAt M t (w.1, u)) = H22.full c P m (tapeAt M t w) :=
  Prod.ext (chart_new S) (List.map_congr_left fun _ hb => pool_new S hb)

omit S in
theorem both {x : PalmSample} {D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1)} (S : Setting c P m x u D) :
    H22.Whole c P m (setTape x u) ∧ H22.full c P m (setTape x u) = H22.full c P m x := by
  obtain ⟨k, ⟨⟨M, a⟩, w⟩, t⟩ := x
  exact ⟨whole_new (w := (a, w)) S, full_new (w := (a, w)) S⟩

omit S in
/-- **One map, two tapes.** -/
theorem Gap1_of : CriticalFK.P1920.Gap1 := by
  intro c _ _ P _ m x u hx hb hA hu hT
  obtain ⟨D, hD, hS⟩ := hT
  exact both ⟨hx, hb, hA, hu, hD, hS⟩

end CriticalFK.P1971
#print axioms CriticalFK.P1971.Gap1_of
