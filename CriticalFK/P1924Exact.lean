import CriticalFK.P1924Count
import CriticalFK.P1923Birth
import CriticalFK.P1921Main
import CriticalFK.P874

/-! P1924: exact form of what the callers of a whole chart pay: one factor for each recorded source and target, the ratio of the
partition functions, and one factor for each caller which is cut off by a designated jump. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1924
open I01 P1302 P1598 P1921

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The callers which are no roots. -/
def kids (c : FiniteChartCode) : Finset S12.Address := (callers c).toFinset.filter fun b => b ≠ [] ∧ b ≠ [0]

theorem mem_kids {b : S12.Address} : b ∈ kids c ↔ b ∈ callers c ∧ b ≠ [] ∧ b ≠ [0] := by simp [kids]

/-- The step at which a caller is cut off. -/
def born (x : PalmSample) (b : S12.Address) : Σ _ : S12.Address, ℕ := ⟨b.dropLast, (childStep x b).getD 0⟩

theorem born_spec (G : St c P m x) {b : S12.Address} (hb : b ∈ kids c) :
    born x b ∈ (Pl c x P m).filter (Ent c x) ∧ (stepAt c x (born x b).1 (born x b).2).1.child = perim x b 0 ∧
      ∃ d e, mosaicCaller x b = some d ∧ (mosaicTrace x (born x b).1)[(born x b).2]? = some e ∧ d.disk = e.child := by
  obtain ⟨h0, h1, h2⟩ := mem_kids.1 hb
  obtain ⟨d, hd⟩ := G.caller h0
  obtain ⟨u, hu⟩ := P1596.child_of h1 h2
  obtain ⟨l, e, h4, h5, h6⟩ := P1597.childStep_child (x := x) (a := b.dropLast) (s := u) (by rw [← hu]; exact hd)
  rw [← hu] at h4
  have hb' : born x b = ⟨b.dropLast, l⟩ := by simp [born, h4]
  have hE : l ∈ entered c x b.dropLast := P1596.mem_entered.2 ⟨b, h0, ⟨h1, h2, rfl⟩, h4⟩
  rw [hb']
  refine ⟨Finset.mem_filter.2 ⟨mem_Pl.2 ⟨P1596.drop_mem h0 h1 h2, P1597.entered_lt hE⟩, hE⟩, ?_, d, e, hd, h5, h6⟩
  rw [stepAt_eq h5]
  change e.step.child = _
  rw [(trace_step h5 ⟨0, S03.pointDisk⟩).2.2, ← h6]
  simp [perim, mosaicState, hd]

theorem born_inj (G : St c P m x) : Set.InjOn (born x) (kids c) := by
  intro b hb b' hb' h
  obtain ⟨-, -, d, e, h1, h2, h3⟩ := born_spec G hb
  obtain ⟨-, -, d', e', h1', h2', h3'⟩ := born_spec G hb'
  rw [h, h2'] at h2
  cases h2
  exact caller_unique G.real (mem_kids.1 hb).1 (mem_kids.1 hb').1 h1 h1' (by rw [h3, h3'])

theorem born_image (G : St c P m x) : (Pl c x P m).filter (Ent c x) = (kids c).image (born x) := by
  ext ⟨a, l⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hE : l ∈ entered c x a := (Finset.mem_filter.1 h).2
    obtain ⟨b, hb, ⟨h1, h2, h3⟩, h4⟩ := P1596.mem_entered.1 hE
    exact Finset.mem_image.2 ⟨b, mem_kids.2 ⟨hb, h1, h2⟩, by simp [born, h3, h4]⟩
  · obtain ⟨b, hb, h1⟩ := Finset.mem_image.1 h
    rw [← h1]; exact (born_spec G hb).1

/-- **The number of designated jumps is syntax.** -/
theorem jumps_eq (G : St c P m x) : nJ c x P m = (kids c).card := by
  have : (Pl c x P m).filter (Jmp c x P m) = (Pl c x P m).filter (Ent c x) :=
    Finset.filter_congr fun p hp => (G.entered_iff (mem_Pl.1 hp).1).symm
  rw [nJ, this, born_image G, Finset.card_image_of_injOn (born_inj G)]

/-- What the entered steps pay. -/
theorem entered_prod (G : St c P m x) : ∏ a ∈ (callers c).toFinset, ∏ t ∈ Finset.range (stopStep c x P m a), entW c x a t =
    ∏ b ∈ kids c, ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f (perim x b 0)) := by
  rw [Finset.prod_sigma']
  have h : ∀ p ∈ Pl c x P m, entW c x p.1 p.2 =
      if Ent c x p then ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f (stepAt c x p.1 p.2).1.child) else 1 :=
    fun p _ => by unfold entW Ent; split_ifs <;> rfl
  refine (Finset.prod_congr rfl h).trans ?_
  rw [← Finset.prod_filter, born_image G, Finset.prod_image (born_inj G)]
  exact Finset.prod_congr rfl fun b hb => by rw [(born_spec G hb).2.1]

/-- Recorded sources and read targets. -/
def srcs (c : FiniteChartCode) : Finset S12.Address := (callers c).toFinset.filter fun a => (a, 0) ∈ c.key.marks
def tgts (c : FiniteChartCode) : Finset S12.Address := (callers c).toFinset.filter fun a => readsTarget c a

theorem marks_le (hx : c.Realized x P m) : c.key.marks.length ≤ (srcs c).card + (tgts c).card := by
  have hn : c.key.marks.Nodup := by rw [marks_eq hx]; exact List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup hn]
  have hsub : c.key.marks.toFinset ⊆ (srcs c).image (fun a => (a, 0)) ∪
      (tgts c).image fun a => (poolBirth x a, (targetPoolIndex x a).getD 0 + 1) := by
    rintro ⟨b, n⟩ hb
    have hb := List.mem_toFinset.1 hb
    obtain ⟨a, ha, h1, h2, h3⟩ := mark_source hx hb
    rcases h3 with h3 | ⟨j, h3, h4⟩
    · dsimp only at h2 h3
      subst h3
      obtain ⟨d, hd, -⟩ := P1923.read_caller hx h1
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (h2 ▸ (birth_data hx ha hd).1), hb⟩, rfl⟩)
    · dsimp only at h2 h4
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨List.mem_toFinset.2 ha, h1⟩, by rw [h3, h2, h4]; rfl⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le))

/-- Size, last perimeter and rim of the birth of one caller. -/
def three (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) : ℕ × ℕ × ℕ :=
  (perim x a 0, (restOf c x P m a).1, if readsTarget c a then perim x (poolBirth x a) 0 else perim x a 0)

theorem target_eq (G : St c P m x) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (E : List ℕ) (L : ℕ) (p : Bool) :
    ((codeOf x.2.1 d L E p (decide (readsTarget c a))).target.map (·.1)) =
      if readsTarget c a then some (perim x (poolBirth x a) 0) else none := by
  by_cases h : readsTarget c a
  · obtain ⟨j, hj⟩ := P1923.index_some G.real h
    have h1 := index_eq hd
    rw [hj] at h1
    simp only [codeOf, h, decide_true, ite_true, h1, Option.map_some, birth_perim G.real ha hd]
  · simp [codeOf, h]

theorem sizes_eq (G : St c P m x) : P1751.callerSizes c P m x =
    (callers c).flatMap fun a => [(three c x P m a).1, (three c x P m a).2.1, (three c x P m a).2.2] := by
  unfold P1751.callerSizes chartCode
  rw [List.flatMap_map]
  refine List.flatMap_congr fun a ha => ?_
  obtain ⟨d, hd⟩ := G.caller ha
  have h1 := target_eq G ha hd (entered c x a) (stopStep c x P m a) (decide ((a,0) ∈ c.key.marks))
  have h2 : (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))).rest = restOf c x P m a := by
    unfold restOf; rw [hd]; rfl
  simp only [hd, Option.map_some, Option.getD_some, h1, h2, code_size hd, three]
  split_ifs <;> rfl

theorem flat_at {α : Type*} (g : α → ℕ × ℕ × ℕ) : ∀ (l : List α) (i : ℕ) (a : α), l[i]? = some a →
    (l.flatMap fun a => [(g a).1, (g a).2.1, (g a).2.2])[3*i]? = some (g a).1 ∧
    (l.flatMap fun a => [(g a).1, (g a).2.1, (g a).2.2])[3*i+1]? = some (g a).2.1 ∧
    (l.flatMap fun a => [(g a).1, (g a).2.1, (g a).2.2])[3*i+2]? = some (g a).2.2
  | [], i, a, h => by simp at h
  | b :: l, 0, a, h => by
    have : b = a := by simpa using h
    subst this; simp
  | b :: l, i+1, a, h => by
    have := flat_at g l i a (by simpa using h)
    simpa [show 3 * (i+1) = 3*i + 3 by ring, show 3*i+3+1 = 3*i+1+3 by ring, show 3*i+3+2 = 3*i+2+3 by ring] using this

/-- What one caller pays besides its jumps. -/
def pays (c : FiniteChartCode) (a : S12.Address) (n : ℕ × ℕ × ℕ) : ℝ≥0∞ :=
  (if (a, 0) ∈ c.key.marks then (n.1 : ℝ≥0∞)⁻¹ else 1) * (if readsTarget c a then (n.2.2 : ℝ≥0∞)⁻¹ else 1) *
    ENNReal.ofReal (S03.f n.2.1 / S03.f n.1)

theorem source_fresh' (G : St c P m x) {a : S12.Address} (h : (a, 0) ∈ c.key.marks) {d} (hd : mosaicCaller x a = some d) : d.fresh = true := by
  obtain ⟨b, hb, -, h1, -⟩ := mark_source G.real h
  obtain ⟨d', hd'⟩ := G.caller hb
  obtain ⟨h2, D, e, h3, -⟩ := birth_data G.real hb hd'
  change a = _ at h1
  rw [← h1, hd] at h3
  cases h3; rfl

theorem frame_eq (G : St c P m x) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) :
    P1751.frameMass (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))) =
      pays c a (three c x P m a) * ∏ t ∈ Finset.range (stopStep c x P m a), entW c x a t := by
  set o := codeOf x.2.1 d (stopStep c x P m a) (entered c x a) (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a)) with ho
  have h1 : o.steps = (List.range (stopStep c x P m a)).map (stepAt c x a) := by
    refine List.ext_getElem? fun l => ?_
    rw [ho, code_steps hd]
    split_ifs with hl
    · obtain ⟨e, h2⟩ := G.step_get ha hl
      rw [List.getElem?_map, List.getElem?_range hl, Option.map_some, stepAt_eq h2, h2]; rfl
    · rw [List.getElem?_eq_none]; simp; omega
  have h2 : o.rest = restOf c x P m a := by unfold restOf; rw [hd]; rfl
  have h3 : o.entered = entered c x a := rfl
  have h4 : o.size = perim x a 0 := code_size hd
  have h5 : o.source.isSome = decide ((a,0) ∈ c.key.marks) := by
    by_cases h : (a,0) ∈ c.key.marks
    · simp [ho, codeOf, h, source_fresh' G h hd]
    · simp [ho, codeOf, h]
  have h6 : (o.target.map fun q => (q.1 : ℝ≥0∞)⁻¹).getD 1 =
      if readsTarget c a then (perim x (poolBirth x a) 0 : ℝ≥0∞)⁻¹ else 1 := by
    have := target_eq G ha hd (entered c x a) (stopStep c x P m a) (decide ((a,0) ∈ c.key.marks))
    rw [show o.target.map (fun q => (q.1 : ℝ≥0∞)⁻¹) = (o.target.map (·.1)).map fun n : ℕ => (n : ℝ≥0∞)⁻¹ by rw [Option.map_map]; rfl, this]
    split_ifs <;> rfl
  have key : ∀ (g : Item × ℕ → ℝ≥0∞) (n : ℕ), ((((List.range n).map (stepAt c x a)).zipIdx).map g).prod =
      ∏ t ∈ Finset.range n, g (stepAt c x a t, t) := by
    intro g n
    rw [← range_prod]
    congr 1
    refine List.ext_getElem? fun l => ?_
    by_cases hl : l < n
    · simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_range hl, Option.map_some, Nat.zero_add]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have h7 : ∏ t ∈ Finset.range (stopStep c x P m a), (if (stepAt c x a t, t).2 ∈ entered c x a then
      ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f (stepAt c x a t, t).1.1.child) else 1) =
      ∏ t ∈ Finset.range (stopStep c x P m a), entW c x a t := rfl
  unfold P1751.frameMass
  rw [h1, h2, h3, h4, h5, h6, key, h7]
  simp only [pays, three, decide_eq_true_eq]
  split_ifs <;> rfl

/-- **All callers.** -/
theorem frames_eq (G : St c P m x) : ((chartCode c x P m).2.map fun q => (q.map P1751.frameMass).getD 1).prod =
    (∏ a ∈ (callers c).toFinset, pays c a (three c x P m a)) * ∏ b ∈ kids c, ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f (perim x b 0)) := by
  unfold chartCode
  dsimp only
  rw [List.map_map, list_callers, ← entered_prod G, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a ha => ?_
  have ha := List.mem_toFinset.1 ha
  obtain ⟨d, hd⟩ := G.caller ha
  simp only [Function.comp_apply, hd, Option.map_some, Option.getD_some]
  exact frame_eq G ha hd

/-- The central ring is the blue root. -/
theorem blue_root (G : St c P m x) (hb : 0 < palmBlue x) : [] ∈ callers c ∧ perim x [] 0 = palmBlue x := by
  have h : ([] : S12.Address) ∈ callers c := by
    obtain ⟨j, hj, -⟩ := G.central_tiles.cover 0 (by rw [central_length]; exact hb)
    obtain ⟨t, u, h⟩ := (Finset.mem_filter.1 hj).2
    have h1 := List.mem_of_getElem? (c_spec j).1
    rw [h] at h1
    exact List.mem_dedup.2 (List.mem_flatMap.2 ⟨_, h1, self_ancestor _⟩)
  refine ⟨h, ?_⟩
  obtain ⟨d, hd⟩ := G.caller h
  obtain ⟨pair, hp, he⟩ := Option.bind_eq_some_iff.mp hd
  have he : d = freshCaller x.2.1 pair.1 true := (Option.some.inj he).symm
  rw [← (P874.central_split x hp).2.1]
  simp [perim, mosaicState, hd, he, freshCaller]

theorem live_blue (h : H22.Live c P m x) : 0 < palmBlue x := by
  have h1 : ∃ y ∈ H22.cls c P m x, 0 < palmBlue y := by
    by_contra hn
    refine h.2 (measure_mono_null (fun y hy => ?_) (P874.window_ae P))
    exact fun h2 => hn ⟨y, hy, h2.1⟩
  obtain ⟨y, hy, hb⟩ := h1
  have h2 := congrArg (fun o : H22.FullCode => o.1.1.length) hy.2
  change (centralRuns y).length = (centralRuns x).length at h2
  rw [central_length, central_length] at h2
  omega

/-- Numbers of runs, and the discrepancy, read from the key. -/
theorem slice_read (hx : c.Realized x P m) (i : P1299.Nuis c) :
    ((actualChunkRuns x P c.key.requests m i.1.val).length : ℝ) / P = P1299.chunkScale c (P1299.keyPair c P (rawChartKey c x P m)).1 i ∧
    (((actualChunkRuns x P c.key.requests m i.1.val).sum : ℝ) - (actualChunkRuns x P c.key.requests m i.1.val).length) / Real.sqrt P =
      (P1299.keyPair c P (rawChartKey c x P m)).2 i := by
  have hmem : S12.CoordinateKey.outer i.1.val ∈ c.key.schema.first :=
    List.mem_append_left _ (List.mem_filter.2 ⟨P532.outer_mem (mosaicRequests c.key.requests) i.1, rfl⟩)
  have hlt := List.idxOf_lt_length_of_mem hmem
  have h0 := chunk_count (c := c) (x := x) (P := P) (m := m) i.1.val
  constructor
  · unfold P1299.chunkScale P1299.keyPair keyScales
    dsimp only
    rw [dite_eq_left (show c.key.schema.first.idxOf (.outer i.1.val) < c.firsts from hlt)]
    congr 1
    have h1 : (rawChartKey c x P m).2.2.1 ⟨c.key.schema.first.idxOf (.outer i.1.val), hlt⟩ =
        mosaicFirstValue x P c.key.requests m (.outer i.1.val) := by
      simp only [rawChartKey, chartCoordinates]
      have h2 : c.key.schema.first[c.key.schema.first.idxOf (.outer i.1.val)] = S12.CoordinateKey.outer i.1.val := List.getElem_idxOf hlt
      simp only [Fin.getElem_fin, h2]
    rw [h1, h0]
    simp only [mosaicFirstValue]
    cases pieceWithChunk (finiteMosaicPieces x P c.key.requests m) i.1.val <;> simp
  · have h1 := P1117.chunk_discrepancy hx i.1
    rw [← h0] at h1
    unfold P1299.keyPair keyNuisance
    dsimp only
    rw [dite_eq_left i.1.isLt]
    congr 1
    have h2 : (rawChartKey c x P m).2.1 i.1 = (chartCoordinates c.key x P m).e i.1 := by
      simp only [rawChartKey, i.2, ite_false]
    rw [show (⟨i.1.val, i.1.isLt⟩ : Fin c.key.schema.chunks) = i.1 from rfl, h2, ← h1]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

/-- Without a kept head the key factor is 1. -/
theorem bias_one (h : ¬ ∃ j, c.chunkRetained j ∧ P1751.IsHead c j.val) (k : RawChartKey c) : P1402.keyBias c k = 1 := by
  unfold P1402.keyBias
  refine Finset.prod_eq_one fun b _ => ?_
  have : headBias (compiledLayout c b) (k.1 b).1.1 = 1 := by
    unfold headBias
    refine Finset.prod_eq_one fun i _ => ite_eq_right fun hi => h ⟨(compiledLayout c b).chunks[i], ⟨b, List.getElem_mem _⟩, ?_⟩
    exact of_decide_eq_true (List.mem_filter.1 hi).2
  rw [this]; rfl

#print axioms frames_eq
#print axioms slice_read
end CriticalFK.P1924
