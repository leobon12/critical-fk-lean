import CriticalFK.P1291Finite
import CriticalFK.P1295Plan
import CriticalFK.P659SideSeeds
import CriticalFK.K20Tapes

/-! P1557: covariance of the inherited queries. A query run in the capped disk with the localized
seeds and the same query run in the original map have related callers (`P659.CallerRel`), so all
their descendants have equal volume and equal initial side lengths. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1557
open I01 S03 S08 S48 P656 P659 P559

section seeds
variable {k : ℕ} {x : FiniteSample k} {D : EmbeddedDisk (ST1.representative x.1.1)}
  {J : JoinedDisk D.filling.1 D.filling.2}

theorem occurrence_eq {φ : ℕ → ℕ}
    (hφ : ∀ a, φ (sideNumber (J.interior.dart a)) = sideNumber (D.dart a)) {i : ℕ}
    (hi : i ∈ range fun a => sideNumber (J.interior.dart a)) :
    translatedOccurrence D J i = some (φ i) := by
  unfold translatedOccurrence
  have h : ∃ a, sideNumber (J.interior.dart a) = i := hi
  rw [dite_eq_left h, ← hφ, h.choose_spec]

/-- The reverse direction of `P1118.birth_map`. -/
theorem birth_eq {φ : ℕ → ℕ}
    (hφ : ∀ a, φ (sideNumber (J.interior.dart a)) = sideNumber (D.dart a)) {l v : List ℕ}
    (h : birthMap φ D.blue (range fun a => sideNumber (J.interior.dart a)) l = some v) :
    translatedBirth D J l = some v := by
  obtain ⟨c, l, rfl, hc, hl, hs, hin, rfl⟩ := birthMap_some h
  have hm : ∀ l : List ℕ, (∀ i ∈ l, i ∈ range fun a => sideNumber (J.interior.dart a)) →
      l.mapM (translatedOccurrence D J) = some (l.map φ) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons i l ih =>
      intro h
      rw [List.mapM_cons, occurrence_eq hφ (h i (by simp)), ih fun j hj => h j (by simp [hj])]
      rfl
  refine (ite_eq_left (show c ≤ 1 ∧ 0 = 0 ∧ l ≠ [] ∧ l.Pairwise (· ≤ ·) from
    ⟨hc, rfl, hl, hs⟩)).trans ?_
  rw [hm l hin]
  rfl

theorem loop_cap (hJ : joinedDisk D.filling.2 = some J) :
    translatedLoop D J (physicalLoopKey (ST1.representative J.sample.1) J.anchor) = none := by
  unfold translatedLoop
  split
  · rename_i h
    obtain ⟨a, t, v, ha, ht, -⟩ := h
    exact absurd ht (P1291.cap_off hJ ha)
  · rfl

/-- The capped disk with all its names. -/
theorem side_data (x : FiniteSample k) {D : EmbeddedDisk (ST1.representative x.1.1)}
    {J : JoinedDisk D.filling.1 D.filling.2} (hD : Located D) (hi : Function.Injective D.dart)
    (hJ : joinedDisk D.filling.2 = some J) : ∃ A : SideData D, A.cap = J := by
  have hfit : P1118.Fit D := ⟨P1118.located_exact hD, hi⟩
  have hJ' := P1118.joined_exact hJ
  obtain ⟨φ, hφ⟩ := hfit.names (J := J)
  exact ⟨⟨J, hJ', hD, hi, φ, hφ, P1118.exact_loopMatch (D := J.interior) (E := D) rfl
    (P1118.located_exact (cap_located hJ')) hfit.exact (P1118.joined_injective J) hi⟩, rfl⟩

/-- The localized tape carries every translated coordinate. -/
theorem local_seeds (x : FiniteSample k) {D : EmbeddedDisk (ST1.representative x.1.1)} (A : SideData D) (hJ : joinedDisk D.filling.2 = some A.cap) (q v : SeedKey)
    (h : localKeys A.loopsMap A.births q = some v) :
    localizedDiskSeeds x D A.cap q = x.2 v := by
  unfold localKeys at h
  unfold localizedDiskSeeds
  dsimp only
  split_ifs at h with h0 h1
  · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl' : translatedLoop D A.cap q.2.2 = some l := hl
    have hne : q.2.2 ≠ physicalLoopKey (ST1.representative A.cap.sample.1) A.cap.anchor := by
      intro he; rw [he, loop_cap hJ] at hl'; cases hl'
    rw [ite_eq_left h0, ite_eq_right hne, hl']; rfl
  · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [ite_eq_right h0, ite_eq_left h1, birth_eq A.number hl]; rfl
end seeds

section trees
variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {twist : Bool}
  {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)}

/-- Related callers have related descendants, absent ones included. -/
theorem descend_rel (hM : Marked S twist) (a : List ℕ) : ∀ {c d}, CallerRel S twist c d →
    CallerValid c → CallerValid d → Located c.disk → Located d.disk →
    Option.Rel (fun e f => CallerRel S twist e f ∧ CallerValid e ∧ CallerValid f)
      (descendCaller x c a) (descendCaller y d a) := by
  induction a with
  | nil => exact fun h hv hv' _ _ => .some ⟨h, hv, hv'⟩
  | cons i a ih =>
    intro c d h hv hv' hc hd
    have hi := forall₂_get (children_related hM h hv hv' hc hd) i
    simp only [descendCaller]
    cases hf : (callerChildren x c)[i]? with
    | none =>
      cases hg : (callerChildren y d)[i]? with
      | none => exact .none
      | some g => rw [hf, hg] at hi; cases hi
    | some f =>
      cases hg : (callerChildren y d)[i]? with
      | none => rw [hf, hg] at hi; cases hi
      | some g =>
        rw [hf, hg] at hi
        cases hi with
        | some hfg =>
          exact ih hfg (child_valid hv (List.mem_of_getElem? hf))
            (child_valid hv' (List.mem_of_getElem? hg))
            (child_located hc (List.mem_of_getElem? hf))
            (child_located hd (List.mem_of_getElem? hg))

theorem step_zero (t : ℝ≥0) (u : ℕ → EuclideanSpace ℝ (Fin 2)) : GMCTilings.stepPath t u 0 = u 0 := by
  unfold GMCTilings.stepPath
  split_ifs
  · show GMCTilings.stepFun _ _ 0 = _
    simp [GMCTilings.stepFun]
  · rfl

theorem path_zero (c : FanCaller (ST1.representative x.1.1)) (P : ℝ) :
    callerPath x c P 0 =
      WithLp.toLp 2 ![((callerSplit x c).left : ℝ) / P, ((callerSplit x c).right : ℝ) / P] := by
  unfold callerPath callerSplit
  exact step_zero _ _

theorem node_rel (h : CallerRel S twist c d) (hv : CallerValid c) (hv' : CallerValid d)
    (m m' : ℕ) (P unit : ℝ) :
    nodeArea (.inr (callerNode x c m P unit)) = nodeArea (.inr (callerNode y d m' P unit)) ∧
    P1295.nodePerim (.inr (callerNode x c m P unit)) =
      P1295.nodePerim (.inr (callerNode y d m' P unit)) := by
  constructor
  · have hvol : ∀ F G : Filling, F = G → (diskVolume F.2 : ℝ) = diskVolume G.2 := by
      rintro F _ rfl; rfl
    show ENNReal.ofReal _ = ENNReal.ofReal _
    rw [hvol _ _ h.disks.choose]
  · show callerPath x c P 0 0 + callerPath x c P 0 1 = callerPath y d P 0 0 + callerPath y d P 0 1
    rw [path_zero, path_zero, h.split hv hv']

theorem tree_rel (hM : Marked S twist) (h : CallerRel S twist c d) (hv : CallerValid c)
    (hv' : CallerValid d) (hc : Located c.disk) (hd : Located d.disk) (P unit : ℝ)
    (a : S12.Address) :
    nodeArea (callerTree x c P unit a) = nodeArea (callerTree y d P unit a) ∧
    P1295.nodePerim (callerTree x c P unit a) = P1295.nodePerim (callerTree y d P unit a) := by
  have hr := descend_rel hM a h hv hv' hc hd
  unfold callerTree
  cases he : descendCaller x c a with
  | none =>
    cases hf : descendCaller y d a with
    | none => exact ⟨rfl, rfl⟩
    | some f => rw [he, hf] at hr; cases hr
  | some e =>
    cases hf : descendCaller y d a with
    | none => rw [he, hf] at hr; cases hr
    | some f =>
      rw [he, hf] at hr
      cases hr with
      | some hr => exact node_rel hr.1 hr.2.1 hr.2.2 _ _ P unit
end trees

section query
variable {k : ℕ} (x : FiniteSample k) {D : EmbeddedDisk (ST1.representative x.1.1)}

theorem source_bound (p : ℕ) (r : ℝ) :
    ((cyclicSlot p r).map Fin.val).getD 0 < p ∨ p = 0 := by
  cases h : cyclicSlot p r with
  | none => exact (Nat.eq_zero_or_pos p).symm
  | some i => exact .inl i.isLt

theorem mapQuery_valid (hi : Function.Injective D.dart) (q : DiskEntry) :
    CallerValid (P1295.mapQuery x D q) :=
  ⟨hi, fun _ ht => (List.mem_filter.1 ht).1, source_bound _ _⟩

theorem diskQuery_valid {p : ℕ} {E : Disk p} (J : JoinedDisk p E) (u : Seeds) (q : DiskEntry) :
    CallerValid (x := (J.sample, u)) (diskQueryCaller J u q) :=
  ⟨P1118.joined_injective J, fun _ ht => (List.mem_filter.1 ht).1, source_bound _ _⟩

/-- **One query**: capped disk against original map, at every address, the root included. -/
theorem query_covariant (hD : Located D) (hi : Function.Injective D.dart)
    {J : JoinedDisk D.filling.1 D.filling.2} (hJ : joinedDisk D.filling.2 = some J)
    (q : DiskEntry) (P unit : ℝ) (a : S12.Address) :
    let u := localizedDiskSeeds x D J
    let T := callerTree (J.sample, u) (diskQueryCaller J u q) P unit a
    let T' := callerTree x (P1295.mapQuery x D q) P unit a
    nodeArea T' = nodeArea T ∧ P1295.nodePerim T' = P1295.nodePerim T := by
  obtain ⟨A, rfl⟩ := side_data x hD hi hJ
  have hu := local_seeds x A hJ
  have hM := A.marked _ hu
  have hpos : 0 < D.filling.1 := P1118.joined_pos hJ
  have hdisk : DiskRel (A.across _ hu).rel D A.cap.interior := ⟨rfl, fun a => ⟨a, rfl, rfl⟩⟩
  have hblue : A.cap.interior.blue = (!D.blue ^^ D.blue) := by
    change true = _
    cases D.blue <;> rfl
  have hb := hdisk.boundary (A.across _ hu).number
  refine tree_rel hM ⟨hdisk, hblue, rfl, rfl, rfl, hb, ?_, fun hp =>
    (hM.seeds D A.cap.interior hdisk hblue hp).2⟩ (mapQuery_valid x hi q)
    (diskQuery_valid A.cap _ q) hD (cap_located A.exact) P unit a
  show A.cap.interior.boundary.filter _ = (D.boundary.filter _).map _
  rw [hb, List.filter_map]
  congr 1
  refine List.filter_congr fun t _ => ?_
  simp only [Function.comp_apply, idxOf_map_perm]
end query

/-- The payload of an inherited entry is the query tree of its disk (all addresses). -/
theorem payload_tree {x : PalmSample} {c : FiniteChartCode} {b : Fin c.blocks} {P : ℝ}
    {m : MosaicMarks} {i : ℕ} {d} (h : P1291.Inherited c b x P m i d) (r : LocalReading c b)
    (q : ℕ) : payloadTree (actualBlockPair c b x P m r).2 i (q + 1) =
      diskQueryTree d.disk.filling.2 (actualBlockSeeds c b x P m i) P (pairAreaUnit P)
        (diskEntryQuery q) := by
  have h1 : payloadTree (actualBlockPair c b x P m r).2 i (q + 1) =
      diskQueryTree (blockDiskAt (actualBlockAtom c b x P m) i).1.2
        (actualBlockSeeds c b x P m i) P (pairAreaUnit P) (diskEntryQuery q) := by
    have h0 : ∀ v : ℕ × ℕ, v = (i, q + 1) → (match v.2 with
        | 0 => diskFreshTree (blockDiskAt (actualBlockAtom c b x P m) v.1).1.2
          (actualBlockSeeds c b x P m v.1) P (pairAreaUnit P)
        | j+1 => diskQueryTree (blockDiskAt (actualBlockAtom c b x P m) v.1).1.2
          (actualBlockSeeds c b x P m v.1) P (pairAreaUnit P) (diskEntryQuery j)) =
        diskQueryTree (blockDiskAt (actualBlockAtom c b x P m) i).1.2
          (actualBlockSeeds c b x P m i) P (pairAreaUnit P) (diskEntryQuery q) := by
      rintro v rfl; rfl
    exact h0 _ (Nat.unpair_pair i (q + 1))
  have h2 : ∀ F : S08.Filling, F = d.disk.filling → ∀ u, diskQueryTree F.2 u P (pairAreaUnit P)
      (diskEntryQuery q) = diskQueryTree d.disk.filling.2 u P (pairAreaUnit P) (diskEntryQuery q) := by
    rintro F rfl u; rfl
  rw [h1, h2 _ h.filling]

theorem inherited_covariant {x : PalmSample} {c : FiniteChartCode} {b : Fin c.blocks} {P : ℝ}
    {m : MosaicMarks} {i : ℕ} {d} (h : P1291.Inherited c b x P m i d) (r : LocalReading c b)
    (q : ℕ) {a : S12.Address} (ha : a ≠ []) :
    let T := payloadTree (actualBlockPair c b x P m r).2 i (q + 1) a
    let T' := callerTree x.2.1 (P1295.mapQuery x.2.1 d.disk (diskEntryQuery q)) P (pairAreaUnit P) a
    nodeArea T = nodeArea T' ∧ P1295.nodePerim T = P1295.nodePerim T' := by
  intro T T'
  have hT : T = diskQueryTree d.disk.filling.2 (actualBlockSeeds c b x P m i) P (pairAreaUnit P)
      (diskEntryQuery q) a := congrFun (payload_tree h r q) a
  cases hJ : joinedDisk d.disk.filling.2 with
  | none =>
    have hp : d.disk.filling.1 = 0 := by
      by_contra hn
      obtain ⟨J, hJ', -⟩ := P1342.joined_exists _ (Nat.pos_of_ne_zero hn) d.disk.filling.2
      rw [hJ] at hJ'; cases hJ'
    have h1 : T = .inl () := by rw [hT]; unfold diskQueryTree; simp only [hJ]; rfl
    have h2 : T' = .inl () := by
      obtain ⟨j, a, rfl⟩ := List.exists_cons_of_ne_nil ha
      have hz := children_zero (x := x.2.1)
        (mapQuery_valid x.2.1 h.good.1.1 (diskEntryQuery q)) hp
      show callerTree _ _ _ _ _ = _
      unfold callerTree
      simp only [descendCaller, hz, List.getElem?_nil, Option.bind_none]
    rw [h1, h2]; exact ⟨rfl, rfl⟩
  | some J =>
    have hs : actualBlockSeeds c b x P m i = localizedDiskSeeds x.2.1 d.disk J := by
      exact K20.seeds_disk h.disk hJ
    have h1 : T = callerTree (J.sample, localizedDiskSeeds x.2.1 d.disk J)
        (diskQueryCaller J (localizedDiskSeeds x.2.1 d.disk J) (diskEntryQuery q)) P
        (pairAreaUnit P) a := by
      rw [hT, hs]; unfold diskQueryTree callerTree; simp only [hJ]
      cases descendCaller (J.sample, localizedDiskSeeds x.2.1 d.disk J)
        (diskQueryCaller J (localizedDiskSeeds x.2.1 d.disk J) (diskEntryQuery q)) a <;> rfl
    have hq := query_covariant x.2.1 h.good.2 h.good.1.1 hJ (diskEntryQuery q) P (pairAreaUnit P) a
    rw [h1]
    exact ⟨hq.1.symm, hq.2.symm⟩

theorem Gap1_of : CriticalFK.P1295.Gap1 := by
  intro _ Ω _ p F L hL c _ b bound j
  have hp := hL.1
  have hbit : ∀ᵐ z ∂finiteChartMeasure p c bound j, (p.finite j z.1).2.2.2 = false := by
    have h : ∀ᵐ ω ∂p.law, (p.finite j ω).2.2.2 = false := by
      have h := P1311.start_bit (p.scale j)
      rw [← (hp.1.2.1 j).2.2] at h
      exact ae_of_ae_map (hp.1.2.1 j).2.1.aemeasurable h
    have : SFinite mosaicMarkLaw := by
      have : IsProbabilityMeasure seedsLaw := P657.seeds_probability
      unfold mosaicMarkLaw; infer_instance
    exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  filter_upwards [hbit, P1291.chart_realized p hp c bound j] with z hz hr i d hd hf q a ha
  exact inherited_covariant (P1291.entry_inherited hz hr hd hf) (F j c b) q ha

#print axioms Gap1_of
end CriticalFK.P1557
