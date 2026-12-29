import CriticalFK.P1492Walk
import CriticalFK.P1487
import CriticalFK.P506Final
import CriticalFK.P580Transfer
import CriticalFK.P574Locality

/-! P1492: the states of an executed segment are a walk, and the drawn curve runs in the exposed pieces. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The kind of step `u`; a default after the end. -/
def stp (T : SegmentTrace) (u : ℕ) : F14.Step := (T.steps[u]?.map Prod.fst).getD (.face .left [])

theorem mkWalk {T : SegmentTrace} {S C : ℕ → EmbeddedDisk M} (h0 : (S 0).filling.1 = T.perimeter)
    (geo : ∀ u ≤ T.steps.length, DiskGeometry (S u))
    (step : ∀ u x, T.steps[u]? = some x → EmbeddedStep (S u) x.1 (C u) (S (u+1))) :
    Walk M T.steps.length S C (stp T) T.height T.floor := by
  have hx : ∀ u < T.steps.length, ∃ x, T.steps[u]? = some x ∧ stp T u = x.1 := fun u hu =>
    ⟨_, List.getElem?_eq_getElem hu, by simp [stp, List.getElem?_eq_getElem hu]⟩
  have a1 : ∀ u < T.steps.length, T.height (u+1) = T.height u + lft (stp T u) := fun u hu => by
    obtain ⟨x, h1, h2⟩ := hx u hu
    rw [h2]; exact height_succ T h1
  have a2 : ∀ u < T.steps.length, T.floor (u+1) = T.floor u - if (stp T u).side = .right then (stp T u).increment else 0 := fun u hu => by
    obtain ⟨x, h1, h2⟩ := hx u hu
    rw [h2]; exact floor_succ T h1
  have a3 : ∀ u < T.steps.length, EmbeddedStep (S u) (stp T u) (C u) (S (u+1)) := fun u hu => by
    obtain ⟨x, h1, h2⟩ := hx u hu
    rw [h2]; exact step u x h1
  refine ⟨geo, fun u => ?_, a3, a1, a2⟩
  induction u with
  | zero =>
    intro _
    rw [h0]; simp [SegmentTrace.height, SegmentTrace.floor, SegmentTrace.path]
  | succ u ih =>
    intro hu
    have e := (step_facts (geo u (by omega)) (a3 u hu)).2.1
    rw [e, ih (by omega), a1 u hu, a2 u hu]
    unfold lft
    cases (stp T u).side <;> simp <;> ring

/-! ### The executed segment -/

theorem reroot_flags {C C' : EmbeddedDisk M} {i : ℕ} (h : EmbeddedReroot C C' i) : C'.flags = C.flags := by
  by_cases h0 : C.filling.1 = 0
  · have he := h.2.2.2
    rw [ite_eq_left h0] at he; rw [he]
  · obtain ⟨e, h1, h2, -⟩ := reroot_dart h h0
    have key : C'.triangles = C.triangles := by
      ext q
      unfold EmbeddedDisk.triangles
      simp only [← P1284.not_slot_iff]
      constructor
      · rintro ⟨a, ha, t, ht, hq⟩
        exact ⟨e a, fun h => ha ((h2 a).1 h), t, (h1 a).symm.trans ht, hq⟩
      · rintro ⟨a, ha, t, ht, hq⟩
        refine ⟨e.symm a, fun h => ha ?_, t, ?_, hq⟩
        · have := (h2 (e.symm a)).2 h; rwa [e.apply_symm_apply] at this
        · rw [h1, e.apply_symm_apply, ht]
    unfold EmbeddedDisk.flags; rw [key]

theorem reroot_zero {C C' : EmbeddedDisk M} (h : EmbeddedReroot C C' 0) : C.filling = C'.filling := by
  obtain ⟨A, h1, h2⟩ := reroot_is h
  rw [h1]; exact congrArg (Sigma.mk C'.filling.1) (P503.isReroot_unique (reroot_refl A) h2)

/-- The exposed piece of a step; a last polygon which is a point is left out. -/
def expoE (T C E : EmbeddedDisk M) : Set (FlagSphere M.1.val) :=
  (⋃ t ∈ T.flags \ (C.flags ∪ E.flags), range (flagInclusion M.1.val t)) ∪ T.slotTrace 0 ∪ {x | 0 < E.filling.1 ∧ x ∈ E.slotTrace 0}

/-- The next state of the segment is an embedded step, and the region of the curve is the exposed piece. -/
theorem split_step {c : F14.DiskCode} {T U : EmbeddedDisk M} (h : retainedEmbedding c T = some U) :
    ∃ C, EmbeddedStep T c.step C U ∧ Represents c.detached C.filling ∧ advanceRegion c T ⊆ expoE T C U := by
  have h' := h
  unfold retainedEmbedding at h
  obtain ⟨q, hq, hU⟩ := Option.bind_eq_some_iff.1 h
  have hs := embeddedSplit_certificate hq
  have reg : ∀ C : EmbeddedDisk M, C.flags ∪ U.flags ⊆ q.1.flags ∪ q.2.flags → advanceRegion c T ⊆ expoE T C U := by
    intro C hC
    unfold advanceRegion
    rw [hq, h']
    rintro x ((hx | hx) | hx)
    · obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hx
      exact .inl (.inl (mem_iUnion₂.2 ⟨t, ⟨ht.1, fun h => ht.2 (hC h)⟩, hx⟩))
    · exact .inl (.inr hx)
    · right
      change x ∈ ((boundaryDart U.filling.2 0).map (fun a => tutteSideTrace M (U.dart a))).getD ∅ at hx
      cases hb : boundaryDart U.filling.2 0 with
      | none => rw [hb] at hx; exact hx.elim
      | some b =>
        rw [hb] at hx
        exact ⟨pos_of_dart b, by rw [slotTrace_some hb]; exact hx⟩
  cases c with
  | point => exact (hs.2.2.2.2).elim
  | bridge a b =>
    obtain ⟨-, -, -, -, ha, hb, D₀, hr, he⟩ := hs
    have pa := P503.represents_perimeter ha
    have pb := P503.represents_perimeter hb
    simp only [F14.DiskCode.step, F14.DiskCode.detached]
    split_ifs at hr ⊢ with hab
    · obtain rfl : q.2 = U := by simpa [hab] using hU
      exact ⟨D₀, ⟨pa.trans hr.1, he⟩, reroot_zero hr ▸ ha, reg _ (by rw [← reroot_flags hr])⟩
    · obtain rfl : q.1 = U := by simpa [hab] using hU
      exact ⟨q.2, ⟨pb, D₀, by rwa [pa] at hr, he⟩, hb, reg _ (union_comm _ _).subset⟩
  | ring p s runs a b =>
    obtain ⟨-, -, -, -, ha, hb, E₀, hr, he⟩ := hs
    have pb := P503.represents_perimeter hb
    obtain rfl : q.2 = U := by simpa using hU
    exact ⟨q.1, ⟨E₀, by rwa [pb] at hr, he⟩, ha, reg _ subset_rfl⟩

theorem run_get (p : ℕ) (t : ℕ) : ∀ (c : F14.DiskCode) (i : ℕ), i < (F14.runSegment p t c).word.length →
    (F14.runSegment p t c).word[i]? = some ((F14.DiskCode.retained^[i]) c).step ∧
      (F14.runSegment p t c).fillings[i]? = some ((F14.DiskCode.retained^[i]) c).detached := by
  induction t with
  | zero => intro c i hi; simp [F14.runSegment] at hi
  | succ t ih =>
    intro c i hi
    by_cases hb : F14.InBand p c.perimeter ∧ c ≠ .point
    · simp only [F14.runSegment, ite_eq_left hb, F14.SegmentOutput.prepend, List.length_cons] at hi ⊢
      cases i with
      | zero => exact ⟨rfl, rfl⟩
      | succ i =>
        have := ih c.retained i (by omega)
        simpa only [List.getElem?_cons_succ, Function.iterate_succ_apply] using this
    · simp [F14.runSegment, ite_eq_right hb] at hi

theorem tip_slot (T : EmbeddedDisk M) : T.tip ∈ T.slotTrace 0 := by
  unfold EmbeddedDisk.tip EmbeddedDisk.slotTrace
  cases h : boundaryDart T.filling.2 0 with
  | none =>
    change _ ∈ ({T.tip} : Set _)
    unfold EmbeddedDisk.tip; rw [h]; rfl
  | some a => exact sideOrigin_mem_trace M _

section Segment
variable {red : Bool} {p : ℕ} {D : Disk p} {J : JoinedDisk p D} {coins : ℕ → Bool}

/-- The states of the segment. -/
def st (red : Bool) (J : JoinedDisk p D) (coins : ℕ → Bool) (u : ℕ) : EmbeddedDisk (representative J.sample.1) :=
  (Coloured.segmentAt red J coins)[u]?.getD (Coloured.interiorAt red J)

theorem chain_at {X : Type*} {k : ℕ} (f : ℕ → ℝ → X) {u : ℕ} (hu : u < k) (hg : ∀ i, i+1 < k → f i 1 = f (i+1) 0)
    {v : ℝ} (hv : v ∈ Icc (u : ℝ) (u+1)) : ∃ s ∈ Icc (0:ℝ) 1, clampedChain k f v = f u s ∧ (v = u → s = 0) ∧ (v = u+1 → s = 1) := by
  have hk : (u : ℝ) + 1 ≤ k := by exact_mod_cast hu
  have h0 : (0:ℝ) ≤ u := Nat.cast_nonneg u
  have e1 : max 0 (min (k:ℝ) v) = v := by rw [min_eq_right (hv.2.trans hk), max_eq_right (h0.trans hv.1)]
  simp only [clampedChain, e1]
  rcases lt_or_eq_of_le hv.2 with h | h
  · have e2 : ⌊v⌋₊ = u := (Nat.floor_eq_iff (h0.trans hv.1)).2 ⟨hv.1, h⟩
    rw [e2, min_eq_left (by omega)]
    exact ⟨v-u, ⟨by linarith [hv.1], by linarith⟩, rfl, fun h => by linarith, fun h => by linarith⟩
  · have e2 : ⌊v⌋₊ = u+1 := by rw [h]; exact_mod_cast Nat.floor_natCast (u+1)
    rw [e2]
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, fun h' => by linarith, fun _ => rfl⟩
    by_cases hk' : u + 1 < k
    · rw [min_eq_left (by omega), h, hg u hk']; congr 1; push_cast; ring
    · rw [min_eq_right (by omega), show k-1 = u by omega, h]; congr 1; ring

theorem st_eq {u : ℕ} (hu : u < (Coloured.segmentAt red J coins).length) (T : EmbeddedDisk (representative J.sample.1)) :
    (Coloured.segmentAt red J coins)[u]?.getD T = st red J coins u := list_default_irrelevant _ _ hu _ _

/-- **The executed segment is a walk, and its curve runs in the exposed pieces.** -/
theorem segment_walk (hp0 : 0 < p) (hJ : Coloured.ExactAt red J) (hp : (diskCode D coins).perimeter = p) :
    ∃ C : ℕ → EmbeddedDisk (representative J.sample.1), st red J coins 0 = Coloured.interiorAt red J ∧
      Walk (representative J.sample.1) (balancedTrace (diskCode D coins)).steps.length (st red J coins) C
        (stp (balancedTrace (diskCode D coins))) (balancedTrace (diskCode D coins)).height (balancedTrace (diskCode D coins)).floor ∧
      (∀ u x, (balancedTrace (diskCode D coins)).steps[u]? = some x → (C u).filling = x.2) ∧
      (∀ u < (balancedTrace (diskCode D coins)).steps.length, ∀ v ∈ Icc (u : ℝ) (u+1), Coloured.curveAt red J coins v ∈
        J.place '' expoE (st red J coins u) (C u) (st red J coins (u+1))) ∧
      0 < (balancedTrace (diskCode D coins)).steps.length ∧
      ∀ u ≤ (balancedTrace (diskCode D coins)).steps.length, Coloured.curveAt red J coins u = J.place (st red J coins u).tip := by
  have henc := encodes_of_perimeter_pos D coins (by omega)
  have gI := P1257.Initial.Gap1_of red p D J hJ
  obtain ⟨hl, hcont, hdraw, -⟩ := segment_realized_of_finite P1257.Initial.Gap1_of P1282.Gap2_of P1283.Gap3_of P1284.Gap4_of
    P1285.Gap5_of P1286.Gap6_of P1287.Gap7_of P1288.Gap8_of red hp0 J hJ coins hp
  obtain ⟨-, hs⟩ := P1288.trace P1282.Gap2_of P1283.Gap3_of P1284.Gap4_of p (F14.segmentBudget p) (diskCode D coins) (Coloured.interiorAt red J) henc.1 henc.2.1 gI
  set c := diskCode D coins with hc
  set T := balancedTrace c with hT
  have hW : T.steps.length = (F14.runSegment p (F14.segmentBudget p) c).word.length := by
    rw [hT, P574.trace_length]; simp only [S19.balancedSegment, hp]
  have hL : (Coloured.segmentAt red J coins).length = T.steps.length + 1 := by rw [hl, hT, P574.trace_length]
  have h00 : st red J coins 0 = Coloured.interiorAt red J := by
    unfold st Coloured.segmentAt; rw [P1288.segment_head]; rfl
  have hs' : ∀ i < T.steps.length, DiskGeometry (st red J coins i) ∧ DiskGeometry (st red J coins (i+1)) ∧
      retainedEmbedding ((F14.DiskCode.retained^[i]) c) (st red J coins i) = some (st red J coins (i+1)) := by
    intro i hi
    obtain ⟨A, B, hA, hB, -, gA, gB, hr, -⟩ := hs i (by change i+1 < (Coloured.segmentAt red J coins).length; omega)
    have eA : st red J coins i = A := by unfold st Coloured.segmentAt; rw [hA]; rfl
    have eB : st red J coins (i+1) = B := by unfold st Coloured.segmentAt; rw [hB]; rfl
    rw [eA, eB]; exact ⟨gA, gB, hr⟩
  have hword : ∀ i < T.steps.length, (F14.runSegment p (F14.segmentBudget p) c).word[i]? = some ((F14.DiskCode.retained^[i]) c).step ∧
      (F14.runSegment p (F14.segmentBudget p) c).fillings[i]? = some ((F14.DiskCode.retained^[i]) c).detached := fun i hi =>
    run_get p _ c i (by omega)
  have hsteps : ∀ i < T.steps.length, T.steps[i]? = some (((F14.DiskCode.retained^[i]) c).step, dec ((F14.DiskCode.retained^[i]) c).detached) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hword i hi
    have : T.steps = (F14.runSegment p (F14.segmentBudget p) c).word.zip ((F14.runSegment p (F14.segmentBudget p) c).fillings.map dec) := by
      rw [hT]; simp only [balancedTrace, S19.balancedSegment, hp]; rfl
    rw [this, List.getElem?_zip_eq_some]
    exact ⟨h1, by rw [List.getElem?_map, h2]; rfl⟩
  have hch : ∀ u, ∃ C, u < T.steps.length → EmbeddedStep (st red J coins u) ((F14.DiskCode.retained^[u]) c).step C (st red J coins (u+1)) ∧
      Represents ((F14.DiskCode.retained^[u]) c).detached C.filling ∧
      advanceRegion ((F14.DiskCode.retained^[u]) c) (st red J coins u) ⊆ expoE (st red J coins u) C (st red J coins (u+1)) := fun u => by
    by_cases hu : u < T.steps.length
    · obtain ⟨C, h⟩ := split_step (hs' u hu).2.2
      exact ⟨C, fun _ => h⟩
    · exact ⟨st red J coins 0, fun h => (hu h).elim⟩
  choose C hC using hch
  have hpos : 0 < T.steps.length := by
    by_contra h0
    have : (Coloured.segmentAt red J coins).length = 1 := by omega
    obtain ⟨-, hlong, -⟩ := P1288.Gap8_of P1282.Gap2_of P1283.Gap3_of P1284.Gap4_of _ _ p (F14.segmentBudget p)
      c (Coloured.interiorAt red J) henc.1 henc.2.1 gI
    have := hlong (by unfold F14.segmentBudget; omega) (by rw [hp]; constructor <;> omega)
      (by intro he; simp [he, F14.DiskCode.perimeter] at hp; omega)
    change 1 < (Coloured.segmentAt red J coins).length at this
    omega
  have hdr : ∀ i < T.steps.length, DrawsAdvance J ((F14.DiskCode.retained^[i]) c) (st red J coins i) (st red J coins (i+1))
      (advanceCode J ((F14.DiskCode.retained^[i]) c) (st red J coins i) (st red J coins (i+1))) := by
    intro i hi
    have := hdraw i (by omega)
    simp only at this
    rwa [st_eq (by omega), st_eq (by omega)] at this
  let f : ℕ → ℝ → Sphere := fun i => polygonalPoint J.sample (J.place (st red J coins i).tip)
          (advanceCode J ((F14.DiskCode.retained^[i]) c) (st red J coins i) (st red J coins (i+1)))
  have hcur : ∀ u < T.steps.length, ∀ v ∈ Icc (u:ℝ) (u+1), ∃ s ∈ Icc (0:ℝ) 1, Coloured.curveAt red J coins v = f u s ∧
      (v = u → s = 0) ∧ (v = u+1 → s = 1) := by
    intro u hu v hv
    let f' : ℕ → ℝ → Sphere := fun i =>
        let T := (Coloured.segmentAt red J coins)[i]?.getD (Coloured.interiorAt red J)
        let U := (Coloured.segmentAt red J coins)[i+1]?.getD T
        polygonalPoint J.sample (J.place T.tip)
          (advanceCode J ((F14.DiskCode.retained^[i]) (diskCode D coins)) T U)
    have ef : ∀ i < T.steps.length, f' i = f i := fun i hi => by
      simp only [f', f]
      rw [st_eq (by omega), st_eq (by omega)]
    have hk : (Coloured.segmentAt red J coins).length - 1 = T.steps.length := by omega
    obtain ⟨s, h1, h2, h3⟩ := chain_at f' hu (fun i hi => by
      rw [ef i (by omega), ef (i+1) hi]
      exact (hdr i (by omega)).2.2.1.trans (hdr (i+1) hi).2.1.symm) hv
    refine ⟨s, h1, ?_, h3⟩
    rw [← ef u hu, ← h2]
    have : Coloured.curveAt red J coins v = Coloured.pointAt red J coins v := by
      simp only [Coloured.curveAt, dite_eq_left hcont, ContinuousMap.coe_mk]
    rw [this, segmentPoint_eq_chain, hk]
  refine ⟨C, h00, mkWalk ?_ ?_ ?_, ?_, ?_, hpos, ?_⟩
  · rw [h00]; exact (P503.represents_perimeter henc.2.1).symm
  · intro u hu
    rcases Nat.lt_or_ge u T.steps.length with h | h
    · exact (hs' u h).1
    · obtain rfl : u = T.steps.length - 1 + 1 := by omega
      exact (hs' _ (by omega)).2.1
  · intro u x hx
    have hu : u < T.steps.length := (List.getElem?_eq_some_iff.1 hx).1
    rw [hsteps u hu] at hx; cases hx
    exact (hC u hu).1
  · intro u x hx
    have hu : u < T.steps.length := (List.getElem?_eq_some_iff.1 hx).1
    rw [hsteps u hu] at hx; cases hx
    exact (dec_eq (hC u hu).2.1).symm
  · intro u hu v hv
    obtain ⟨s, h1, h2, -⟩ := hcur u hu v hv
    rw [h2]
    exact image_mono (hC u hu).2.2 ((hdr u hu).2.2.2 ⟨⟨s, h1⟩, rfl⟩)
  · intro u hu
    rcases Nat.lt_or_ge u T.steps.length with h | h
    · obtain ⟨s, h1, h2, h3, -⟩ := hcur u h u ⟨le_rfl, by linarith⟩
      rw [h2, h3 rfl]; exact (hdr u h).2.1
    · obtain ⟨k, hk⟩ : ∃ k, T.steps.length = k+1 := ⟨T.steps.length - 1, by omega⟩
      obtain rfl : u = k + 1 := by omega
      obtain ⟨s, h1, h2, -, h3⟩ := hcur k (by omega) ((k+1 : ℕ) : ℝ) ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [h2, h3 (by push_cast; ring)]; exact (hdr k (by omega)).2.2.1

end Segment

end CriticalFK.P1492
