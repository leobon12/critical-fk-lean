import CriticalFK.P1929Unique
import CriticalFK.P1288
import CriticalFK.P1282Lifting
import CriticalFK.P1283

/-! P1929: the balanced segment and the drawn balanced trace run through the same polygons. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1929
open I01 S03 ST1 P490 P506 P579 P1487

variable {n : ℕ+} {M : ST1.Decorated n}

theorem reroot_flags {D E : EmbeddedDisk M} {i : ℕ} (hD : DiskGeometry D) (h : EmbeddedReroot D E i) : E.flags = D.flags := by
  by_cases h0 : D.filling.1 = 0
  · have h4 := h.2.2.2
    rw [ite_eq_left h0] at h4
    rw [h4]
  · obtain ⟨e, h1, -, -⟩ := reroot_dart h h0
    have hE := (P1284.reroot_inheritance n M D E i h hD).1
    ext u
    rw [(good hE).flags_iff, (good hD).flags_iff]
    exact ⟨fun ⟨a, ha⟩ => ⟨e a, (h1 a).symm.trans ha⟩, fun ⟨a, ha⟩ => ⟨e.symm a, by rw [h1, e.apply_symm_apply, ha]⟩⟩

/-- The chosen splitting of a code is the drawn step of the code, and its region is the exposed part. -/
theorem split_step {c : F14.DiskCode} {T U : EmbeddedDisk M} (hT : DiskGeometry T) (hU : retainedEmbedding c T = some U) :
    ∃ C, EmbeddedStep T c.step C U ∧ advanceRegion c T ⊆ expo T C U := by
  obtain ⟨⟨D, E⟩, hs⟩ : ∃ q, embeddedSplit c T = some q := by
    cases hs : embeddedSplit c T with
    | none => simp [retainedEmbedding, hs] at hU
    | some q => exact ⟨q, rfl⟩
  have hc := P506.embeddedSplit_certificate hs
  suffices h : ∃ C, EmbeddedStep T c.step C U ∧ C.flags ∪ U.flags = D.flags ∪ E.flags by
    obtain ⟨C, h1, h2⟩ := h
    refine ⟨C, h1, ?_⟩
    simp only [advanceRegion, hs, hU, Option.bind_some, expo, h2]
    refine union_subset_union_right _ ?_
    unfold EmbeddedDisk.slotTrace
    cases boundaryDart U.filling.2 0 with
    | none => exact empty_subset _
    | some a => exact subset_rfl
  cases c with
  | point => exact hc.2.2.2.2.elim
  | bridge a b =>
    obtain ⟨-, -, -, -, hA, hB, A₀, hre, hE⟩ := hc
    change Represents a D.filling at hA
    change Represents b E.filling at hB
    change EmbeddedReroot A₀ D _ at hre
    change EmbeddedBridge T.rootState A₀ E at hE
    have ha := P503.represents_perimeter hA
    have hb := P503.represents_perimeter hB
    have hf := reroot_flags (bridge_cut hT hE).2.1.gC hre
    have hU' : (if a.perimeter ≤ b.perimeter then E else D) = U := by simpa [retainedEmbedding, hs] using hU
    simp only [F14.DiskCode.step]
    split_ifs at hU' hre ⊢ with hab
    · subst hU'
      exact ⟨A₀, ⟨ha.trans hre.1, hE⟩, by rw [hf]⟩
    · subst hU'
      exact ⟨E, ⟨hb, A₀, ha ▸ hre, hE⟩, union_comm _ _⟩
  | ring p s runs a b =>
    obtain ⟨-, -, -, -, hA, hB, E₀, hre, hE⟩ := hc
    change Represents b E.filling at hB
    have hb := P503.represents_perimeter hB
    have hU' : E = U := by simpa [retainedEmbedding, hs] using hU
    subst hU'
    exact ⟨D, ⟨E₀, hb ▸ hre, hE⟩, rfl⟩

theorem segment_lengths (p t : ℕ) : ∀ c, (F14.runSegment p t c).fillings.length = (F14.runSegment p t c).word.length + 1 := by
  induction t with
  | zero => intro c; rfl
  | succ t ih =>
    intro c
    simp only [F14.runSegment]
    split_ifs
    · simp only [F14.SegmentOutput.prepend, List.length_cons, ih]
    · rfl

theorem segment_word (p t : ℕ) : ∀ c i g, (F14.runSegment p t c).word[i]? = some g → g = ((F14.DiskCode.retained^[i]) c).step := by
  induction t with
  | zero => intro c i g h; simp [F14.runSegment] at h
  | succ t ih =>
    intro c i g h
    simp only [F14.runSegment] at h
    split_ifs at h
    · cases i with
      | zero => simpa [F14.SegmentOutput.prepend] using h.symm
      | succ i => exact ih _ i g (by simpa [F14.SegmentOutput.prepend] using h)
    · simp at h

/-- The states of a segment. -/
def seg (c : F14.DiskCode) (T : EmbeddedDisk M) (i : ℕ) : EmbeddedDisk M :=
  (embeddedSegment c.perimeter (F14.segmentBudget c.perimeter) c T)[i]?.getD T

theorem along {c : F14.DiskCode} {T : EmbeddedDisk M} (hc : c.WellFormed) (h : Represents c T.filling) (hT : DiskGeometry T) :
    let N := (S19.balancedSegment c).word.length
    let G := drawTrace (balancedTrace c) T
    (embeddedSegment c.perimeter (F14.segmentBudget c.perimeter) c T).length = N + 1 ∧ G.trace.steps.length = N ∧
    (∀ u ≤ N, (G.state u).tip = (seg c T u).tip) ∧
    ∀ u < N, DiskGeometry (seg c T u) ∧ DiskGeometry (seg c T (u+1)) ∧
      retainedEmbedding ((F14.DiskCode.retained^[u]) c) (seg c T u) = some (seg c T (u+1)) ∧
      advanceRegion ((F14.DiskCode.retained^[u]) c) (seg c T u) ⊆ G.exposed u ∩ T.cell := by
  intro N G
  obtain ⟨h1, h2⟩ := P1288.trace P1282.Gap2_of P1283.Gap3_of P1284.Gap4_of c.perimeter (F14.segmentBudget c.perimeter) c T hc h hT
  have h2 : ∀ u < N, DiskGeometry (seg c T u) ∧ DiskGeometry (seg c T (u+1)) ∧
      retainedEmbedding ((F14.DiskCode.retained^[u]) c) (seg c T u) = some (seg c T (u+1)) ∧
      advanceRegion ((F14.DiskCode.retained^[u]) c) (seg c T u) ⊆ T.cell := by
    intro u hu
    obtain ⟨A, B, hA, hB, -, k1, k2, k3, k4⟩ := h2 u (by rw [h1]; exact Nat.succ_lt_succ hu)
    simp only [seg, hA, hB, Option.getD_some]
    exact ⟨k1, k2, k3, k4⟩
  have hs : G.trace.steps.length = N := by
    change (List.zip _ (List.map _ _)).length = _
    rw [List.length_zip, List.length_map]
    have := segment_lengths c.perimeter (F14.segmentBudget c.perimeter) c
    exact min_eq_left ((Nat.le_succ N).trans_eq this.symm)
  obtain ⟨-, r2, -, r4⟩ := run_facts _ T _ (balancedTrace c) hT (runs_segment c.perimeter (F14.segmentBudget c.perimeter) c T.filling h)
  change G.state 0 = T at r2
  change ∀ u x, G.trace.steps[u]? = some x → DiskGeometry (G.state u) ∧ (G.child u).filling = x.2 ∧
    EmbeddedStep (G.state u) x.1 (G.child u) (G.state (u+1)) at r4
  have r4 : ∀ u < N, DiskGeometry (G.state u) ∧
      EmbeddedStep (G.state u) ((F14.DiskCode.retained^[u]) c).step (G.child u) (G.state (u+1)) := by
    intro u hu
    have hx := List.getElem?_eq_getElem (hs.symm ▸ hu : u < G.trace.steps.length)
    obtain ⟨k1, -, k2⟩ := r4 u _ hx
    have k3 := segment_word _ _ c u _ (List.getElem?_zip_eq_some.1 hx).1
    exact ⟨k1, k3 ▸ k2⟩
  have hsim : ∀ u ≤ N, Sim (seg c T u) (G.state u) := by
    intro u
    induction u with
    | zero =>
      intro _
      rw [r2, seg, P1288.segment_head]
      exact Sim.refl T
    | succ u ih =>
      intro hu
      obtain ⟨k1, -, k3, -⟩ := h2 u hu
      obtain ⟨C, h5, -⟩ := split_step k1 k3
      exact (step_sim k1 (r4 u hu).1 (ih (by omega)) h5 (r4 u hu).2).2
  refine ⟨h1, hs, fun u hu => (hsim u hu).tip, fun u hu => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := h2 u hu
  obtain ⟨C, h5, h6⟩ := split_step k1 k3
  obtain ⟨h7, h8⟩ := step_sim k1 (r4 u hu).1 (hsim u hu.le) h5 (r4 u hu).2
  refine ⟨k1, k2, k3, subset_inter ?_ k4⟩
  change _ ⊆ expo (G.state u) (G.child u) (G.state (u+1))
  rw [(hsim u hu.le).expo h7 h8]
  exact h6

end CriticalFK.P1929
