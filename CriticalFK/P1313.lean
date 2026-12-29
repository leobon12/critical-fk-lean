import CriticalFK.P552Plan
import CriticalFK.P874Cell

/-! P1313: protected coverage passes to every realization sequence whose
macroscopic record converges. A cell which meets the inner compact infinitely
often has its limit cell inside the protected set, hence its index is in the
group of the patch; the cells of an admissible mosaic cover every flag. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1313
open I01 S03

section flags
variable {n : ℕ+} {M : ST1.Decorated n}

/-- The flag occurs, in one of its two orientations, in the side list. -/
def Reads (l : List (TutteSide M)) (t : ST1.Flag n) : Prop :=
  ∃ a ∈ l, t = sideFlag M false a ∨ t = sideFlag M true a

theorem Reads.mono {l l' : List (TutteSide M)} {t : ST1.Flag n} (h : Reads l t)
    (hl : ∀ a ∈ l, a ∈ l') : Reads l' t := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, hl a ha, h⟩

theorem reads_of_triangle {l : List (TutteSide M)} {t u : ST1.Flag n}
    (hu : Sum.inl u ∈ l) (h : triangleOf M u = triangleOf M t) : Reads l t := by
  refine ⟨_, hu, ?_⟩
  rcases P874.triangle_flags h with h | h
  · exact Or.inl (by simpa [sideFlag] using h)
  · exact Or.inr (by simpa [sideFlag] using h)

theorem mem_diskDarts {p : ℕ} : (D : Disk p) → ∀ a : DiskDart D, a ∈ diskDarts D
  | .inl _ => fun a => Fin.elim0 a
  | .inr T => fun a => by
      obtain ⟨i, b⟩ := (a : ST1.Dart T.1)
      refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      cases b
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)

theorem disk_reads {D : EmbeddedDisk M} {t : ST1.Flag n}
    (h : ST1.flagInclusion M.1.val t P874.centre ∈ D.cell) :
    Reads D.sides t ∧ range (ST1.flagInclusion M.1.val t) ⊆ D.cell := by
  rcases h with (h | h) | h
  · obtain ⟨u, hu, p, hp⟩ := mem_iUnion₂.mp h
    rw [← (P874.centre_flag hp.symm).2]
    refine ⟨?_, fun y hy => Or.inl (Or.inl (mem_iUnion₂.mpr ⟨u, hu, hy⟩))⟩
    obtain ⟨a, -, v, hv, hvu⟩ := hu
    refine reads_of_triangle (u := v) ?_ hvu
    rw [← hv]
    exact List.mem_map_of_mem (mem_diskDarts _ a)
  · obtain ⟨a, ha⟩ := mem_iUnion.mp h
    exact (P874.trace_centre ha).elim
  · have h1 := (P874.centre_flag h.2).1
    have h2 : ∀ i : Fin 3, ∃ j, ST1.barycentric (ST1.triangleCorner i) j = 0 := by
      intro i
      fin_cases i
      · exact ⟨1, by simp [P489.bary_corner]⟩
      · exact ⟨0, by simp [P489.bary_corner]⟩
      · exact ⟨0, by simp [P489.bary_corner]⟩
    obtain ⟨j, hj⟩ := h2 (if D.blue then 0 else 2)
    rw [h1] at hj
    exact (P874.centre_pos j hj).elim

theorem slice_reads {r : RingPanel M} {lo hi : ℕ} {t : ST1.Flag n}
    (h : ST1.flagInclusion M.1.val t P874.centre ∈ r.slice lo hi) :
    Reads (r.sides lo hi) t ∧ range (ST1.flagInclusion M.1.val t) ⊆ r.slice lo hi := by
  obtain ⟨u, hu, p, hp⟩ := mem_iUnion₂.mp h
  rw [← (P874.centre_flag hp.symm).2]
  refine ⟨?_, fun y hy => mem_iUnion₂.mpr ⟨u, hu, hy⟩⟩
  obtain ⟨i, h1, h2, v, hv, huv⟩ := hu
  refine reads_of_triangle (u := v) ?_ huv.symm
  refine List.mem_map_of_mem (List.mem_filterMap.mpr ⟨i, ?_, hv⟩)
  simp [h1, h2]

theorem active_centre {z : PeelState M} {t : ST1.Flag n} :
    ST1.flagInclusion M.1.val t P874.centre ∉ activeEdgeTrace z := by
  intro h
  obtain ⟨a, _, ha⟩ := mem_iUnion₂.mp h
  exact P874.trace_centre ha

end flags

/-- A flag whose centre lies in the cell of a valid piece lies wholly in this
cell and occurs in the raw word of the piece. -/
theorem piece_reads {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}
    {p : MosaicPiece x} (hv : p.Valid P q m) {t : ST1.Flag (ST4.size x.1)}
    (h : ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre ∈ p.cell) :
    Reads p.sides t ∧
      range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ p.cell := by
  have hb := hv.2.1
  unfold MosaicPiece.cell at h ⊢
  unfold MosaicPiece.sides
  split at h <;> rename_i hq <;> simp only [hq]
  · exact h.elim
  · exact slice_reads h
  · exact slice_reads h
  · exact slice_reads h
  · cases ha : p.after with
    | none => simp [ha] at h
    | some z => simp only [ha, Option.map_some, Option.getD_some] at h ⊢; exact disk_reads h
  · obtain ⟨i, h⟩ := mem_iUnion.mp h
    have hz : ∃ z, p.eventBefore i = some z := by
      unfold MosaicPiece.eventBefore
      split_ifs with h0
      · exact Option.isSome_iff_exists.mp hb
      · have : i.val - 1 < p.events.length := by omega
        exact ⟨_, by rw [List.getElem?_eq_getElem this]; rfl⟩
    obtain ⟨z, hz⟩ := hz
    have key : Reads (z.activeSides ++
          (match (p.events.get i).step with
            | .bridge _ _ => []
            | .face _ _ => (facePanel x.2.1 z (p.events.get i)).sides 0
                (facePanel x.2.1 z (p.events.get i)).outer) ++ (p.events.get i).child.sides) t ∧
        range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆
          (p.events.get i).child.cell ∪ exposedOperation x.2.1 z (p.events.get i) := by
      rcases h with h | h
      · obtain ⟨h1, h2⟩ := disk_reads h
        exact ⟨h1.mono fun a ha => List.mem_append_right _ ha, fun y hy => Or.inl (h2 hy)⟩
      · rw [hz] at h
        change _ ∈ exposedOperation x.2.1 z (p.events.get i) at h
        unfold exposedOperation at h ⊢
        cases hs : (p.events.get i).step with
        | bridge a b => rw [hs] at h; exact (active_centre h).elim
        | face a b =>
          rw [hs] at h
          rcases h with h | h
          · obtain ⟨h1, h2⟩ := slice_reads h
            exact ⟨h1.mono fun a ha => List.mem_append_left _ (List.mem_append_right _ ha),
              fun y hy => Or.inr (Or.inl (h2 hy))⟩
          · exact (active_centre h).elim
    refine ⟨key.1.mono fun a ha => List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩,
      fun y hy => mem_iUnion.mpr ⟨i, ?_⟩⟩
    · rw [hz]
      exact ha
    · rw [hz]
      exact key.2 hy
  · cases ha : p.before with
    | none => simp [ha] at h
    | some z =>
      simp only [ha, Option.map_some, Option.getD_some] at h
      exact (active_centre h).elim

/-- Every whole flag lies in the cell of one piece and occurs in its raw word. -/
theorem sides_cover {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks}
    (ha : finiteMosaicAdmissible x P h m) (t : ST1.Flag (ST4.size x.1)) :
    ∃ i < (mosaicRequests h).length, ∃ p, (finiteMosaicPieces x P h m)[i]? = some p ∧
      Reads p.sides t ∧
      range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆ p.cell := by
  have hu := ha.2.2.2.1 ▸ mem_univ
    (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre)
  obtain ⟨p, hp, hc⟩ := mem_iUnion₂.mp hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  refine ⟨i, by simpa [finiteMosaicPieces] using hi, _, List.getElem?_eq_getElem hi,
    piece_reads (ha.2.1 _ hp) hc⟩

section sets
variable {X : Type*} [PseudoEMetricSpace X]

/-- Pointwise convergence of distance readers keeps the sets away from a
compact which the limit set does not meet. -/
theorem eventually_disjoint {A : ℕ → Set X} {C K : Set X} (hC : IsClosed C) (hK : IsCompact K)
    (hd : Disjoint C K)
    (ht : ∀ y, Tendsto (fun n => Metric.infEDist y (A n)) atTop (𝓝 (Metric.infEDist y C))) :
    ∀ᶠ n in atTop, Disjoint (A n) K := by
  refine hK.induction_on (p := fun s => ∀ᶠ n in atTop, Disjoint (A n) s) (by simp)
    (fun s t hst h => h.mono fun n hn => hn.mono_right hst)
    (fun s t hs ht => (hs.and ht).mono fun n hn => disjoint_union_right.mpr hn) ?_
  intro y hy
  have hpos : 0 < Metric.infEDist y C := by
    rw [pos_iff_ne_zero]
    intro h0
    have := Metric.mem_closure_iff_infEDist_zero.mpr h0
    rw [hC.closure_eq] at this
    exact disjoint_left.mp hd this hy
  obtain ⟨ε, h0, hε⟩ := exists_between hpos
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.eball_mem_nhds y h0), ?_⟩
  filter_upwards [(ht y).eventually (lt_mem_nhds hε)] with n hn
  refine disjoint_left.mpr fun x hx hxy => ?_
  have h1 := Metric.infEDist_le_edist_of_mem (x := y) hx
  rw [Metric.mem_eball, edist_comm] at hxy
  exact absurd (hn.trans_le h1) (not_lt.mpr hxy.le)

end sets

theorem upperLimit_closed (A : ℕ → Set ST1.Sphere) : IsClosed (spatialUpperLimit A) :=
  isClosed_iInter fun _ => isClosed_closure

theorem upperLimit_frequently {A : ℕ → Set ST1.Sphere} {U : Set ST1.Sphere} (hU : IsOpen U)
    (h : (spatialUpperLimit A ∩ U).Nonempty) : ∃ᶠ j in atTop, (A j ∩ U).Nonempty := by
  obtain ⟨x, hx, hxU⟩ := h
  refine frequently_atTop.mpr fun k => ?_
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp (mem_iInter.mp hx k) U hU hxU
  obtain ⟨j, hj, hy⟩ := mem_iUnion₂.mp hy
  exact ⟨j, hj, y, hy, hyU⟩

theorem Gap3_of : P552.Gap3 := by
  intro Ω _ p L B buffers hb c z hz _ seq hseq _ hmacro
  by_cases hB : c.blocks = B
  swap
  · refine Eventually.of_forall fun n b t => ?_
    intro _ _ h
    simp [chartBuffers, hB] at h
  subst hB
  have hin : ∀ b, (chartBuffers buffers c).inner b = buffers.inner b := fun b => by
    simp [chartBuffers]
  -- the placed cells of the sequence
  let A : ℕ → ℕ → Set ST1.Sphere := fun i n =>
    (((finiteMosaicPieces (seq n).sample (seq n).scale c.key.requests (seq n).marks)[i]?).map
      (fun p => (seq n).placement '' p.cell)).getD ∅
  have hread : ∀ i y, Tendsto (fun n => Metric.infEDist y (A i n)) atTop
      (𝓝 (Metric.infEDist y (spatialUpperLimit fun j =>
        retainedCell p j z.1 c.key.requests z.2 i))) := by
    intro i y
    have hc : Continuous fun u : ChartMacro c => (u.2.2.2 i).1 y :=
      (continuous_apply y).comp (continuous_fst.comp ((continuous_apply i).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    exact (hc.tendsto _).comp hmacro
  have hgroup : ∀ (b : Fin c.blocks) (i : Fin (mosaicRequests c.key.requests).length),
      ∀ᶠ n in atTop, (A i n ∩ buffers.inner b).Nonempty →
        i.val ∈ (c.groups[b.val]?.getD []) := by
    intro b i
    by_cases hi : ((spatialUpperLimit fun j =>
        retainedCell p j z.1 c.key.requests z.2 i) ∩ interior (buffers.protection b)).Nonempty
    · refine Eventually.of_forall fun n _ => ?_
      obtain ⟨j, hj, hcomp, -, hg⟩ :=
        ((upperLimit_frequently isOpen_interior hi).and_eventually hz.2.2).exists
      have ha := hcomp.1 i b (hj.mono fun x hx => ⟨Or.inl hx.1, interior_subset hx.2⟩)
      rw [← hg]
      simp [retentionGroups, ha]
    · have hd : Disjoint (spatialUpperLimit fun j =>
          retainedCell p j z.1 c.key.requests z.2 i) (buffers.inner b) :=
        (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hi)).mono_right
          (hb.1 b).2.2.2.1
      filter_upwards [eventually_disjoint (upperLimit_closed _) (hb.1 b).1 hd (hread i)]
        with n hn h
      exact (not_disjoint_iff_nonempty_inter.mpr h hn).elim
  have hall := eventually_all.mpr fun b => eventually_all.mpr (hgroup b)
  filter_upwards [hall] with n hn b t
  intro M F hF
  rw [hin b] at hF
  obtain ⟨i, hi, q, hq, ⟨a, ha, hta⟩, hr⟩ := sides_cover (hseq n).1 t
  refine ⟨i, hn b ⟨i, hi⟩ ?_, q, hq, a, ha, hta⟩
  obtain ⟨y, ⟨s, hs⟩, hy⟩ := hF
  refine ⟨y, ?_, hy⟩
  simp only [A, hq, Option.map_some, Option.getD_some]
  exact ⟨_, hr ⟨s, rfl⟩, hs⟩

#print axioms Gap3_of

end CriticalFK.P1313
