import CriticalFK.P1839Colour
import CriticalFK.P1828

/-! P1839: one sequence of bare maps, uniformized with the marks at 0, 1, ∞, which converges to a label. The uniformization is used as
the placement. The most even loops of the maps converge to the most even loop of the label, and their blue side is settled (`main_settled`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1839
open I01 P704 P1830 ST3 S09 P539

/-- What is used of the label. -/
structure Fine (v : Label) : Prop where
  good : GoodLabel v
  pos : ∀ (i : Occurrence v.1.1.2) b, 0 < (v.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) b)
  half : ∀ i : Occurrence v.1.1.2, (v.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) false) ≠
    (v.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) true)
  apart : ∀ (i j : Occurrence v.1.1.2) b, (v.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) false) =
    (v.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop j) b) → occurrenceLoop i = occurrenceLoop j
  atoms : ∀ p, (v.1.1.1.2 : Measure ST3.Sphere) {p} = 0

/-- What is used of the sequence of maps. -/
structure Nears (b : ℕ → Bare) (v : Label) : Prop where
  area : Tendsto (fun j => areaAt (b j)) atTop (𝓝 v.1.1.1.2)
  loops : Tendsto (fun j => loopsAt (b j)) atTop (𝓝 v.1.1.2)
  main : Tendsto (fun j => mainBlue (b j)) atTop (𝓝 v.2)

/-- The label as a marked sphere; the marks and the marked loop are not used. -/
def asSphere (v : Label) : SphereMarked := ((v.1.1, fun _ => OnePoint.infty), (loopOf (ContinuousMap.const _ OnePoint.infty), false))

abbrev pal (b : Bare) : PalmSample := P1828.dress b
abbrev chart (b : Bare) : Source (markOf (pal b)).1 ≃ₜ ST3.Sphere := P539.unif (pal b)
abbrev tour (b : Bare) (L : P1828.Loops (pal b)) : ParametrizedLoop :=
  P266.ring (ST1.representative b.2.1).1 (ST1.representative b.2.1).2 b.2.2 L

theorem chart_image (b : Bare) (T : Set (Source (markOf (pal b)).1)) :
    chart b '' T = ST4.uniformization (ST1.representative b.2.1).1 b.2.2 '' T :=
  image_congr fun p _ => P539.unif_eq (pal b) p

theorem tours (b : Bare) (L : P1828.Loops (pal b)) : P1828.Tours (pal b) (chart b) L (tour b L) :=
  ⟨P266.ring_injective _ _ _ _, (P266.ring_range _ _ _ _).trans (chart_image b _).symm⟩

theorem area_eq (b : Bare) : (areaAt b : Measure ST3.Sphere) = placedArea (markOf (pal b)).1 (chart b) := by
  refine (P539.areaRead_eq (pal b) (chart b)).trans ?_
  have : ((chart b).symm.trans (chart b) : ST3.Sphere → ST3.Sphere) = id := by funext w; simp
  rw [show (((chart b).symm.trans (P539.unif (pal b))) : ST3.Sphere → ST3.Sphere) = id from this, Measure.map_id]

section Sequence
variable {b : ℕ → Bare} {v : Label}

theorem weakly (h : Nears b v) : FiniteWeakly (fun j => placedArea (markOf (pal (b j))).1 (chart (b j))) (v.1.1.1.2 : Measure ST3.Sphere) := by
  refine ⟨fun n => ?_, inferInstance, fun f hf hb => ?_⟩
  · have := P191.placed_probability (markOf (pal (b n))).1 (chart (b n)); infer_instance
  · have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h.area (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
    simp only [area_eq] at h1
    exact h1

/-- The approximations of the loops of the label. -/
theorem chosen (h : Nears b v) (hv : Fine v) :
    ∃ c, P1828.Chosen (fun j => pal (b j)) (asSphere v) (fun j => chart (b j)) (fun j => tour (b j)) c := by
  have hinj : Function.Injective (occurrenceLoop : Occurrence v.1.1.2 → Loop) := fun k l e => by
    by_contra hn
    have := hv.good.disjoint.2 k l hn
    rw [e, disjoint_self] at this
    exact (P170.trace_nonempty _).ne_empty this
  have : ∀ n, Nonempty (P1828.Loops (pal (b n))) := fun n => ⟨(markedLoop (pal (b n))).loop⟩
  have hM : P1828.Matched (I := fun j => P1828.Loops (pal (b j))) (fun j L => loopOf (tour (b j) L))
      (occurrenceLoop : Occurrence v.1.1.2 → Loop) := by
    intro ε hε
    filter_upwards [(collection_tendsto_iff _ _).1 h.loops (ε / 2) (half_pos hε)] with j hj
    have hL : loopsAt (b j) = finiteCollection ((Finset.univ : Finset (P1828.Loops (pal (b j)))).val.map
        (P266.ringLoop (ST1.representative (b j).2.1).1 (ST1.representative (b j).2.1).2 (b j).2.2)) := by
      unfold loopsAt ST4.loopCollection
      rw [P266.finiteLoops_eq]
      rfl
    rw [hL] at hj
    obtain ⟨M, h1, h2, h3⟩ := hj
    obtain ⟨e, he⟩ := P266.occurrence_equiv
      (P266.ringLoop (ST1.representative (b j).2.1).1 (ST1.representative (b j).2.1).2 (b j).2.2)
    have he' (L) : loopOf (tour (b j) L) = occurrenceLoop (e.symm L) :=
      ((he (e.symm L)).trans (congrArg (fun K => (P266.ringLoop (ST1.representative (b j).2.1).1 (ST1.representative (b j).2.1).2
        (b j).2.2 K).val) (e.apply_symm_apply L))).symm
    refine ⟨e.symm ⁻¹' M.source, M.target, (e.symm.subtypeEquiv fun _ => Iff.rfl).trans M.equiv, fun i => ?_, fun i hi => ?_, fun k hk => ?_⟩
    · change dist (loopOf (tour (b j) i.val)) _ < ε
      rw [he']
      exact (h1 ⟨e.symm i.val, i.2⟩).trans_lt (half_lt_self hε)
    · change (loopOf (tour (b j) i)).diameter ≤ ε
      rw [he']
      exact (h2 _ hi).trans (half_le_self hε.le)
    · exact (h3 _ hk).trans (half_le_self hε.le)
  obtain ⟨c, hc, hl⟩ := P1828.picks hM (fun k => k.val.1.property) hinj (finite_large_occurrences v.1.1.2)
  exact ⟨c, ⟨fun j L => tours (b j) L, hc, hl, hv.good.disjoint.1, hv.good.planar, hv.good.disjoint.2⟩⟩

end Sequence
end CriticalFK.P1839
