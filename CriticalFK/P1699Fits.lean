import CriticalFK.P1637Defs
import CriticalFK.P495SeamLabels
import CriticalFK.P495RecordCharts
import CriticalFK.P495ChartArea
import CriticalFK.P495SeamedArea
import CriticalFK.P660Sequence
import CriticalFK.P495LoopSides

/-! P1699: a good cut record whose blue side is the interior side is glued from every pair of fans with the same two rooted
disks, and the marked sphere of the record fits to the pair. No measure theory. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1699
open S48 S08 S09 ST3 P495 P1637

theorem side_eq {r : CutRecord} (hf : r.1.2.2.2 = false) (side : Bool) : recordSide r side = side := by
  cases side <;> simp [recordSide, hf]

theorem ext_at (e : SphereClosureMap) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : closureExtension e w = e ⟨w, hw⟩ := dite_eq_left hw

theorem range_ext (e : SphereClosureMap) : range e = closureExtension e '' closedBall (0 : ℂ) 1 := by
  ext x; constructor
  · rintro ⟨w, rfl⟩; exact ⟨w.1, w.2, ext_at e w.2⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, (ext_at e hw).symm⟩

/-- All loops of the sphere: the loops of both sides and the central one. -/
theorem loops_split {r : CutRecord} (hr : RecordGood r) (hf : r.1.2.2.2 = false) (Δ : Bool → LoopCollection) (hΔ : Δ = r.2.2.2) :
    ∃ b : ((Σ side, Occurrence (Δ side)) ⊕ Unit) ≃ Occurrence r.1.2.1, occurrenceLoop (b (.inr ())) = r.1.2.2.1 ∧
      ∀ i : Σ side, Occurrence (Δ side),
        (occurrenceLoop (b (.inl i))).trace = closureExtension (r.2.2.1 i.1) '' {z | OnePoint.some z ∈ (occurrenceLoop i.2).trace} ∧
        intrinsicLength r.1.1 (occurrenceLoop (b (.inl i))) =
          r.2.1.1.1 * cutLength (sideDisk (recordPair r) i.1 0).1.1 (occurrenceLoop i.2) := by
  subst hΔ
  obtain ⟨c, hc⟩ := hr.central
  choose b hb using fun side => hr.decoration side
  have hT := sideDomains_twoSides hr.central_simple hr.central_planar
  have hsub : ∀ side i, (occurrenceLoop (b side i).val).trace ⊆ sideDomain r.1.2.2.1 side := fun side i => by
    have h1 : (occurrenceLoop (b side i).val).trace ⊆ sideDomain r.1.2.2.1 (recordSide r side) := (b side i).2
    exact h1.trans (by rw [side_eq hf])
  have hne : ∀ j : Occurrence r.1.2.1, (occurrenceLoop j).trace.Nonempty := fun j => P170.trace_nonempty _
  have hdisj : ∀ {z}, z ∈ sideDomain r.1.2.2.1 false → z ∈ sideDomain r.1.2.2.1 true → False := fun h h' => hT.disj.le_bot ⟨h, h'⟩
  have hoff : ∀ side {z}, z ∈ sideDomain r.1.2.2.1 side → z ∉ r.1.2.2.1.trace := fun side z h h' =>
    (sideDomain_disjoint_trace hr.central_simple hr.central_planar side).le_bot ⟨h, h'⟩
  let f : ((Σ side, Occurrence (r.2.2.2 side)) ⊕ Unit) → Occurrence r.1.2.1 := Sum.elim (fun i => (b i.1 i.2).val) fun _ => c
  have hinj : Function.Injective f := by
    rintro (⟨s, i⟩ | u) (⟨s', i'⟩ | u') h
    · have h1 : (b s i).val = (b s' i').val := h
      obtain ⟨z, hz⟩ := hne (b s i).val
      have h2 := hsub s i hz
      have h3 := hsub s' i' (h1 ▸ hz)
      have : s = s' := by
        cases s <;> cases s'
        · rfl
        · exact (hdisj h2 h3).elim
        · exact (hdisj h3 h2).elim
        · rfl
      subst this
      rw [(b s).injective (Subtype.ext h1)]
    · have h1 : (b s i).val = c := h
      obtain ⟨z, hz⟩ := hne c
      exact (hoff s (hsub s i (h1 ▸ hz)) (hc ▸ hz)).elim
    · have h1 : c = (b s' i').val := h
      obtain ⟨z, hz⟩ := hne c
      exact (hoff s' (hsub s' i' (h1 ▸ hz)) (hc ▸ hz)).elim
    · rfl
  have hsur : Function.Surjective f := by
    intro j
    by_cases hj : j = c
    · exact ⟨.inr (), hj.symm⟩
    have hd : Disjoint (occurrenceLoop j).trace r.1.2.2.1.trace := hc ▸ hr.simple.2 j c hj
    obtain ⟨side, hs⟩ : ∃ side, (occurrenceLoop j).trace ⊆ sideDomain r.1.2.2.1 side := by
      by_cases h : loopOnSide r.1.2.2.1 false (occurrenceLoop j)
      · exact ⟨false, (loopOnSide_iff hr.central_simple hr.central_planar hd false).1 h⟩
      · refine ⟨true, (loopOnSide_iff hr.central_simple hr.central_planar hd true).1 ?_⟩
        simpa [loopOnSide] using h
    obtain ⟨i, hi⟩ := (b side).surjective ⟨j, by rw [side_eq hf]; exact hs⟩
    exact ⟨.inl ⟨side, i⟩, congrArg Subtype.val hi⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsur⟩, hc, fun ⟨side, i⟩ => ?_⟩
  exact ⟨hb side i, hr.agreement side i (b side i).val (hb side i)⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- The rooted disks of the record, with the start of the ring at the label u of the first one. -/
def ringDisk (r : CutRecord) (u : ℝ) (side : Bool) : LoopDisk :=
  sideDisk (recordPair r) side (if side then r.2.1.2.2 - u else u)

theorem glued_of_good (h0 : Φ.start = none) {q : ℝ × (Bool → Z)} {r : CutRecord} {u : ℝ} (hr : RecordGood r)
    (hf : r.1.2.2.2 = false) (hq : 0 < q.1) (hY : ∀ side, Φ.rooted (q.2 side) [] = ringDisk r u side) {E : I01.EmbeddedPart}
    (e1 : E.1.1.1.1 = (r.1.1, r.1.2.1)) (e2 : E.1.1.2 = (r.1.2.2.1, false)) (e3 : r.2.1.1.1 * Real.exp E.1.2 = q.1)
    (e4 : ∀ A i, E.2 A i = decide (gluedCell Φ q r.2.2.1 A ∩ I01.ballUnion i).Nonempty) :
    Welded Φ q r.2.2.1 ∧ Upright r.2.2.1 ∧ Fits Φ q r.2.2.1 E := by
  have hl : 0 < r.2.1.1.1 := hr.valid.1.1
  have hT := sideDomains_twoSides hr.central_simple hr.central_planar
  -- the root disks
  have d1 : ∀ side, (rootDisk Φ q side).1.1 = (ringDisk r u side).1.1 := fun side => by
    rw [← hY side, P660.rooted_eq h0]; rfl
  have d2 : (fun side => (rootDisk Φ q side).2) = r.2.2.2 := funext fun side => by
    have : (rootDisk Φ q side).2 = (ringDisk r u side).2 := by rw [← hY side, P660.rooted_eq h0]; rfl
    exact this
  have hrim : ∀ side, closureExtension (r.2.2.1 side) '' sphere (0 : ℂ) 1 = r.1.2.2.1.trace := fun side =>
    InteriorCut_rim (hr.cut side) (hr.chart_injective side) hr.central_simple hr.central_planar
  have hball : ∀ side, closureExtension (r.2.2.1 side) '' ball (0 : ℂ) 1 = sideDomain r.1.2.2.1 side := fun side => by
    have := InteriorCut_image (hr.cut side); rwa [side_eq hf] at this
  have hcl : ∀ side, range (r.2.2.1 side) = sideDomain r.1.2.2.1 side ∪ r.1.2.2.1.trace := fun side => by
    have := InteriorCut_closed (hr.cut side) hr.central_simple hr.central_planar
    rw [side_eq hf] at this
    rw [range_ext]; exact this
  obtain ⟨H₀, p0, h₀, -⟩ := record_chart hr false
  obtain ⟨H₁, -, h₁, -⟩ := record_chart hr true
  -- areas
  have hS : (r.1.1.2 : Measure Sphere) = (r.1.1.2 : Measure Sphere).restrict (sideDomain r.1.2.2.1 false) +
      (r.1.1.2 : Measure Sphere).restrict (sideDomain r.1.2.2.1 true) := by
    rw [← Measure.restrict_union hT.disj hT.openB.measurableSet, hT.union]
    refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
    exact measure_eq_zero_iff_ae_notMem.1 hr.central_null
  have hA : ∀ side, ENNReal.ofReal (q.1 ^ 2) • (rootDisk Φ q side).area.map (closureExtension (r.2.2.1 side)) =
      ENNReal.ofReal (Real.exp (2 * E.1.2)) • (r.1.1.2 : Measure Sphere).restrict (sideDomain r.1.2.2.1 side) := fun side => by
    have a1 : (rootDisk Φ q side).area = ENNReal.ofReal (r.2.1.1.1 ^ 2)⁻¹ • ((pairDisk (recordPair r) side).2.1 : Measure ℂ) := by
      refine Eq.trans ?_ (sideDisk_area (recordPair r) side (if side then r.2.1.2.2 - u else u))
      change ((rootDisk Φ q side).1.1.2.1 : Measure ℂ) = ((ringDisk r u side).1.1.2.1 : Measure ℂ)
      rw [d1 side]
    have a2 : ((pairDisk (recordPair r) side).2.1 : Measure ℂ).map (closureExtension (r.2.2.1 side)) =
        (r.1.1.2 : Measure Sphere).restrict (sideDomain r.1.2.2.1 side) := by
      obtain ⟨M, φ, -, -, -, -, -, -, -, h⟩ := hr.cut side
      rw [side_eq hf] at h
      exact h
    rw [a1, Measure.map_smul _ (P170.measurable_closureExtension _).aemeasurable, a2, smul_smul,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    rw [← e3, mul_pow, ← Real.exp_nat_mul]
    field_simp
    norm_num [mul_comm]
  have hE : E.1.1.1.1.1 = r.1.1 := congrArg Prod.fst e1
  have hΓ : E.1.1.1.1.2 = r.1.2.1 := congrArg Prod.snd e1
  have hL : E.1.1.2.1 = r.1.2.2.1 := by rw [e2]
  have harea : ENNReal.ofReal (Real.exp (2 * E.1.2)) • (E.1.1.1.1.1.2 : Measure ST1.Sphere) =
      ∑ side, ENNReal.ofReal (q.1 ^ 2) • (rootDisk Φ q side).area.map (closureExtension (r.2.2.1 side)) := by
    rw [Fintype.sum_bool, hA, hA, hE, ← smul_add, add_comm]
    exact congrArg _ hS
  refine ⟨⟨hr.chart_injective false, hr.chart_injective true, ?_, ?_, fun t => ?_⟩, ⟨H₀, p0.symm, fun w => ?_⟩,
    ⟨?_, harea, congrArg Prod.snd e2, ?_, fun side => ?_, ?_, ?_, ?_, e4⟩⟩
  · rw [hcl, hcl, ← union_union_distrib_right, hT.union, compl_union_self]
  · rw [hcl, hcl, hrim, ← inter_union_distrib_right, hT.disj.inter_eq, empty_union]
  · rw [hY false, hY true]
    have hm : ∀ side s, (ringDisk r u side).label s ∈ closedBall (0 : ℂ) 1 := fun side s => by
      have hx : (-1 : ℂ) ∈ S04.boundaryCircle := by norm_num [S04.boundaryCircle]
      have h3 := record_side_label hr side (if side then r.2.1.2.2 - u else u) s
      unfold ringDisk
      rw [h3]
      exact sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (P91.label_mem _ hx _))
    have h3 := record_labels_match hr H₀ H₁ h₀ h₁ u t
    exact (h₀ _ (hm false t)).symm.trans (h3.trans (h₁ _ (hm true (-t))))
  · rw [h₀ w.1 w.2]; exact (ext_at _ w.2).symm
  · have h1 := congrArg (fun μ : Measure ST1.Sphere => (μ univ).toReal) harea
    have hm : ∀ side, ((rootDisk Φ q side).area.map (closureExtension (r.2.2.1 side))) univ = (rootDisk Φ q side).area univ := fun side => by
      rw [Measure.map_apply (P170.measurable_closureExtension _) MeasurableSet.univ, preimage_univ]
    simp only [Fintype.sum_bool, Measure.smul_apply, Measure.add_apply, smul_eq_mul, measure_univ, mul_one, hm] at h1
    have hfin : ∀ side, (rootDisk Φ q side).area univ ≠ ⊤ := fun side =>
      measure_ne_top ((rootDisk Φ q side).1.1.2.1 : Measure ℂ) _
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    rw [Fintype.sum_bool, h1]; rfl
  · rw [hL]; exact (hrim false).symm
  · rw [hL]; exact hball side
  · rw [hE, hL, hr.length]; exact e3
  · rw [hΓ]; exact hr.simple
  · obtain ⟨b, b1, b2⟩ := loops_split hr hf (fun side => (rootDisk Φ q side).2) d2
    rw [hΓ, hE, hL]
    refine ⟨b, b1, fun i => ⟨(b2 i).1, ?_⟩⟩
    rw [(b2 i).2, d1 i.1, ← e3]
    change _ = _ * cutLength (sideDisk (recordPair r) i.1 0).1.1 _
    ring

end CriticalFK.P1699
#print axioms CriticalFK.P1699.glued_of_good
