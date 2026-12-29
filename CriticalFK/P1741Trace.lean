import CriticalFK.P507Contact
import CriticalFK.P507Edges
import CriticalFK.P507Measurable
import CriticalFK.P480Mass

/-! P1741, facts 2 and 3 for both colours: the tip stays in the disk for EVERY sample (each disk with
each finite prefix of the tape has positive mass), and real traces are connected. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1741
open ST1 I01

/-! ### Real traces are connected -/
section Trace
variable {n : ℕ} (s : ST1.Sample (ST4.size n))

theorem half_zero_eq (a : Dart (ST4.size n)) : S19.halfEdgePoint s a 0 =
    ST4.uniformization (representative s.1).1 s.2
      (flagInclusion (representative s.1).1.val (a, false) (triangleCorner 0)) := by
  unfold S19.halfEdgePoint; congr 2

theorem half_one_eq (a : Dart (ST4.size n)) : S19.halfEdgePoint s a 1 =
    ST4.uniformization (representative s.1).1 s.2
      (flagInclusion (representative s.1).1.val (a, false) (triangleCorner 1)) := by
  unfold S19.halfEdgePoint; congr 2

theorem half_zero {a b : Dart (ST4.size n)} (h : S19.origin s a = S19.origin s b) :
    S19.halfEdgePoint s a 0 = S19.halfEdgePoint s b 0 := by
  have h1 := (P266.corner_eq_iff (representative s.1).1.val ((a, false), 0) ((b, false), 0)).2
    (congrArg Sum.inl h)
  rw [half_zero_eq, half_zero_eq, h1]

theorem half_one (a : Dart (ST4.size n)) :
    S19.halfEdgePoint s a 1 = S19.halfEdgePoint s (edgeFlip _ a) 1 := by
  have h1 := (P266.corner_eq_iff (representative s.1).1.val ((a, false), 1)
    ((edgeFlip _ a, false), 1)).2 (by simp [P266.label, edgeFlip])
  exact (half_one_eq s a).trans ((congrArg _ h1).trans (half_one_eq s (edgeFlip _ a)).symm)

theorem half_connected (a : Dart (ST4.size n)) : IsPreconnected (range (S19.halfEdgePoint s a)) :=
  isPreconnected_range (P507.halfEdge_continuous s a)

theorem step_connected (u v : ℕ) : IsPreconnected (siteEdgeTrace s u v) := by
  unfold siteEdgeTrace
  split_ifs
  · exact half_connected s _
  · exact half_connected s _
  · exact (half_connected s _).union _ ⟨1, rfl⟩ ⟨1, (half_one s _).symm⟩ (half_connected s _)

theorem start_mem (u v : ℕ) : S19.halfEdgePoint s (siteDart n u) 0 ∈ siteEdgeTrace s u v := by
  unfold siteEdgeTrace
  split_ifs
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact .inl ⟨0, rfl⟩

theorem end_mem {u v : ℕ} (h : siteAdjacent s u v) :
    S19.halfEdgePoint s (siteDart n v) 0 ∈ siteEdgeTrace s u v := by
  obtain ⟨-, -, h⟩ := h
  unfold siteEdgeTrace
  split_ifs at h ⊢
  · exact ⟨0, half_zero s h.2⟩
  · exact ⟨0, by rw [h]⟩
  · exact .inr ⟨0, half_zero s h⟩

theorem mem_trace {vs : List ℕ} {z : Sphere} : z ∈ candidateRealTrace s vs ↔
    ∃ i u v, vs[i]? = some u ∧ vs[i+1]? = some v ∧ z ∈ siteEdgeTrace s u v := by
  unfold candidateRealTrace
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, u, hu, v, hv, hz⟩
    exact ⟨i, u, v, hu, hv, hz⟩
  · rintro ⟨i, u, v, hu, hv, hz⟩
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hv
    exact ⟨⟨i, by omega⟩, u, hu, v, hv, hz⟩

theorem trace_cons (u v : ℕ) (l : List ℕ) : candidateRealTrace s (u :: v :: l) =
    siteEdgeTrace s u v ∪ candidateRealTrace s (v :: l) := by
  ext z
  rw [mem_union, mem_trace, mem_trace]
  constructor
  · rintro ⟨_ | i, a, b, ha, hb, hz⟩
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
      subst ha; subst hb; exact .inl hz
    · exact .inr ⟨i, a, b, by simpa using ha, by simpa using hb, hz⟩
  · rintro (hz | ⟨i, a, b, ha, hb, hz⟩)
    · exact ⟨0, u, v, rfl, rfl, hz⟩
    · exact ⟨i+1, a, b, by simpa using ha, by simpa using hb, hz⟩

theorem trace_single (u : ℕ) : candidateRealTrace s [u] = ∅ := by
  ext z
  rw [mem_trace]
  simp

/-- **Fact 3.** The real trace of a chain of adjacent sites is connected. -/
theorem trace_connected (vs : List ℕ) (h : vs.IsChain (siteAdjacent s)) :
    IsPreconnected (candidateRealTrace s vs) := by
  induction vs with
  | nil =>
    have : candidateRealTrace s [] = ∅ := by ext z; rw [mem_trace]; simp
    rw [this]; exact isPreconnected_empty
  | cons u l ih =>
    cases l with
    | nil => rw [trace_single]; exact isPreconnected_empty
    | cons v l =>
      rw [List.isChain_cons_cons] at h
      rw [trace_cons]
      cases l with
      | nil => rw [trace_single, union_empty]; exact step_connected s u v
      | cons w l =>
        refine (step_connected s u v).union _ (end_mem s h.1) ?_ (ih h.2)
        rw [trace_cons]
        exact .inl (start_mem s v w)

end Trace

/-! ### Every sample has positive mass up to a finite prefix -/

theorem disk_atom {p : ℕ} (D : S03.Disk p) : S03.criticalDisk p {D} ≠ 0 := by
  unfold S03.criticalDisk S03.boltzmannDisk
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_ne_zero (ENNReal.inv_ne_zero.2 (P480.Z_ne_top p)) ?_
  have h1 : (S03.diskWeight S03.X D • Measure.dirac D) {D} ≤
      Measure.sum (fun D => S03.diskWeight S03.X D • Measure.dirac D) {D} :=
    Measure.le_sum (fun D => S03.diskWeight S03.X D • Measure.dirac D) D {D}
  refine (lt_of_lt_of_le ?_ h1).ne'
  rw [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_singleton D), smul_eq_mul, mul_one]
  have hX : 0 < S03.X := by unfold S03.X; positivity
  exact ENNReal.mul_pos (pow_ne_zero _ two_ne_zero)
    (pow_ne_zero _ (ENNReal.ofReal_pos.2 hX).ne')

theorem coin_mass : IsProbabilityMeasure ((1/2 : ℝ≥0∞) • Measure.dirac false +
    (1/2 : ℝ≥0∞) • Measure.dirac true) := by
  constructor
  simp [ENNReal.inv_two_add_inv_two]

theorem prefix_mass (u : ℕ → Bool) (n : ℕ) : directionLaw {v | ∀ i < n, u i = v i} ≠ 0 := by
  have := coin_mass
  have h : {v : ℕ → Bool | ∀ i < n, u i = v i} =
      Set.pi (Finset.range n : Set ℕ) (fun i => {u i}) := by
    ext v; simp [Set.mem_pi, eq_comm]
  unfold directionLaw
  rw [h, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _), Finset.prod_ne_zero_iff]
  intro i _
  cases u i <;> simp

/-- **Fact 2.** The tip stays in the physical disk, for every sample. -/
theorem tip_inside (hd : DiskEncoding) (hg : SegmentGeometryRealization) (red : Bool) (ell : ℝ)
    (p : ℕ) (x : S03.Disk p × (ℕ → Bool)) :
    range (Coloured.drawing red ell p x).trajectory ⊆ (Coloured.drawing red ell p x).physical := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hn : Coloured.joinedAt red x.1 = none := by
      unfold Coloured.joinedAt
      refine dite_eq_right ?_
      rintro ⟨J, h⟩
      obtain ⟨i, -, -⟩ := h.2.2.2.2
      exact Fin.elim0 i
    simp only [Coloured.drawing, hn]
    rintro _ ⟨t, rfl⟩
    rfl
  obtain ⟨D, u⟩ := x
  by_contra hbad
  have hae : ∀ᵐ x ∂diskLaw p, range (Coloured.drawing red ell p x).trajectory ⊆
      (Coloured.drawing red ell p x).physical := by
    filter_upwards [hg red p hp] with x hx
    obtain ⟨J, hJ, -, -, -, -, hr⟩ := hx
    simp only [Coloured.drawing, hJ]
    exact hr
  have h0 : diskLaw p ({D} ×ˢ {v | ∀ i < S03.diskLoops D, u i = v i}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae)
    rintro ⟨D', v⟩ ⟨rfl, hv⟩
    change ¬ _
    rw [← P507.geometry_code (red := red) (ell := ell) D' u v (P507.diskCode_prefix hd D' u v hv)]
    exact hbad
  have := coin_mass
  have : IsProbabilityMeasure directionLaw := by unfold directionLaw; infer_instance
  unfold diskLaw at h0
  rw [Measure.prod_prod] at h0
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact disk_atom D h1
  · exact prefix_mass u _ h1

end CriticalFK.P1741
