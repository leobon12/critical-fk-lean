import CriticalFK.I01StatementsActual11Failure
import CriticalFK.P507Measurable
import CriticalFK.P509Laws

/-! P554, pp.181,209: if the bad-time bound fails, then along one sequence of sizes one
deterministic interval of width `T exp(-N)` has too many bad times with probability at least
`exp(-(B+1)N)`. At most `exp(N)+1` intervals meet the lifetime (union bound). -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P554
open I01

theorem runSegment_length (p t : ℕ) (d : F14.DiskCode) :
    (F14.runSegment p t d).word.length ≤ t := by
  induction t generalizing d with
  | zero => simp [F14.runSegment]
  | succ t ih =>
    simp only [F14.runSegment]
    split
    · simpa only [F14.SegmentOutput.prepend, List.length_cons] using Nat.add_le_add_right (ih _) 1
    · simp

variable {red : Bool} {ell : ℝ}

theorem lifetime_le (p : ℕ) (x : S03.Disk p × (ℕ → Bool)) :
    (Coloured.drawing red ell p x).lifetime ≤ F14.segmentBudget p := by
  unfold Coloured.drawing
  split
  · exact Nat.cast_nonneg _
  · have hp : (diskCode x.1 x.2).perimeter = p :=
      (P503.DiskEncoding_of.2.2 _ ⟨p,x.1⟩ (P503.DiskEncoding_of.1 p x.1 x.2).2.1).1
    have h := runSegment_length (diskCode x.1 x.2).perimeter
      (F14.segmentBudget (diskCode x.1 x.2).perimeter) (diskCode x.1 x.2)
    rw [hp] at h
    change ((S19.balancedSegment (diskCode x.1 x.2)).word.length : ℝ) ≤ _
    simp only [S19.balancedSegment, hp]
    exact_mod_cast h

/-- The finite sample has the geometry of the disk with the whole tape. -/
theorem read_geometry (p : ℕ)
    (z : (S03.Disk p × (ℕ → Bool)) × (Fin (F14.segmentBudget p) → S08.RawMove)) :
    finiteBalancedGeometry red (P509.readSample p z) = Coloured.drawing red 1 p z.1 :=
  P507.geometry_code z.1.1 _ _
    (P504.code_prefix P503.DiskEncoding_of z.1.1 _ _ fun i hi => by
      change i < S03.diskLoops z.1.1 at hi
      simp [P509.readSample, hi])

/-- A bad time of the interval lies in the deterministic window of candidates. -/
theorem badCount_le (c : S20.ScaleParameters) (buffers : S19.Buffers) (hb : buffers.Admissible)
    (s : S20.LargeParameters) (i : ℕ) (z : FiniteBalancedSample) (hz : z.1 = s.p) :
    S19.badCount (finiteBalancedGeometry buffers.red z) c.exponents buffers (S18.scale A s.pStar)
      s.T s.k s.N (i * S19.timeWidth s.T s.N) (S19.timeWidth s.T s.N) ≤
    (mainBad c buffers s i z).card := by
  have hT : (0:ℝ) ≤ s.T := Nat.cast_nonneg _
  have hw : 0 ≤ S19.timeWidth s.T (c.exponents.a * s.N) := mul_nonneg hT (Real.exp_pos _).le
  have hs := mul_le_mul_of_nonneg_right hb.2.2 hw
  have hl : (finiteBalancedGeometry buffers.red z).lifetime ≤ s.T := by
    have := lifetime_le (red := buffers.red) (ell := 1) z.1 z.disk
    unfold S20.LargeParameters.T
    rwa [← hz]
  unfold S19.badCount
  rw [← Finset.card_image_of_injective _ (f := Int.ofNat) (fun a b h => Int.ofNat.inj h)]
  refine Finset.card_le_card fun u hu => ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨ht, h1, h2⟩ := Finset.mem_filter.1 ht
  refine Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ ?_⟩
  obtain ⟨-, ⟨h3, h4, h5⟩, -⟩ := Finset.mem_filter.1 ht
  have he : S19.timeWidth s.T (c.exponents.a * s.N) =
      s.T * Real.exp (-c.exponents.a * s.N) := by rw [S19.timeWidth, neg_mul]
  rw [he] at hs h4 h5
  have hlt : (t : ℝ) < s.T * (1 - Real.exp (-c.exponents.a * s.N)) := by linarith
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h3, by linarith, hlt, h1, by linarith⟩
  have : (t : ℝ) < (F14.segmentBudget s.p : ℝ) := by
    have h0 : 0 ≤ s.T * Real.exp (-c.exponents.a * s.N) := by positivity
    change (t : ℝ) < s.T
    linarith
  have : t < F14.segmentBudget s.p := by exact_mod_cast this
  omega

/-- Union bound over the intervals which meet the lifetime. -/
theorem exists_interval (e : S19.Exponents) (buffers : S19.Buffers) (B scale : ℝ) (p k N : ℕ)
    (h : ENNReal.ofReal (2 * Real.exp (-B * N)) <
      diskLaw p {x | ¬ S19.BadTimeSuccess (Coloured.drawing red ell p x) e buffers scale
        (F14.segmentBudget p) k N}) :
    ∃ i : ℕ, ENNReal.ofReal (Real.exp (-(B+1) * N)) ≤
      diskLaw p {x | Real.exp (e.tau * (e.b - 1) * N) <
        (S19.badCount (Coloured.drawing red ell p x) e buffers scale (F14.segmentBudget p) k N
          (i * S19.timeWidth (F14.segmentBudget p) N)
          (S19.timeWidth (F14.segmentBudget p) N) : ℝ)} := by
  by_contra hno
  push Not at hno
  set T : ℝ := (F14.segmentBudget p : ℝ)
  have hT : 0 < T := Nat.cast_pos.2 (F14.segmentBudget_pos p)
  set E : ℕ → Set (S03.Disk p × (ℕ → Bool)) := fun i =>
    {x | Real.exp (e.tau * (e.b - 1) * N) <
        (S19.badCount (Coloured.drawing red ell p x) e buffers scale T k N
          (i * S19.timeWidth T N) (S19.timeWidth T N) : ℝ)}
  set M : ℕ := ⌊Real.exp N⌋₊ + 1
  have hsub : {x | ¬ S19.BadTimeSuccess (Coloured.drawing red ell p x) e buffers scale T k N} ⊆
      ⋃ i ∈ Finset.range M, E i := by
    intro x hx
    simp only [S19.BadTimeSuccess, mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨i, hi⟩ := hx
    refine mem_iUnion₂.2 ⟨i, Finset.mem_range.2 ?_, hi⟩
    have hpos : 0 < S19.badCount (Coloured.drawing red ell p x) e buffers scale T k N
        (i * S19.timeWidth T N) (S19.timeWidth T N) := by
      exact_mod_cast (Real.exp_pos _).trans hi
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
    obtain ⟨ht, h1, -⟩ := Finset.mem_filter.1 ht
    have h2 := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
    have h3 : (t : ℝ) ≤ T := by
      have h4 : t ≤ ⌊(Coloured.drawing red ell p x).lifetime⌋₊ := by omega
      have h5 : t ≤ F14.segmentBudget p := h4.trans (Nat.floor_le_of_le (lifetime_le p x))
      exact Nat.cast_le.2 h5
    have h4 : (i : ℝ) * Real.exp (-N) ≤ 1 := by
      have h5 : T * ((i : ℝ) * Real.exp (-N)) ≤ T * 1 := by
        calc _ = i * S19.timeWidth T N := by unfold S19.timeWidth; ring
          _ ≤ _ := by linarith
      exact le_of_mul_le_mul_left h5 hT
    have h5 : (i : ℝ) ≤ Real.exp N := by
      have h6 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (N:ℝ)).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h6
    exact Nat.lt_succ_of_le (Nat.le_floor h5)
  refine (not_le.2 h) ?_
  calc _ ≤ ∑ i ∈ Finset.range M, diskLaw p (E i) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i ∈ Finset.range M, ENNReal.ofReal (Real.exp (-(B+1) * N)) :=
        Finset.sum_le_sum fun i _ => (hno i).le
    _ = ENNReal.ofReal (M * Real.exp (-(B+1) * N)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
  have h1 : (M : ℝ) ≤ 2 * Real.exp N := by
    have h2 := Nat.floor_le (Real.exp_pos (N:ℝ)).le
    have h3 := Real.one_le_exp (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith
  calc _ ≤ 2 * Real.exp N * Real.exp (-(B+1) * N) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The tested range pushes the perimeter to infinity: `p > P^δ`. -/
theorem perimeter_lower (e : S19.Exponents) (C P : ℝ) (p k N : ℕ) (hN : 0 < N)
    (h : S19.TestedRange e C P p k N) : P ^ e.delta < p := by
  obtain ⟨hP, ⟨-, h1, -⟩, -, h2⟩ := h
  refine lt_of_le_of_lt ?_ h1
  have hP0 : 0 < P := by linarith
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.rpow_def_of_pos hP0]
  nth_rw 2 [← Real.exp_log hP0]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

theorem PersistentFailureExtraction_of : CriticalFK.I01.PersistentFailureExtraction := by
  intro ξ e buffers B C he hb hB hC hno
  have key : ∀ n : ℕ, ∃ (s : S20.LargeParameters) (i : ℕ), (n:ℝ) + 2 ≤ s.pStar ∧ n + 1 ≤ s.N ∧
      S19.TestedRange e C s.pStar s.p s.k s.N ∧
      ENNReal.ofReal (Real.exp (-(B+1) * s.N)) ≤
      diskLaw s.p {x | Real.exp (e.tau * (e.b - 1) * s.N) <
        (S19.badCount (Coloured.drawing buffers.red 1 s.p x) e buffers (S18.scale A s.pStar) s.T s.k s.N
          (i * S19.timeWidth s.T s.N) (S19.timeWidth s.T s.N) : ℝ)} := by
    intro n
    by_contra hn
    refine hno ⟨2, (n:ℝ)+2, by norm_num, by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)], n+1, ?_⟩
    intro P hP p k N hN hr
    by_contra hlt
    obtain ⟨i, hi⟩ := exists_interval (red := buffers.red) (ell := 1) e buffers B (S18.scale A P) p k N (not_le.1 hlt)
    exact hn ⟨⟨P,p,k,N⟩, i, hP, hN, hr, hi⟩
  choose s interval hP hN hr hs using key
  refine ⟨s, interval, fun n => (Nat.succ_pos n).trans_le (hN n), ?_⟩
  intro aPlus bMinus d R h1 h2 h3 hd hR
  have hδ : 0 < e.delta := he.2.2.2.2.2.1
  have hPt : Tendsto (fun n => (s n).pStar) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [hP n] : ∀ n : ℕ, (n:ℝ) ≤ (s n).pStar)
      tendsto_natCast_atTop_atTop
  refine ⟨⟨⟨he, h1, h2, h3, hC, by change 0 < B+1; linarith, hd, hR⟩, hPt, ?_, ?_,
    Eventually.of_forall hr⟩, ?_⟩
  · refine (tendsto_natCast_atTop_iff (R := ℝ)).1 (tendsto_atTop_mono (fun n => ?_)
      ((tendsto_rpow_atTop hδ).comp hPt))
    exact (perimeter_lower e C _ _ _ _ ((Nat.succ_pos n).trans_le (hN n)) (hr n)).le
  · exact tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hN n)) tendsto_id
  · intro n
    refine (hs n).trans ?_
    rw [P509.law_eq, Measure.map_apply (P509.read_measurable _) .of_discrete]
    rw [← (measurePreserving_fst (μ := diskLaw (s n).p) (ν := S08.rawWordLaw S03.cStar S03.f
      S03.gTilde (F14.segmentBudget (s n).p))).measure_preimage ?_]
    swap
    · exact (P507.measurableSet_geometry_readout P503.DiskEncoding_of _ (fun g =>
        Real.exp (e.tau * (e.b - 1) * (s n).N) <
        (S19.badCount g e buffers (S18.scale A (s n).pStar) (s n).T (s n).k (s n).N
          (interval n * S19.timeWidth (s n).T (s n).N)
          (S19.timeWidth (s n).T (s n).N) : ℝ))).nullMeasurableSet
    refine measure_mono fun z hz => ?_
    have h := badCount_le (failureScales ξ e (B+1) C aPlus bMinus d R) buffers hb (s n)
      (interval n) (P509.readSample _ z) rfl
    rw [read_geometry] at h
    have hz' : Real.exp (e.tau * (e.b - 1) * (s n).N) <
        (S19.badCount (Coloured.drawing buffers.red 1 (s n).p z.1) e buffers (S18.scale A (s n).pStar)
          (s n).T (s n).k (s n).N (interval n * S19.timeWidth (s n).T (s n).N)
          (S19.timeWidth (s n).T (s n).N) : ℝ) := hz
    exact lt_of_lt_of_le hz' (Nat.cast_le.2 h)

end CriticalFK.P554
#print axioms CriticalFK.P554.PersistentFailureExtraction_of
