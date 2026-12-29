import CriticalFK.P526Upper

/-! P526, Gap2: the lower comparison read on walks of original edges away from the marks. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

/-- The code of a dart. -/
def codeOf {k : ℕ} (d : ST1.Dart (ST4.size k)) : DartCode := (d.1.val, d.2)

theorem dartOf_code {k : ℕ} (d : ST1.Dart (ST4.size k)) : dartOf k (codeOf d) = d := by
  obtain ⟨⟨a, ha⟩, s⟩ := d
  have ha' : a < k + 1 := ha
  simp [codeOf, dartOf, Nat.mod_eq_of_lt ha']

/-- The code of a walk of `N` edges. -/
def walkOf {k : ℕ} (P : ℕ → ST1.Dart (ST4.size k)) (N : ℕ) : WalkCode :=
  ⟨codeOf (P 0), (List.range N).map fun i => codeOf (P i)⟩

theorem walkOf_length {k : ℕ} (P : ℕ → ST1.Dart (ST4.size k)) (N : ℕ) :
    (walkOf P N).steps.length = N := by simp [walkOf]

theorem walkOf_at {k : ℕ} (P : ℕ → ST1.Dart (ST4.size k)) {N i : ℕ} (hi : i < N) :
    (walkOf P N).at i = codeOf (P i) := by
  simp [walkOf, WalkCode.at, hi]

theorem walkOf_end {k : ℕ} (P : ℕ → ST1.Dart (ST4.size k)) (N : ℕ) :
    (walkOf P (N+1)).at (N+1) = flipCode (codeOf (P N)) := by
  simp [walkOf, WalkCode.at, List.range_succ]

theorem walkOf_zero {k : ℕ} (P : ℕ → ST1.Dart (ST4.size k)) :
    (walkOf P 0).at 0 = codeOf (P 0) := by simp [walkOf, WalkCode.at]

theorem walkOf_valid {k : ℕ} (x : I01.FiniteSample k) (P : ℕ → ST1.Dart (ST4.size k)) (N : ℕ)
    (hP : IsWalk (n := k) x.1 P N) : (walkOf P N).Valid x := by
  refine ⟨(P 0).1.2, ?_, ?_, ?_⟩
  · intro d hd
    simp only [walkOf, List.mem_map] at hd
    obtain ⟨i, _, rfl⟩ := hd
    exact (P i).1.2
  · cases N with
    | zero => rw [walkOf_zero]; rfl
    | succ N => rw [walkOf_at P (Nat.succ_pos N)]; rfl
  · intro i hi
    rw [walkOf_length] at hi
    rw [walkOf_at P hi]
    by_cases h : i + 1 < N
    · rw [walkOf_at P h]
      dsimp only
      rw [dartOf_flip, dartOf_code, dartOf_code]
      exact hP i hi
    · obtain rfl : N = i + 1 := by omega
      rw [walkOf_end]

variable {Ω : Type} [MeasurableSpace Ω]

theorem vertexLocation_at {x : SpatialData Ω} {ω : Ω} {j : ℕ} {P : ℕ → S19.FiniteDart (x.index j)}
    {N : ℕ} (hP : IsWalk (samp x ω j) P N) {i : ℕ} (hi : i ≤ N) :
    vertexLocation (x.finite j ω) (dartOf (x.index j) ((walkOf (k := x.index j) P N).at i)) =
      loc x ω j (P i) := by
  rcases hi.lt_or_eq with h | rfl
  · exact (congrArg (fun d => vertexLocation (x.finite j ω) (dartOf (x.index j) d))
      (walkOf_at (k := x.index j) P h)).trans
      (congrArg (vertexLocation (x.finite j ω)) (dartOf_code (k := x.index j) (P i)))
  · cases i with
    | zero =>
      exact (congrArg (fun d => vertexLocation (x.finite j ω) (dartOf (x.index j) d))
        (walkOf_zero (k := x.index j) P)).trans
        (congrArg (vertexLocation (x.finite j ω)) (dartOf_code (k := x.index j) (P 0)))
    | succ i =>
      refine (congrArg (fun d => vertexLocation (x.finite j ω) (dartOf (x.index j) d))
        (walkOf_end (k := x.index j) P i)).trans ?_
      refine (congrArg (vertexLocation (x.finite j ω)) (dartOf_flip _ _)).trans ?_
      refine (congrArg (fun d => vertexLocation (x.finite j ω) (ST1.edgeFlip _ d))
        (dartOf_code (k := x.index j) (P i))).trans ?_
      exact location_congr (samp x ω j) (hP i (Nat.lt_succ_self i))

/-- Points of an edge are near one of its ends. -/
theorem FlagFine.edge {x : SpatialData Ω} {ω : Ω} (h : FlagFine x ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (d : DartCode) (t : ℝ),
      dist (edgePoint (x.finite j ω) d t) (loc x ω j (dartOf (x.index j) d)) < ε ∨
      dist (edgePoint (x.finite j ω) d t) (loc x ω j (dartOf (x.index j) (flipCode d))) < ε := by
  filter_upwards [h ε hε] with j hj d t
  have hloc : ∀ t : ST1.Flag (S19.size (x.index j)),
      loc x ω j t.1 = place (samp x ω j) (ST1.flagInclusion _ t (ST1.triangleCorner 0)) :=
    fun t => location_flag (samp x ω j) t
  have hu : ∀ z, ST4.uniformization (ST1.representative (x.finite j ω).1.1).1 (x.finite j ω).1.2 z =
      place (samp x ω j) z := fun z => (P508.placement_apply _ _ _).symm
  unfold edgePoint
  simp only
  by_cases ht : t ≤ 1/2
  · left
    rw [ite_eq_left ht, hu]
    have := hloc (dartOf (x.index j) d, false)
    rw [this]
    exact hj _ _ _
  · right
    rw [ite_eq_right ht, hu]
    have h1 := hloc (ST1.across (ST1.representative (samp x ω j).1).1.val 0
      (dartOf (x.index j) d, false))
    have h2 : (ST1.across (ST1.representative (samp x ω j).1).1.val 0
      (dartOf (x.index j) d, false)).1 = dartOf (x.index j) (flipCode d) := by
      rw [dartOf_flip]; rfl
    rw [h2] at h1
    rw [h1]
    exact hj _ _ _

/-- Points of a walk are near its vertices. -/
theorem FlagFine.walk {x : SpatialData Ω} {ω : Ω} (h : FlagFine x ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (P : ℕ → S19.FiniteDart (x.index j)) (N : ℕ), IsWalk (samp x ω j) P N →
      ∀ t : ℝ, ∃ i ≤ N, dist (walkPoint (x.finite j ω) (walkOf (k := x.index j) P N) t)
        (loc x ω j (P i)) < ε := by
  filter_upwards [h.edge hε] with j hj P N hP t
  have hlen := walkOf_length (k := x.index j) P N
  have hend : ∀ i ≤ N, dist (vertexLocation (x.finite j ω)
      (dartOf (x.index j) ((walkOf (k := x.index j) P N).at i))) (loc x ω j (P i)) < ε := by
    intro i hi
    rw [vertexLocation_at hP hi, dist_self]; exact hε
  have hedge : ∀ i < N, ∀ s : ℝ, ∃ i' ≤ N, dist (edgePoint (x.finite j ω)
      ((walkOf (k := x.index j) P N).at i) s) (loc x ω j (P i')) < ε := by
    intro i hi s
    rw [walkOf_at (k := x.index j) P hi]
    rcases hj (codeOf (k := x.index j) (P i)) s with h1 | h1
    · refine ⟨i, hi.le, ?_⟩
      have h2 : loc x ω j (dartOf (x.index j) (codeOf (k := x.index j) (P i))) = loc x ω j (P i) :=
        congrArg (loc x ω j) (dartOf_code (k := x.index j) (P i))
      rwa [h2] at h1
    · refine ⟨i+1, hi, ?_⟩
      have h2 : loc x ω j (dartOf (x.index j) (flipCode (codeOf (k := x.index j) (P i)))) =
          loc x ω j (P (i+1)) :=
        (congrArg (loc x ω j) (dartOf_flip _ _)).trans
          ((congrArg (fun d => loc x ω j (ST1.edgeFlip _ d)) (dartOf_code (k := x.index j) (P i))).trans
            (location_congr (samp x ω j) (hP i hi)))
      rwa [h2] at h1
  by_cases h0 : N = 0
  · subst h0
    refine ⟨0, le_rfl, ?_⟩
    have := hend 0 le_rfl
    have h0 : dartOf (x.index j) ((walkOf (k := x.index j) P 0).at 0) =
        dartOf (x.index j) (walkOf (k := x.index j) P 0).start :=
      congrArg _ (by simp [walkOf, WalkCode.at])
    have h0' := congrArg (vertexLocation (x.finite j ω)) h0
    rw [h0'] at this
    unfold walkPoint
    have he : (walkOf (k := x.index j) P 0).steps.isEmpty = true := by simp [walkOf]
    rw [ite_eq_left he]
    exact this
  have hpos : 0 < N := Nat.pos_of_ne_zero h0
  have he : ¬ (walkOf (k := x.index j) P N).steps.isEmpty = true := by
    rw [List.isEmpty_iff]; intro h; rw [h] at hlen; simp at hlen; omega
  unfold walkPoint
  rw [ite_eq_right he]
  by_cases h1 : t ≤ 0
  · rw [ite_eq_left h1]; exact hedge 0 hpos _
  rw [ite_eq_right h1]
  by_cases h2 : 1 ≤ t
  · rw [ite_eq_left h2, hlen]; exact ⟨N, le_rfl, hend N le_rfl⟩
  rw [ite_eq_right h2]
  simp only
  rw [hlen]
  refine hedge _ ?_ _
  push Not at h1 h2
  have hN : (0:ℝ) < N := by exact_mod_cast hpos
  exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)

/-- In the chart the completed metric is at most the chart metric. -/
def ChartsAbove (x : SpatialData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (ω : Ω) : Prop :=
  ∀ (m : ℕ) (z w : chartWindow m), ENNReal.ofReal (refd x D ω (IGBlueprint.pt (z : ℂ), IGBlueprint.pt (w : ℂ))) ≤
    chartMetric x ξ D m ω (z, w)

/-- Gap2 of the plan. -/
theorem lowerLocal_of_charts {x : SpatialData Ω} {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {c : ℝ≥0}
    {ω : Ω} (hf : FlagFine x ω) (hr : ChartsRigid x ξ D c ω)
    (hm : ChartsAbove x ξ D ω) : LowerLocal x D c ω := by
  intro ρ hρ r hrm N P hP haway p q hp hq B hB
  obtain ⟨m, hm0⟩ := exists_nat_one_div_lt (show 0 < ρ/2 by linarith)
  have hB0 : 0 ≤ B := (div_nonneg (Nat.cast_nonneg _) (b_pos _).le).trans (hB 0)
  have hfar : ∀ {y : ℕ → ST1.Sphere} {l : ST1.Sphere}, Tendsto y atTop (𝓝 l) →
      (∀ k e, ρ ≤ dist (y k) (ST2.standardMarks e)) → ∀ e, ρ ≤ dist l (ST2.standardMarks e) :=
    fun hy h e => ge_of_tendsto' (hy.dist tendsto_const_nhds) fun k => h k e
  have hpf := hfar hp fun k e => haway k 0 (Nat.zero_le _) e
  have hqf := hfar hq fun k e => haway k (N k) le_rfl e
  obtain ⟨zp, hzp⟩ := mem_chartWindow (ρ := ρ) (by linarith) hpf
  obtain ⟨zq, hzq⟩ := mem_chartWindow (ρ := ρ) (by linarith) hqf
  have hchart : Nonempty (chartWindow m) := ⟨zp⟩
  have hemb : IsEmbedding fun z : chartWindow m => (IGBlueprint.pt (z : ℂ) : ST1.Sphere) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
  let C : Set ST1.Sphere := {w | ∀ e, ρ/2 ≤ dist w (ST2.standardMarks e)}
  have hC : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_id.dist continuous_const)
  let K : Set (chartWindow m) := (fun z : chartWindow m => (IGBlueprint.pt (z : ℂ) : ST1.Sphere)) ⁻¹' C
  have hK : IsCompact K := hemb.isInducing.isCompact_preimage' hC.isCompact fun w hw => by
    obtain ⟨z, hz⟩ := mem_chartWindow hm0 hw
    exact ⟨z, hz⟩
  -- walks are drawn in the chart
  have hin := hrm.tendsto_atTop.eventually (hf.walk (ε := ρ/2) (by linarith))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hin
  let W : ℕ → WalkCode := fun k => walkOf (k := x.index (r (k+M))) (P (k+M)) (N (k+M))
  have hWC : ∀ k (t : ℝ), walkPoint (x.finite (r (k+M)) ω) (W k) t ∈ C := by
    intro k t e
    obtain ⟨i, hi, hd⟩ := hM (k+M) (Nat.le_add_left _ _) (P (k+M)) (N (k+M)) (hP (k+M)) t
    have h1 := haway (k+M) i hi e
    have h2 := dist_triangle_left (loc x ω (r (k+M)) (P (k+M) i)) (ST2.standardMarks e)
      (walkPoint (x.finite (r (k+M)) ω) (W k) t)
    linarith
  have hval : ∀ k, (W k).Valid (x.finite (r (k+M)) ω) := fun k => walkOf_valid _ _ _ (hP (k+M))
  have hav : ∀ k, walkAvailable (x.finite (r (k+M)) ω) (W k) ⟨chartWindow m, hchart.some⟩ := by
    intro k
    refine ⟨hval k, ?_⟩
    choose g hg using fun t : unitInterval => mem_chartWindow hm0 (hWC k t)
    refine ⟨⟨g, hemb.isInducing.continuous_iff.mpr ?_⟩, fun t => hg t⟩
    have : (fun z : chartWindow m => (IGBlueprint.pt (z : ℂ) : ST1.Sphere)) ∘ g =
        fun t : unitInterval => walkPoint (x.finite (r (k+M)) ω) (W k) t := funext hg
    rw [this]
    exact (P589.walkPoint_continuous _ _ (hval k)).comp continuous_subtype_val
  have hrs : StrictMono fun k => r (k+M) := fun i j h => hrm (by omega)
  have hprot : S17.Protected (chartPassage x m hchart.some) ω (fun k => r (k+M)) W K zp zq := by
    refine ⟨hrs, hK, fun e => ?_, fun e => ?_, hav, ?_, ?_, fun V _ hV => ?_⟩
    · have := hpf e; rw [← hzp] at this; exact (half_le_self hρ.le).trans this
    · have := hqf e; rw [← hzq] at this; exact (half_le_self hρ.le).trans this
    · rw [hemb.tendsto_nhds_iff]
      rw [hzp]
      refine (hp.comp (tendsto_add_atTop_nat M)).congr fun k => ?_
      refine Eq.trans ?_ (draw_spec (hav k) 0).symm
      exact ((walkPoint_zero _ _).trans (vertexLocation_at (hP (k+M)) (Nat.zero_le _))).symm
    · rw [hemb.tendsto_nhds_iff]
      rw [hzq]
      refine (hq.comp (tendsto_add_atTop_nat M)).congr fun k => ?_
      refine Eq.trans ?_ (draw_spec (hav k) 1).symm
      refine ((walkPoint_one _ _).trans ?_).symm
      have := walkOf_length (k := x.index (r (k+M))) (P (k+M)) (N (k+M))
      change vertexLocation _ (dartOf _ ((W k).at (W k).steps.length)) = _
      rw [this]
      exact vertexLocation_at (hP (k+M)) le_rfl
    · refine Eventually.of_forall fun k => ?_
      rintro _ ⟨t, rfl⟩
      refine hV ?_
      change IGBlueprint.pt (walkDraw (x.finite (r (k+M)) ω) (W k) ⟨chartWindow m, hchart.some⟩ t : ℂ) ∈ C
      rw [draw_spec (hav k) t]
      exact hWC k t
  have hcost : ∀ k, (chartPassage x m hchart.some).cost ω (r (k+M)) (W k) ≤ ENNReal.ofNNReal ⟨B, hB0⟩ := by
    intro k
    change ENNReal.ofReal (((W k).steps.length : ℝ) / b (x.index (r (k+M)))) ≤ _
    have h1 : (W k).steps.length = N (k+M) := walkOf_length (k := x.index (r (k+M))) _ _
    rw [h1, ← ENNReal.ofReal_coe_nnreal (p := ⟨B, hB0⟩)]
    exact ENNReal.ofReal_le_ofReal (hB (k+M))
  have h1 := (hr m hchart).2 _ W K zp zq hprot ⟨B, hB0⟩ (Eventually.of_forall hcost)
  have h2 : liminf (fun k => (chartPassage x m hchart.some).cost ω (r (k+M)) (W k)) atTop ≤
      ENNReal.ofNNReal ⟨B, hB0⟩ :=
    liminf_le_of_le (by isBoundedDefault) fun a ha => by
      obtain ⟨k, hk⟩ := ha.exists
      exact hk.trans (hcost k)
  have h3 := hm m zp zq
  rw [hzp, hzq] at h3
  have h4 : ENNReal.ofReal ((c:ℝ) * refd x D ω (p,q)) ≤ ENNReal.ofReal B := by
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine ((mul_le_mul_right h3 _).trans h1).trans (h2.trans_eq ?_)
    exact (ENNReal.ofReal_eq_coe_nnreal hB0).symm
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp h4

end CriticalFK.P526
