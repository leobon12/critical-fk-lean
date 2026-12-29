import CriticalFK.P526Glue
import CriticalFK.P589Passage

/-! P526, Gap5: the two comparisons of a rigid extraction in the countably many charts; the upper
one read on vertices with free ends. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

theorem edgePoint_zero {k : ℕ} (x : I01.FiniteSample k) (d : DartCode) :
    edgePoint x d 0 = vertexLocation x (dartOf k d) := by
  have h := congrArg (ST4.uniformization (ST1.representative x.1.1).1 x.1.2)
    (P502.liftEdge_zero x.1.1 d)
  exact h

theorem walkPoint_zero {k : ℕ} (x : I01.FiniteSample k) (w : WalkCode) :
    walkPoint x w 0 = vertexLocation x (dartOf k (w.at 0)) := by
  unfold walkPoint
  by_cases h : w.steps.isEmpty
  · have h' : w.steps = [] := List.isEmpty_iff.mp h
    simp [h', WalkCode.at]
  · simp only [h, le_refl, ite_true, Bool.false_eq_true, ite_false]
    exact edgePoint_zero x _

theorem walkPoint_one {k : ℕ} (x : I01.FiniteSample k) (w : WalkCode) :
    walkPoint x w 1 = vertexLocation x (dartOf k (w.at w.steps.length)) := by
  unfold walkPoint
  by_cases h : w.steps.isEmpty
  · have h' : w.steps = [] := List.isEmpty_iff.mp h
    simp [h', WalkCode.at]
  · simp [h]

theorem dartOf_flip (k : ℕ) (d : DartCode) : dartOf k (flipCode d) = ST1.edgeFlip _ (dartOf k d) := by
  rcases d with ⟨a, b⟩; cases b <;> simp [dartOf, flipCode, ST1.edgeFlip]

/-- The vertices of a valid code form a walk of original edges. -/
theorem valid_walk {k : ℕ} (x : I01.FiniteSample k) (w : WalkCode) (hw : w.Valid x) :
    IsWalk (n := k) x.1 (fun i => dartOf k (w.at i)) w.steps.length := fun i hi =>
  (congrArg (S19.origin (n := k) x.1) (dartOf_flip k (w.at i))).symm.trans (hw.2.2.2 i hi)

theorem draw_spec {k : ℕ} {x : I01.FiniteSample k} {w : WalkCode} {q : WalkChart}
    (h : walkAvailable x w q) (t : unitInterval) :
    IGBlueprint.pt (walkDraw x w q t : ℂ) = walkPoint x w t := by
  unfold walkDraw
  rw [dite_eq_left h.2]
  exact h.2.choose_spec t

variable {Ω : Type} [MeasurableSpace Ω]

/-- The local metric of the limit field in the chart `m`. -/
def chartMetric (x : SpatialData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (m : ℕ) (ω : Ω) :
    P02.Distance (chartWindow m) :=
  S02.localMetric ξ D (chartWindow m)
    (IGBlueprint.restrictField (chartWindow m) (ST2.localField 2 (x.state ω).1))

/-- The walks of the maps in the chart `m`, in the unit `b`. -/
def chartPassage (x : SpatialData Ω) (m : ℕ) (z : chartWindow m) :
    S17.PassageData Ω (chartWindow m) (fun _ => WalkCode) :=
  passage x.index x.finite ⟨chartWindow m, z⟩ (fun j => b (x.index j))

/-- Both comparisons in all charts at one sample point. -/
def ChartsRigid (x : SpatialData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (c : ℝ≥0) (ω : Ω) : Prop :=
  ∀ (m : ℕ) (h : Nonempty (chartWindow m)),
    S17.UpperAt (chartPassage x m h.some) (chartMetric x ξ D m ω) c ω ∧
      S17.LowerAt (chartPassage x m h.some) (chartMetric x ξ D m ω) c ω

theorem chartsRigid_ae {x : SpatialData Ω} {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {c : ℝ≥0}
    (hr : LocallyRigid x ξ D c) : ∀ᵐ ω ∂x.law, ChartsRigid x ξ D c ω := by
  refine ae_all_iff.mpr fun m => ?_
  by_cases h : Nonempty (chartWindow m)
  · have h1 := (hr ⟨chartWindow m, h.some⟩ (chartWindow_ordinary m _)).2.2 x.law (mem_singleton _)
    have h2 : (fun j => (b ∘ x.index) j * S18.weight ξ.val 0) = fun j => b (x.index j) := by
      funext j; simp [S18.weight_zero]
    filter_upwards [h1] with ω hω _
    have h3 : ((localComparison x ⟨chartWindow m, h.some⟩ ξ D).passage 0) =
        chartPassage x m h.some := by
      change passage x.index x.finite ⟨chartWindow m, h.some⟩
        (fun j => (b ∘ x.index) j * S18.weight ξ.val 0) = _
      rw [h2]; rfl
    rw [h3] at hω
    exact hω
  · exact Eventually.of_forall fun ω h' => absurd h' h

/-- Gap5 of the plan. -/
theorem upperFree_of_curves {x : SpatialData Ω} {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {c : ℝ≥0} {ω : Ω}
    (hd : IsDist (refd x D ω)) (hr : ChartsRigid x ξ D c ω) (hs : ShortCurves ξ D (x.state ω)) :
    UpperFree x D c ω := by
  intro p q ε hε
  have hc : (0:ℝ) < c + 1 := by positivity
  let e : ℝ≥0 := ⟨ε / (c+1), by positivity⟩
  have he : (0:ℝ) < e := div_pos hε hc
  have hee : (c:ℝ) * e + e = ε := by
    change (c:ℝ) * (ε / (c+1)) + ε / (c+1) = ε
    field_simp
  have heε : (e:ℝ) ≤ ε := by nlinarith [c.2]
  obtain ⟨m, γ, hne, h0, h1, hlen⟩ := hs p q e he
  have hchart : Nonempty (chartWindow m) := ⟨γ 0⟩
  let A : Set (chartWindow m) := {z | dist (IGBlueprint.pt (z : ℂ)) p < e}
  let A' : Set (chartWindow m) := {z | dist (IGBlueprint.pt (z : ℂ)) q < e}
  have hpt : Continuous fun z : chartWindow m => (IGBlueprint.pt (z : ℂ) : ST1.Sphere) :=
    OnePoint.continuous_coe.comp continuous_subtype_val
  have hA : IsOpen A := isOpen_lt (hpt.dist continuous_const) continuous_const
  have hA' : IsOpen A' := isOpen_lt (hpt.dist continuous_const) continuous_const
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hA (γ 0) h0
  obtain ⟨r', hr0', hball'⟩ := Metric.isOpen_iff.mp hA' (γ 1) h1
  have hmono : Monotone (![0, 1] : Fin 2 → unitInterval) := by
    rw [Fin.monotone_iff_le_succ]
    intro i; fin_cases i; exact zero_le_one
  have hfol : S17.StrictlyFollows (S17.oneTube A A' univ) γ := by
    refine ⟨⟨fun i => ?_, fun _ => isOpen_univ⟩, min r r' / 2, half_pos (lt_min hr0 hr0'),
      ![0, 1], hmono, rfl, rfl, fun i => ?_, fun _ _ _ _ _ => mem_univ _⟩
    · fin_cases i
      · exact hA
      · exact hA'
    · have hm : min r r' / 2 < min r r' := half_lt_self (lt_min hr0 hr0')
      fin_cases i
      · exact (Metric.closedBall_subset_ball (hm.trans_le (min_le_left _ _))).trans hball
      · exact (Metric.closedBall_subset_ball (hm.trans_le (min_le_right _ _))).trans hball'
  have hfin : P02.curveLength (chartMetric x ξ D m ω) γ < ∞ :=
    hlen.trans_lt ENNReal.ofReal_lt_top
  filter_upwards [(hr m hchart).1 γ ⟨0, 1, hne⟩ hfin _ hfol e (by exact_mod_cast he)] with j hj
  obtain ⟨w, hw, ⟨t, _, ht0, ht1, hport, _⟩, hcost⟩ := hj
  have a0 : walkDraw (x.finite j ω) w ⟨chartWindow m, hchart.some⟩ (t 0) ∈ A := hport 0
  have a1 : walkDraw (x.finite j ω) w ⟨chartWindow m, hchart.some⟩ (t (Fin.last 1)) ∈ A' :=
    hport (Fin.last 1)
  rw [ht0] at a0
  have ht1' : t (Fin.last 1) = 1 := ht1
  rw [ht1'] at a1
  have b0 : dist (walkPoint (x.finite j ω) w 0) p < e := by
    have h := draw_spec hw 0
    have a0' : dist (IGBlueprint.pt (walkDraw (x.finite j ω) w ⟨chartWindow m, hchart.some⟩ 0 : ℂ)) p < e := a0
    rw [h] at a0'; exact a0'
  have b1 : dist (walkPoint (x.finite j ω) w 1) q < e := by
    have h := draw_spec hw 1
    have a1' : dist (IGBlueprint.pt (walkDraw (x.finite j ω) w ⟨chartWindow m, hchart.some⟩ 1 : ℂ)) q < e := a1
    rw [h] at a1'; exact a1'
  rw [walkPoint_zero] at b0
  rw [walkPoint_one] at b1
  refine ⟨dartOf _ (w.at 0), dartOf _ (w.at w.steps.length), b0.trans_le heε, b1.trans_le heε, ?_⟩
  have hn : 0 ≤ refd x D ω (p,q) := hd.nonneg p q
  have d1 : ENNReal.ofReal ((w.steps.length : ℝ) / b (x.index j)) ≤
      ENNReal.ofReal ((c:ℝ) * (refd x D ω (p,q) + e) + e) := by
    refine hcost.trans ?_
    have h2 : ENNReal.ofReal ((c:ℝ) * (refd x D ω (p,q) + e) + e) =
        c * ENNReal.ofReal (refd x D ω (p,q) + e) + e := by
      rw [ENNReal.ofReal_add (p := (c:ℝ) * (refd x D ω (p,q) + e)) (q := (e:ℝ)) (by positivity) e.coe_nonneg,
        ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    rw [h2]
    exact add_le_add (mul_le_mul_right hlen _) le_rfl
  have d2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp d1
  have d3 := (valid_walk (x.finite j ω) w hw.1).distance
  have d4 : cost x ω j (dartOf _ (w.at 0)) (dartOf _ (w.at w.steps.length)) ≤
      (w.steps.length : ℝ) / b (x.index j) := div_le_div_of_nonneg_right d3 (b_pos _).le
  refine (d4.trans d2).trans_eq ?_
  rw [← hee]; ring

end CriticalFK.P526
