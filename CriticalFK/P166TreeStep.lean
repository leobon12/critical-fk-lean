import CriticalFK.P166TreeSystem
import CriticalFK.P166Couple
import CriticalFK.P166Star

/-! One more generation: data of the steps, their laws, and the image under gluing. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

variable {k : ℕ}

def idleD : DData k := (0, ⟨0, 0⟩, fun _ => none)
def idleR : RData k := (0, (0, 0), fun _ => none)

def childD (b : SideLengths) (r : Fin k → DiscreteRequest) (j : ℕ) (w : PeelingSequence) : DData k :=
  if hj : j < k then
    if discreteLeader b w r ⟨j, hj⟩ = ⟨j, hj⟩ ∧ (discreteForkKey b w (r ⟨j, hj⟩)).isSome then
      (2, childDiscreteStart b w (r ⟨j, hj⟩), childDiscreteRequests b w r ⟨j, hj⟩) else idleD
  else idleD

def childR (q : Fin k → RealRequest) (j : ℕ) (v : S07.CornerPath) : RData k :=
  if hj : j < k then
    if realLeader v q ⟨j, hj⟩ = ⟨j, hj⟩ ∧ (realForkKey v (q ⟨j, hj⟩)).isSome then
      (2, childRealStart v (q ⟨j, hj⟩), childRealRequests v q ⟨j, hj⟩) else idleR
  else idleR

lemma measurable_childD (b : SideLengths) (r : Fin k → DiscreteRequest) (j : ℕ) :
    Measurable (childD b r j) :=
  measurable_of_forks b r fun w w' H => by
    unfold childD
    by_cases hj : j < k
    · simp only [hj, dite_true]
      rw [leader_congr' H, key_congr H, start_congr H, requests_congr H]
    · simp only [hj, dite_false]

lemma measurable_childR (q : Fin k → RealRequest) (j : ℕ) : Measurable (childR q j) := by
  unfold childR
  by_cases hj : j < k
  · simp only [hj, dite_true]
    set l : Fin k := ⟨j, hj⟩
    have hq : Measurable fun v : S07.CornerPath => (v, q) := measurable_id.prodMk measurable_const
    have hql : Measurable fun v : S07.CornerPath => (v, q l) := measurable_id.prodMk measurable_const
    refine Measurable.ite ?_ (measurable_const.prodMk ((measurable_childStart'.comp hql).prodMk
      ((measurable_childRequests l).comp hq))) measurable_const
    refine (((measurable_leader l).comp hq) (measurableSet_singleton l)).inter ?_
    simp only [key_isSome_iff]
    exact ((measurable_keyCode.comp hql).fst (measurableSet_singleton 0)).compl
  · simp only [hj, dite_false]; exact measurable_const

lemma law_childD (fuel : ℕ) (b : SideLengths) (r : Fin k → DiscreteRequest) (l : Fin k)
    (w : PeelingSequence) : discLaw fuel (childD b r l w) = discChild fuel b r l w := by
  unfold childD discChild
  simp only [l.2, dite_true, Fin.eta]
  split_ifs
  · simp [discLaw]
  · simp only [discLaw, idleD, ite_true]; rfl

lemma law_childR (h : S07.L5_1) (fuel : ℕ) {q : Fin k → RealRequest} {v : S07.CornerPath}
    (hv : GoodParent q v) (l : Fin k) : realLaw fuel (childR q l v) = realChild fuel q l v := by
  unfold childR realChild
  simp only [l.2, dite_true, Fin.eta]
  split_ifs with hl
  · have h1 := child_valid hv.strict (isSome_ne hl.2)
    have := real_prob h fuel h1.1 h1.2
    simp only [realLaw, realLaw0, Fin.reduceEq, ite_false]
    exact probize_eq _ _
  · simp only [realLaw, realLaw0, idleR, ite_true]
    exact probize_eq _ _

/-- Data of all steps; the reference route is read at the place `o`. -/
def dataD (o : Fin k) (b : SideLengths) (r : Fin k → DiscreteRequest) :
    ℕ → (ℕ → Fin k → PeelingSequence) → DData k
  | 0, _ => (1, b, fun _ => none)
  | j + 1, x => childD b r j (x 0 o)

def dataR (o : Fin k) (z : ℝ × ℝ) (q : Fin k → RealRequest) :
    ℕ → (ℕ → Fin k → S07.CornerPath) → RData k
  | 0, _ => (1, z, fun _ => none)
  | j + 1, x => childR q j (x 0 o)

lemma kernelD (o : Fin k) (fuel : ℕ) (b : SideLengths) (r : Fin k → DiscreteRequest) :
    (fun i x => discLaw fuel (dataD o b r i x)) =
      starKernel ((peelingSequenceLaw b).map fun w _ => w)
        fun j w => discLaw fuel (childD b r j (w o)) := by
  funext i x
  cases i with
  | zero => simp [dataD, starKernel, discLaw]
  | succ j => rfl

lemma kernelR (h : S07.L5_1) (o : Fin k) (fuel : ℕ) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    (q : Fin k → RealRequest) :
    (fun i x => realLaw fuel (dataR o z q i x)) =
      starKernel ((S07.cornerLaw z).map fun v _ => v)
        fun j v => realLaw fuel (childR q j (v o)) := by
  funext i x
  cases i with
  | zero =>
    have := (h.2 z hz).1.1
    simp only [dataR, starKernel, realLaw, realLaw0, one_ne_zero, ite_false, ite_true]
    exact probize_eq _ _
  | succ j => rfl

def glueD (o : Fin k) (b : SideLengths) (r : Fin k → DiscreteRequest)
    (x : ℕ → Fin k → PeelingSequence) : Fin k → PeelingSequence :=
  discGlue b r (x 0 o, fun l => x (l + 1))
def glueR (o : Fin k) (q : Fin k → RealRequest) (x : ℕ → Fin k → S07.CornerPath) :
    Fin k → S07.CornerPath := realGlue q (x 0 o, fun l => x (l + 1))

lemma measurable_diag {X : Type} [MeasurableSpace X] : Measurable fun (w : X) (_ : Fin k) => w :=
  Measurable.of_eval fun _ => measurable_id

lemma measurable_glueD (o : Fin k) (b : SideLengths) (r : Fin k → DiscreteRequest) :
    Measurable (glueD o b r) :=
  (measurable_discGlue b r).comp (((measurable_pi_apply o).comp (measurable_pi_apply 0)).prodMk
    (Measurable.of_eval fun _ => measurable_pi_apply _))

lemma measurable_glueR (o : Fin k) (q : Fin k → RealRequest) : Measurable (glueR o q) :=
  (measurable_realGlue q).comp (((measurable_pi_apply o).comp (measurable_pi_apply 0)).prodMk
    (Measurable.of_eval fun _ => measurable_pi_apply _))

lemma glueD_trunc (o : Fin k) (b : SideLengths) (r : Fin k → DiscreteRequest)
    (x : ℕ → Fin k → PeelingSequence) : glueD o b r (trunc deadD (k + 1) x) = glueD o b r x := by
  unfold glueD
  have : (fun l : Fin k => trunc deadD (k + 1) x (l + 1)) = fun l : Fin k => x (l + 1) :=
    funext fun l => trunc_apply _ (by have := l.2; omega) _
  rw [this, trunc_apply _ (by omega)]

lemma glueR_trunc (o : Fin k) (q : Fin k → RealRequest) (x : ℕ → Fin k → S07.CornerPath) :
    glueR o q (trunc deadR (k + 1) x) = glueR o q x := by
  unfold glueR
  have : (fun l : Fin k => trunc deadR (k + 1) x (l + 1)) = fun l : Fin k => x (l + 1) :=
    funext fun l => trunc_apply _ (by have := l.2; omega) _
  rw [this, trunc_apply _ (by omega)]

/-- **Law of the glued discrete records.** -/
theorem law_glueD (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b)) (o : Fin k) (fuel : ℕ)
    (b : SideLengths) (r : Fin k → DiscreteRequest) :
    (sequentialLaw deadD (fun i x => discLaw fuel (dataD o b r i x)) (k + 1)).map (glueD o b r) =
      targetTreeLaw (fuel + 1) b r := by
  have := hp b
  have ho : Measurable fun w : Fin k → PeelingSequence => w o := measurable_pi_apply o
  have hQ : ∀ j, Measurable fun w : Fin k → PeelingSequence => discLaw fuel (childD b r j (w o)) :=
    fun j => by
      have h1 := countable_starts
      have h2 := countable_occurrence
      exact (measurable_of_countable (discLaw (k := k) fuel)).comp ((measurable_childD b r j).comp ho)
  have hΨ : Measurable fun p : (Fin k → PeelingSequence) × (Fin k → Fin k → PeelingSequence) =>
      discGlue b r (p.1 o, p.2) :=
    (measurable_discGlue b r).comp ((ho.comp measurable_fst).prodMk measurable_snd)
  have H := star_map deadD (μ0 := peelingSequenceLaw b) (measurable_diag (k := k)) hQ
    (fun j w => discLaw_prob hp fuel _) k hΨ
  rw [kernelD]
  refine H.trans ?_
  rw [disc_succ]
  congr 1
  funext w
  congr 2
  funext l
  exact law_childD fuel b r l w

/-- **Law of the glued real records.** -/
theorem law_glueR (h : S07.L5_1) (o : Fin k) (fuel : ℕ) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    {q : Fin k → RealRequest} (hq : ValidRequests z q) :
    (sequentialLaw deadR (fun i x => realLaw fuel (dataR o z q i x)) (k + 1)).map (glueR o q) =
      realTargetTreeLaw (fuel + 1) z q := by
  have := (h.2 z hz).1.1
  have ho : Measurable fun w : Fin k → S07.CornerPath => w o := measurable_pi_apply o
  have hQ : ∀ j, Measurable fun w : Fin k → S07.CornerPath => realLaw fuel (childR q j (w o)) :=
    fun j => (measurable_realLaw h fuel).comp ((measurable_childR q j).comp ho)
  have hΨ : Measurable fun p : (Fin k → S07.CornerPath) × (Fin k → Fin k → S07.CornerPath) =>
      realGlue q (p.1 o, p.2) :=
    (measurable_realGlue q).comp ((ho.comp measurable_fst).prodMk measurable_snd)
  have H := star_map deadR (μ0 := S07.cornerLaw z) (measurable_diag (k := k)) hQ
    (fun j w => realLaw_prob fuel _) k hΨ
  rw [kernelR h o fuel hz]
  refine H.trans ?_
  rw [real_succ]
  unfold Measure.bind
  congr 1
  refine Measure.map_congr ?_
  filter_upwards [good_ae h hz hq] with v hv
  congr 2
  funext l
  exact law_childR h fuel hv l

/-- Law of the reference route. -/
theorem law_first (h : S07.L5_1) (o : Fin k) (fuel : ℕ) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    (q : Fin k → RealRequest) (m : ℕ) :
    (sequentialLaw deadR (fun i x => realLaw fuel (dataR o z q i x)) (m + 1)).map (fun x => x 0 o) =
      S07.cornerLaw z := by
  have := (h.2 z hz).1.1
  have ho : Measurable fun w : Fin k → S07.CornerPath => w o := measurable_pi_apply o
  have hQ : ∀ j, Measurable fun w : Fin k → S07.CornerPath => realLaw fuel (childR q j (w o)) :=
    fun j => (measurable_realLaw h fuel).comp ((measurable_childR q j).comp ho)
  have H := star_map deadR (μ0 := S07.cornerLaw z) (measurable_diag (k := k)) hQ
    (fun j w => realLaw_prob fuel _) m
    (Ψ := fun p : (Fin k → S07.CornerPath) × (Fin m → Fin k → S07.CornerPath) => p.1 o)
    (ho.comp measurable_fst)
  rw [kernelR h o fuel hz]
  refine H.trans ?_
  have hc : ∀ v : S07.CornerPath, (Measure.pi fun j : Fin m => realLaw fuel (childR q j v)).map
      (fun _ => v) = Measure.dirac v := fun v => by
    have := fun j : Fin m => realLaw_prob fuel (childR q j v)
    rw [Measure.map_const, measure_univ, one_smul]
  simp only [hc]
  exact Measure.bind_dirac

end CriticalFK.P166
