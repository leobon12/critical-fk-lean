import CriticalFK.P2164Labels
import CriticalFK.P1115

/-! P2164: the callers of a chart and the numbers of their targets are a countable Borel index. It decides which seeds are drawn again. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P2164
open I01 P564 P1192 P2126
open P1302 (setTape)

variable (c : FiniteChartCode)

def chartSet : Finset S12.Address := (chart_finite c).toFinset

theorem mem_chartSet {a : S12.Address} : a ∈ chartSet c ↔ a ∈ chartCallers c := by simp [chartSet]

abbrev Idx := Σ k : ℕ, Σ M : ST1.F (ST4.size k), ST1.Flag (ST4.size k) × (chartSet c → Option (FanCaller (ST1.representative M)) × Option ℕ)

instance : MeasurableSpace (Idx c) := ⊤
instance : DiscreteMeasurableSpace (Idx c) := ⟨fun _ => trivial⟩
instance idx_countable : Countable (Idx c) := by unfold Idx; infer_instance

def index (x : PalmSample) : Idx c := ⟨x.1, x.2.1.1.1, x.2.2, fun a => (mosaicCaller x a, if Swept c a then targetPoolIndex x a else none)⟩

theorem index_measurable : Measurable (index c) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  let f : ST1.F (ST4.size k) × Seeds → Idx c := fun q => index c (tapeAt q.1 t (ST1.cornerMarks _,q.2))
  have hf : Measurable f := measurable_from_prod_countable_right fun M => by
    have h1 : Measurable fun u : Seeds => fun a : chartSet c =>
        ((mosaicCaller (tapeAt M t (ST1.cornerMarks _,u)) a, if Swept c a then targetPoolIndex (tapeAt M t (ST1.cornerMarks _,u)) a else none) :
          Option (FanCaller (ST1.representative M)) × Option ℕ) :=
      measurable_pi_iff.2 fun a => (mosaicCaller_measurable (P564.corner M) t a.1).prodMk (by
        by_cases h : Swept c a
        · simp only [h, ite_true]
          exact fun s _ => P536.poolIndex_measurable (M := M) (t := t) a.1 (@MeasurableSet.of_discrete _ IGBlueprint.optionSigma _ s)
        · simp only [h, ite_false]; exact measurable_const)
    exact (measurable_of_countable (fun d : chartSet c → Option (FanCaller (ST1.representative M)) × Option ℕ => (⟨k,M,t,d⟩ : Idx c))).comp h1
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 := P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  obtain ⟨⟨M, a⟩, u⟩ := x
  have h1 : ∀ b, mosaicCaller (tapeAt M t (a, u)) b = mosaicCaller (tapeAt M t (ST1.cornerMarks _,u)) b := mosaicCaller_marks _ _ rfl
  have h2 : ∀ b, targetPoolIndex (tapeAt M t (a, u)) b = targetPoolIndex (tapeAt M t (ST1.cornerMarks _,u)) b := fun b => by
    unfold targetPoolIndex
    rw [h1]
    cases mosaicCaller (tapeAt M t (ST1.cornerMarks _,u)) b <;> rfl
  exact congrArg (fun d => (⟨k,M,t,d⟩ : Idx c)) (funext fun b => Prod.ext (h1 b)
    (congrArg (fun o : Option ℕ => if Swept c b then o else none) (h2 b)))

variable {c}

/-- Two samples with one index are one map with two tapes. -/
theorem index_cases {Q : PalmSample → PalmSample → Prop}
    (H : ∀ (k : ℕ) (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (v w : Tape M),
      (∀ a ∈ chartCallers c, mosaicCaller (tapeAt M t v) a = mosaicCaller (tapeAt M t w) a ∧
        (Swept c a → targetPoolIndex (tapeAt M t v) a = targetPoolIndex (tapeAt M t w) a)) → Q (tapeAt M t v) (tapeAt M t w))
    {x y : PalmSample} (h : index c x = index c y) : Q x y := by
  obtain ⟨k,⟨⟨M,a⟩,u⟩,t⟩ := x
  obtain ⟨k',⟨⟨M',a'⟩,u'⟩,t'⟩ := y
  simp only [index, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  refine H k M t (a,u) (a',u') fun b hb => ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj (congrFun h ⟨b, (mem_chartSet c).2 hb⟩)
  exact ⟨h1, fun hs => by rwa [ite_eq_left hs, ite_eq_left hs] at h2⟩

theorem pool_index {x y : PalmSample} (h : index c x = index c y) {a : S12.Address} (ha : a ∈ chartCallers c) : poolAt x a = poolAt y a :=
  index_cases (Q := fun x y => poolAt x a = poolAt y a) (fun k M t v w H => by
    unfold poolAt; rw [(H a ha).1]) h

theorem coin_index {x y : PalmSample} (h : index c x = index c y) : coinKey x = coinKey y :=
  index_cases (Q := fun x y => coinKey x = coinKey y) (fun _ _ _ _ _ _ => rfl) h

theorem free_index {x y : PalmSample} (h : index c x = index c y) {a : S12.Address} (ha : a ∈ chartCallers c) (k : ℕ) :
    freeSeeds c x a k = freeSeeds c y a k :=
  index_cases (Q := fun x y => freeSeeds c x a k = freeSeeds c y a k) (fun j M t v w H => by
    have h1 : ∀ (d : FanCaller (ST1.representative M)) s, Barred c (tapeAt M t v) d k s ↔ Barred c (tapeAt M t w) d k s := fun d s =>
      exists_congr fun b => exists_congr fun u => and_congr_right fun hs => by
        obtain ⟨g1, g2⟩ := H b ⟨_, hs, List.prefix_rfl⟩
        rw [g1, g2 ⟨u, hs⟩]
    unfold freeSeeds
    rw [(H a ha).1]
    cases mosaicCaller (tapeAt M t w) a with
    | none => rfl
    | some d => exact Set.ext fun u => forall₂_congr fun s _ => not_congr (h1 d s)) h

theorem label_index {x y : PalmSample} (h : index c x = index c y) {a : S12.Address} (ha : a ∈ chartCallers c) : seedLabel x a = seedLabel y a :=
  index_cases (Q := fun x y => seedLabel x a = seedLabel y a) (fun k M t v w H => by
    funext u
    unfold seedLabel; rw [(H a ha).1]
    cases mosaicCaller (tapeAt M t w) a <;> rfl) h

theorem born_index {x y : PalmSample} (h : index c x = index c y) {a : S12.Address} (ha : a ∈ chartCallers c) : P2126.Born x a = P2126.Born y a :=
  index_cases (Q := fun x y => P2126.Born x a = P2126.Born y a) (fun k M t v w H => by
    unfold P2126.Born; rw [(H a ha).1]) h

/-- The index reads the callers and the numbers of the targets which are swept. -/
theorem index_congr {x : PalmSample} {u : Seeds} (h : ∀ a ∈ chartCallers c, mosaicCaller (setTape x u) a = mosaicCaller x a)
    (h' : ∀ a, Swept c a → targetPoolIndex (setTape x u) a = targetPoolIndex x a) : index c (setTape x u) = index c x := by
  refine congrArg (fun d => (⟨x.1,x.2.1.1.1,x.2.2,d⟩ : Idx c)) (funext fun b => Prod.ext (h b ((mem_chartSet c).1 b.2)) ?_)
  by_cases hs : Swept c b
  · exact (ite_eq_left hs).trans ((h' b hs).trans (ite_eq_left hs).symm)
  · exact (ite_eq_right hs).trans (ite_eq_right hs).symm

theorem index_back {x : PalmSample} {u : Seeds} (h : index c (setTape x u) = index c x) {a : S12.Address} (ha : Swept c a) :
    mosaicCaller (setTape x u) a = mosaicCaller x a ∧ targetPoolIndex (setTape x u) a = targetPoolIndex x a := by
  obtain ⟨k,⟨⟨M,b⟩,w⟩,t⟩ := x
  simp only [index, setTape, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (congrFun h ⟨a, (mem_chartSet c).2 ha.chart⟩)
  exact ⟨h1, by rwa [ite_eq_left ha, ite_eq_left ha] at h2⟩

theorem slot_measurable {n : ℕ+} {M : ST1.Decorated n} (d : FanCaller M) : Measurable (P2126.seedSlot d) :=
  (measurable_of_countable (fun i : Option (Fin d.originalRim.length) => i.bind (fun v => d.originalRim[v.val]?))).comp
    (cyclicSlot_measurable d.originalRim.length)

theorem free_measurable {a : S12.Address} (ha : a ∈ chartCallers c) (k : ℕ) :
    Measurable fun z : PalmSample × ℝ => z.2 ∈ freeSeeds c z.1 a k := by
  refine measurable_glue (f := fun x u => u ∈ freeSeeds c x a k) (index_measurable c) (fun x => ?_) fun x y h => by
    simp only [free_index h ha k]
  unfold freeSeeds
  cases mosaicCaller x a with
  | none => exact measurable_const
  | some d => exact (measurable_of_countable (fun o : Option ℕ => ∀ t, o = some t → ¬ Barred c x d k t)).comp (slot_measurable d)

theorem label_measurable {a : S12.Address} (ha : a ∈ chartCallers c) : Measurable fun z : PalmSample × ℝ => seedLabel z.1 a z.2 := by
  refine measurable_glue (f := fun x u => seedLabel x a u) (index_measurable c) (fun x => ?_) fun x y h => label_index h ha
  unfold seedLabel
  cases mosaicCaller x a with
  | none => exact measurable_const
  | some d =>
    have h : Measurable (rimPlace d ∘ P2126.seedSlot d) := (measurable_of_countable _).comp (slot_measurable d)
    exact h

variable {S : Finset (S12.Address × ℕ)}

theorem tape_measurable (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) : Measurable fun z : PalmSample × (S → ℝ) => newTape z.1 S z.2 := by
  have hK : Measurable fun x : PalmSample => fun e : S => poolAt x e.1.1 := measurable_pi_iff.2 fun e =>
    measurable_fibres _ (index_measurable c) fun x y h => pool_index h (hS _ e.2)
  refine measurable_pi_iff.2 fun q => ?_
  have key := measurable_varying (f := fun (z : PalmSample × (S → ℝ)) (K : S → List ℕ) =>
    if h : ∃ e : S, q = ((2,K e,e.1.2) : SeedKey) then z.2 h.choose else z.1.2.1.2 q) (fun K => by
      by_cases h : ∃ e : S, q = ((2,K e,e.1.2) : SeedKey)
      · simp only [h, dite_true]; exact (measurable_pi_apply _).comp measurable_snd
      · simp only [h, dite_false]; exact (measurable_pi_apply q).comp (P562.palmTape_measurable.comp measurable_fst)) (hK.comp measurable_fst)
  exact key

theorem relabel_measurable (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) : Measurable fun z : PalmSample × (S → ℝ) => relabel z.1 S z.2 :=
  P1302.setTape_measurable.comp (measurable_fst.prodMk (tape_measurable hS))

/-- The code of the chart is c. -/
def CodeIs (c : FiniteChartCode) (P : ℝ) (z : PalmSample × MosaicMarks) : Prop := finiteChartCode z.1 P c.key.requests z.2 c.groups = c

theorem code_measurable (c : FiniteChartCode) (P : ℝ) : Measurable (CodeIs c P) := by
  refine P564.measurable_fibres _ ((P536.codeOf_measurable P c.key.requests).prodMk
    ((P536.chartKeys_measurable c.key.requests).comp measurable_fst)) fun z z' he => ?_
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  exact congrArg (· = c) (P536.chartCode_congr h1 h2)

end CriticalFK.P2164
