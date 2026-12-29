import CriticalFK.P655Lift
import CriticalFK.P484Area
import CriticalFK.P659Seeds
import CriticalFK.S48DefsFan

/-! P655: the finite fan input and the limit fan are coupled with nearly equal areas and THE SAME numbers at the root. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P655
open S48 I01

instance seed_prob : IsProbabilityMeasure seedLaw := P659.seed_probability
instance seeds_prob : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance

/-- The keys of the numbers of a list: source, then targets. -/
def slotKey (L : List ℕ) : ℕ → SeedKey
  | 0 => (1, L, 0)
  | j + 1 => (2, L, j)

theorem slotKey_injective (L : List ℕ) : Function.Injective (slotKey L) := by
  intro a b h
  cases a <;> cases b <;> simp_all [slotKey]

abbrev Numbers := ℕ → ℝ
def numbersLaw : Measure Numbers := Measure.infinitePi fun _ => seedLaw
instance : IsProbabilityMeasure numbersLaw := by unfold numbersLaw; infer_instance

theorem numbers_law (L : List ℕ) : seedsLaw.map (fun u => fun n => u (slotKey L n)) = numbersLaw :=
  ReflectedWalk.CTRW.infinitePi_map_comp_injective seedLaw (slotKey_injective L)

/-- The key of the list of the root. -/
def rootKey (D : S08.Filling) : List ℕ := (joinedDisk D.2).elim [] fun J => J.interior.key

/-- Area and numbers of the finite input. -/
def finRead (x : FanInput) : ℝ × Numbers := (P484.fillingArea x.1, fun n => x.2 (slotKey (rootKey x.1) n))

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

def limRead (Φ : FanSpace T Z) (z : Z) : ℝ × Numbers := ((T.disk (Φ.node z [])).totalArea, Φ.marks z [])

theorem measurable_num2 : Measurable (Function.uncurry fun (D : S08.Filling) (u : Seeds) => (fun n => u (slotKey (rootKey D) n) : Numbers)) := by
  refine measurable_from_prod_countable_right fun D => ?_
  refine measurable_pi_iff.2 fun n => ?_
  have h : Measurable fun u : Seeds => u (slotKey (rootKey D) n) := measurable_pi_apply (slotKey (rootKey D) n)
  exact h

theorem measurable_finRead : Measurable finRead :=
  ((Measurable.of_discrete (f := P484.fillingArea)).comp measurable_fst).prodMk measurable_num2

abbrev fillLaw (k : ℕ) : Measure S08.Filling := (S03.criticalDisk k).map (Sigma.mk k : S03.Disk k → S08.Filling)

instance fan_prob (k : ℕ) : IsProbabilityMeasure (fanLaw k) := by unfold fanLaw; infer_instance

theorem finRead_law (k : ℕ) : (fanLaw k).map finRead = ((S48.finiteLaw k).map S48.finiteArea).prod numbersLaw := by
  have h : (S48.finiteLaw k).map S48.finiteArea = (fillLaw k).map P484.fillingArea := by
    have e : S48.finiteArea = P484.fillingArea ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map .of_discrete measurable_fst, P484.finiteLaw_fst]
  rw [h]
  exact (MeasurePreserving.skew_product (μa := fillLaw k) (μc := seedsLaw) (f := P484.fillingArea) ⟨.of_discrete, rfl⟩
    measurable_num2 (.of_forall fun D => numbers_law (rootKey D))).map_eq

theorem limRead_measurable {Φ : FanSpace T Z} (h : IsFan Φ) : Measurable (limRead Φ) :=
  (P484.measurable_area.comp (h.1.2.1.comp (h.2.2.2.2.1 []))).prodMk ((measurable_pi_apply []).comp h.2.2.2.2.2.1)

theorem limRead_law {Φ : FanSpace T Z} (h : IsFan Φ) : Φ.law.map (limRead Φ) = (unitLaw.map LoopDisk.totalArea).prod numbersLaw := by
  have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (h.1.2.1.comp (h.2.2.2.2.1 [])).prodMk h.2.2.2.2.2.1
  have hu : IsProbabilityMeasure unitLaw := by
    have := h.1.1
    rw [← h.1.2.2.2.2.2.1]; exact (Measure.isProbabilityMeasure_map_iff h.1.2.1.aemeasurable).2 inferInstance
  have hg : Measurable (Prod.map LoopDisk.totalArea fun m : List ℕ → ℕ → ℝ => m []) := P484.measurable_area.prodMap (measurable_pi_apply [])
  have e : limRead Φ = Prod.map LoopDisk.totalArea (fun m : List ℕ → ℕ → ℝ => m []) ∘ fun z => (T.disk (Φ.node z []), Φ.marks z) := rfl
  rw [e, ← Measure.map_map hg hm, h.2.2.2.2.2.2.1,
    ← Measure.map_prod_map _ _ P484.measurable_area (measurable_pi_apply [])]
  congr 1
  exact Measure.infinitePi_map_eval (fun _ : List ℕ => numbersLaw) []

/-- **The coupling of the roots.** -/
theorem couple_roots [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z} (h : IsFan Φ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∃ Q : Measure (FanInput × Z), IsProbabilityMeasure Q ∧ Q.map Prod.fst = fanLaw k ∧ Q.map Prod.snd = Φ.law ∧
      Q {q | ¬ (|(finRead q.1).1 - (limRead Φ q.2).1| < ε ∧ (finRead q.1).2 = (limRead Φ q.2).2)} ≤ ENNReal.ofReal δ := by
  have := h.2.2.2.1
  have hu : IsProbabilityMeasure unitLaw := by
    have := h.1.1
    rw [← h.1.2.2.2.2.2.1]; exact (Measure.isProbabilityMeasure_map_iff h.1.2.1.aemeasurable).2 inferInstance
  have p1 : ∀ k, IsProbabilityMeasure ((S48.finiteLaw k).map S48.finiteArea) := fun k =>
    (Measure.isProbabilityMeasure_map_iff P484.measurable_finiteArea.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (unitLaw.map LoopDisk.totalArea) := (Measure.isProbabilityMeasure_map_iff P484.measurable_area.aemeasurable).2 inferInstance
  filter_upwards [P484.couple_readouts (μ := fun k => (S48.finiteLaw k).map S48.finiteArea) (ν := unitLaw.map LoopDisk.totalArea) (a := id) (b := id)
    measurable_id measurable_id (fun φ => by simpa only [Measure.map_id] using P484.area_tendsto φ) hε hδ] with k ⟨R, r1, r2, r3, r4⟩
  let g : (ℝ × ℝ) × Numbers → (ℝ × Numbers) × (ℝ × Numbers) := fun p => ((p.1.1, p.2), (p.1.2, p.2))
  have hg : Measurable g := (measurable_fst.fst.prodMk measurable_snd).prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hR : IsProbabilityMeasure ((R.prod numbersLaw).map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have e1 : ((R.prod numbersLaw).map g).map Prod.fst = (fanLaw k).map finRead := by
    rw [Measure.map_map measurable_fst hg, finRead_law, ← r2]
    have h1 := Measure.map_prod_map R numbersLaw (f := Prod.fst) (g := id) measurable_fst measurable_id
    rw [Measure.map_id] at h1
    exact h1.symm
  have e2 : ((R.prod numbersLaw).map g).map Prod.snd = Φ.law.map (limRead Φ) := by
    rw [Measure.map_map measurable_snd hg, limRead_law h, ← r3]
    have h1 := Measure.map_prod_map R numbersLaw (f := Prod.snd) (g := id) measurable_snd measurable_id
    rw [Measure.map_id] at h1
    exact h1.symm
  have hC : MeasurableSet {p : (ℝ × Numbers) × (ℝ × Numbers) | ¬ (|p.1.1 - p.2.1| < ε ∧ p.1.2 = p.2.2)} :=
    ((measurableSet_lt (f := fun p : (ℝ × Numbers) × (ℝ × Numbers) => |p.1.1 - p.2.1|) (measurable_fst.fst.sub measurable_snd.fst).abs measurable_const).inter
      (measurableSet_eq_fun (f := fun p : (ℝ × Numbers) × (ℝ × Numbers) => p.1.2) (g := fun p => p.2.2) measurable_fst.snd measurable_snd.snd)).compl
  obtain ⟨Q, q1, q2, q3, q4⟩ := lift_coupling (fanLaw k) Φ.law measurable_finRead (limRead_measurable h) _ e1 e2 hC
  refine ⟨Q, q1, q2, q3, ?_⟩
  refine q4.le.trans ?_
  rw [Measure.map_apply hg hC]
  have : g ⁻¹' {p : (ℝ × Numbers) × (ℝ × Numbers) | ¬ (|p.1.1 - p.2.1| < ε ∧ p.1.2 = p.2.2)} = {p : ℝ × ℝ | ε ≤ |id p.1 - id p.2|} ×ˢ univ := by
    ext p; simp [g]
  rw [this, Measure.prod_prod, measure_univ, mul_one]
  exact r4

/-- Two of the numbers do not add to an integer. -/
theorem no_wrap (j : ℕ) : ∀ᵐ m ∂numbersLaw, Int.fract (m (j + 1) + m 0) ≠ 0 := by
  have hi : IndepFun (fun m : Numbers => m 0) (fun m : Numbers => m (j + 1)) numbersLaw :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw) (X := fun _ x => x) fun _ => measurable_id).indepFun (Nat.succ_ne_zero j).symm
  have hp := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable (measurable_pi_apply (j + 1)).aemeasurable).1 hi
  have h0 : ∀ n : ℕ, numbersLaw.map (fun m : Numbers => m n) = seedLaw := fun n => Measure.infinitePi_map_eval (fun _ : ℕ => seedLaw) n
  rw [h0, h0] at hp
  have hs : MeasurableSet {p : ℝ × ℝ | Int.fract (p.2 + p.1) = 0} :=
    (measurable_fract.comp (measurable_snd.add measurable_fst)) (measurableSet_singleton 0)
  have hz : (seedLaw.prod seedLaw) {p : ℝ × ℝ | Int.fract (p.2 + p.1) = 0} = 0 := by
    rw [Measure.measure_prod_null hs]
    refine .of_forall fun x => ?_
    have hc : (Prod.mk x ⁻¹' {p : ℝ × ℝ | Int.fract (p.2 + p.1) = 0}).Countable := by
      refine (countable_range fun n : ℤ => (n : ℝ) - x).mono ?_
      intro y hy
      have h1 : Int.fract (y + x) = 0 := hy
      have h2 := Int.floor_add_fract (y + x)
      refine mem_range.2 ⟨⌊y + x⌋, ?_⟩
      linarith
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self (hc.measure_zero volume)
  rw [← hp, Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply (j + 1))) hs] at hz
  refine ae_iff.2 ?_
  have e : {m : Numbers | ¬ Int.fract (m (j + 1) + m 0) ≠ 0} = (fun m : Numbers => (m 0, m (j + 1))) ⁻¹' {p : ℝ × ℝ | Int.fract (p.2 + p.1) = 0} := by
    ext m; exact not_not
  rw [e]; exact hz

theorem source_range : ∀ᵐ m ∂numbersLaw, m 0 ∈ Ico (0 : ℝ) 1 := by
  have h0 : numbersLaw.map (fun m : Numbers => m 0) = seedLaw := Measure.infinitePi_map_eval (fun _ : ℕ => seedLaw) 0
  refine ae_of_ae_map (f := fun m : Numbers => m 0) (measurable_pi_apply 0).aemeasurable (p := fun x => x ∈ Ico (0 : ℝ) 1) ?_
  rw [h0]; exact ae_restrict_mem measurableSet_Ico

end CriticalFK.P655
#print axioms CriticalFK.P655.couple_roots
#print axioms CriticalFK.P655.no_wrap
