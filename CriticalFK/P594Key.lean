import CriticalFK.P594Raw

/-! P594: the limits of tree, blocks and weights for one hole. The law for the map with
n edges is a density, read from the embedded input, times the law of random size. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P594
open I01

variable {c : FiniteChartCode}

/-! Functions of the limits. -/

def limCut (E : Finset S12.Address) (m : ℕ) (A : ℕ → Set PrimaryReading)
    (v : PrimaryReading) (i : ℕ) : ℝ :=
  if Active E (addr i) ∧ v ∈ A i then cutoff m (perimOf (v.1.1 (addr i))) else 0

def limNodes (E : Finset S12.Address) (T : S12.PrimaryInput) : E → Node := fun e => T e

def total (T : S12.PrimaryInput) : ℝ := (nodeArea (T []) + nodeArea (T [0])).toReal

def limFilled (E : Finset S12.Address) (l : S12.Address) (T : S12.PrimaryInput) : E → Node := fun e =>
  if Above e l then setArea (ENNReal.ofReal ((nodeArea (T e)).toReal + 1 - total T)) (T e) else T e

def limMass (K : ℝ) (l : S12.Address) (T : S12.PrimaryInput) : ℝ :=
  min K (S03.d (perimOf (T l)) (1 - (total T - (nodeArea (T l)).toReal)))

theorem limCut_nonneg (E m A) (v : PrimaryReading) (i : ℕ) : 0 ≤ limCut E m A v i := by
  unfold limCut; split_ifs; exacts [cutoff_nonneg _ _, le_rfl]

theorem limCut_le (E m A) (v : PrimaryReading) (i : ℕ) : limCut E m A v i ≤ 1 := by
  unfold limCut; split_ifs; exacts [cutoff_le _ _, zero_le_one]

theorem measurable_perimOf : Measurable perimOf := by
  have he : ∀ i : Fin 2, Measurable fun w : S12.SidePath => w 0 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable.comp
      (GMCTilings.CadlagPath.measurable_eval 0)
  have hp : Measurable fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 :=
    measurable_snd.snd.snd.snd.snd.snd.fst
  have hw : ∀ i : Fin 2, Measurable fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 0 i := fun i =>
    (he i).comp hp
  exact measurable_const.sumElim ((hw 0).add (hw 1))

theorem measurable_limWeight (E : Finset S12.Address) (m : ℕ) {A : ℕ → Set PrimaryReading}
    (hA : ∀ i, MeasurableSet (A i)) (k : ℕ) :
    Measurable fun v => firstWeight (limCut E m A v) k := by
  have h : ∀ i, Measurable fun v => limCut E m A v i := fun i => by
    unfold limCut
    have hn : Measurable fun v : PrimaryReading => cutoff m (perimOf (v.1.1 (addr i))) :=
      (cutoff_continuous m).measurable.comp (measurable_perimOf.comp
        ((measurable_pi_apply (addr i)).comp measurable_fst.fst))
    by_cases ha : Active E (addr i)
    · simp only [ha, true_and]
      exact Measurable.ite (hA i) hn measurable_const
    · simp only [ha, false_and, ite_false]
      exact measurable_const
  exact (h k).mul (Finset.measurable_fun_prod _ fun i _ => measurable_const.sub (h i))

theorem measurable_area (a : S12.Address) : Measurable fun T : S12.PrimaryInput => nodeArea (T a) :=
  continuous_nodeArea.measurable.comp (measurable_pi_apply a)

theorem measurable_total : Measurable total :=
  ((measurable_area []).add (measurable_area [0])).ennreal_toReal

theorem measurable_limFilled (E : Finset S12.Address) (l : S12.Address) :
    Measurable (limFilled E l) := by
  refine measurable_pi_iff.2 fun e => ?_
  unfold limFilled
  split_ifs
  · exact continuous_setArea.measurable.comp
      (((((measurable_area e.val).ennreal_toReal.add_const 1).sub measurable_total).ennreal_ofReal).prodMk
        (measurable_pi_apply e.val))
  · exact measurable_pi_apply e.val

theorem measurable_limNodes (E : Finset S12.Address) : Measurable (limNodes E) :=
  measurable_pi_iff.2 fun e => measurable_pi_apply e.val

theorem measurable_d : Measurable fun q : ℝ × ℝ => S03.d q.1 q.2 := by
  unfold S03.d
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
    measurable_const

theorem measurable_limMass (K : ℝ) (l : S12.Address) : Measurable (limMass K l) := by
  refine measurable_const.min (measurable_d.comp ((measurable_perimOf.comp
    (measurable_pi_apply l)).prodMk (measurable_const.sub
      (measurable_total.sub (measurable_area l).ennreal_toReal))))

theorem limMass_nonneg {K : ℝ} (hK : 0 ≤ K) (l : S12.Address) (T : S12.PrimaryInput) :
    0 ≤ limMass K l T := le_min hK (P188.d_nonneg _ _)

/-! What is used of one surface. -/

structure Facts {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (F : LocalReaders)
    (L : BlockLimits Ω) : Prop where
  prob : IsProbabilityMeasure x.primary.law
  finite : ∀ j, Measurable (x.primary.finite j)
  borel : F.Borel
  blocks : ActualBlockLimits x.primary F L
  reading : AEMeasurable (primaryReading x.primary) (x.primary.law.prod mosaicMarkLaw)
  labels : PrimaryLabels x.primary
  area : ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => pairAreaUnit (x.primary.scale j) *
    (2 * ((x.primary.finite j ω).1 + 1) : ℝ)) atTop (𝓝 (Real.exp (2 * x.height ω)))

theorem facts_of {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}
    {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (h : IsSurfaceBlocks κ x T F L) :
    Facts x F L := by
  obtain ⟨hs, -, -, hF, -, hL, -⟩ := h
  obtain ⟨hp, hm⟩ := P589.SurfaceInputMeasurable_of κ Ω x hs
  have hr : AEMeasurable (primaryReading x.primary) (x.primary.law.prod mosaicMarkLaw) := by
    have h1 : AEMeasurable (fun z : Ω × MosaicMarks => surfaceInput x z.1)
        (x.primary.law.prod mosaicMarkLaw) :=
      hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact ((measurable_fst.comp_aemeasurable h1).prodMk
      (measurable_snd.snd.comp_aemeasurable h1)).prodMk measurable_snd.aemeasurable
  cases κ with
  | free =>
    exact ⟨hp, fun j => (hs.1.1.1.2.1 j).2.1, hF, hL, hr, hs.1.1.1.2.2.2.2.2.2.2.1,
      hs.1.2.2.2.2.2.mono fun ω hω => hω.2.2.2.2.2.2.2⟩
  | unit n =>
    exact ⟨hp, fun j => (hs.1.2.2.1 j).1, hF, hL, hr, hs.1.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1.mono fun ω hω => hω.2.2.2.2.2.2.2⟩

/-- The holes of one surface, over all addresses. -/
def Holes {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (L : BlockLimits Ω)
    (c : FiniteChartCode) (A : ℕ → Set PrimaryReading) (B : ℕ → Set ChartInput) : Prop :=
  (∀ i, MeasurableSet (A i)) ∧ (∀ i, MeasurableSet (B i)) ∧
    ∀ᵐ z ∂allChartMeasure p c, ∀ i,
      Tendsto (fun j => (diskPerimeter (addr i) (p.finite j z.1) : ℝ) / p.scale j) atTop
        (𝓝 (perimOf ((p.limit z.1).tree (addr i)))) ∧
      (0 < perimOf ((p.limit z.1).tree (addr i)) →
        (∀ᶠ j in atTop, (IsHole c (p.scale j) (addr i) (place p j z) ↔ primaryReading p z ∈ A i)) ∧
        (primaryReading p z ∈ A i ↔ ((p.limit z.1).tree,(L.cut c z).1) ∈ B i))

theorem holes_of (hL : HoleLimits) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind}
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
    (h : IsSurfaceBlocks κ x T F L) (hc : c.Separable) (hn : NoOverlap c) :
    ∃ A B, Holes x.primary L c A B := by
  have key : ∀ i, ∃ (A : Set PrimaryReading) (B : Set ChartInput), MeasurableSet A ∧ MeasurableSet B ∧
      ∀ᵐ z ∂allChartMeasure x.primary c,
      Tendsto (fun j => (diskPerimeter (addr i) (x.primary.finite j z.1) : ℝ) / x.primary.scale j) atTop
        (𝓝 (perimOf ((x.primary.limit z.1).tree (addr i)))) ∧
      (0 < perimOf ((x.primary.limit z.1).tree (addr i)) →
        (∀ᶠ j in atTop, (IsHole c (x.primary.scale j) (addr i) (place x.primary j z) ↔
          primaryReading x.primary z ∈ A)) ∧
        (primaryReading x.primary z ∈ A ↔ ((x.primary.limit z.1).tree,(L.cut c z).1) ∈ B)) := by
    intro i
    obtain ⟨A, B, hA, hB, hz⟩ := hL κ Ω x T F L h c hc hn (addr i)
    refine ⟨A, B, hA, hB, hz.mono fun z hz => ?_⟩
    simp only [perimeter_eq] at hz
    exact hz
  choose A B hA hB hz using key
  exact ⟨A, B, hA, hB, ae_all_iff.2 hz⟩

/-! Convergence at one sample. -/

section Point
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {L : BlockLimits Ω}

theorem weight_tendsto {A : ℕ → Set PrimaryReading} {z : Ω × MosaicMarks} (hP : ∀ j, 0 < p.scale j)
    (hz : ∀ i,
      Tendsto (fun j => (diskPerimeter (addr i) (p.finite j z.1) : ℝ) / p.scale j) atTop
        (𝓝 (perimOf ((p.limit z.1).tree (addr i)))) ∧
      (0 < perimOf ((p.limit z.1).tree (addr i)) →
        (∀ᶠ j in atTop, (IsHole c (p.scale j) (addr i) (place p j z) ↔ primaryReading p z ∈ A i))))
    (E : Finset S12.Address) (m k : ℕ) :
    Tendsto (fun j => firstWeight (rawCut c E m (p.scale j) (place p j z)) k) atTop
      (𝓝 (firstWeight (limCut E m A (primaryReading p z)) k)) := by
  exact tendsto_firstWeight (fun i => cut_tendsto m
    (fun j => div_nonneg (Nat.cast_nonneg _) (hP j).le) (hz i).1 fun _ => (hz i).2) k

theorem nodes_tendsto {ω : Ω} (h : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j)
      (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a))) (E : Finset S12.Address) :
    Tendsto (fun j => rawNodes E (p.scale j) (p.finite j ω)) atTop
      (𝓝 (limNodes E (p.limit ω).tree)) := tendsto_pi_nhds.2 fun e => h e

/-- Areas of the disks, in real numbers. -/
theorem area_tendsto {x : ℕ → PalmSample} {u : ℕ → ℝ} {v : Node} {a : S12.Address} {W : ℝ}
    (hu : ∀ j, 0 ≤ u j) (hle : ∀ x, diskSize a x ≤ sphereSize x)
    (h : Tendsto (fun j => ENNReal.ofReal (u j * diskSize a (x j))) atTop (𝓝 (nodeArea v)))
    (hW : Tendsto (fun j => u j * (sphereSize (x j) : ℝ)) atTop (𝓝 W)) :
    Tendsto (fun j => u j * (diskSize a (x j) : ℝ)) atTop (𝓝 (nodeArea v).toReal) := by
  have hfin : nodeArea v ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := W))
      (le_of_tendsto_of_tendsto' h (ENNReal.tendsto_ofReal hW) fun j => ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by exact_mod_cast hle _) (hu j))
  refine ((ENNReal.tendsto_toReal hfin).comp h).congr fun j => ?_
  exact ENNReal.toReal_ofReal (mul_nonneg (hu j) (Nat.cast_nonneg _))

end Point
end CriticalFK.P594
