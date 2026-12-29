import CriticalFK.P551Basic
import CriticalFK.P532Discrete

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P551
open I01

instance {n : ℕ+} (M : ST1.Decorated n) : Countable (FanCaller M) :=
  Function.Injective.countable (f := fun c : FanCaller M =>
    (c.disk,c.poolKey,c.originalRim,c.eligible,c.sourceIndex,c.fresh,c.positive))
    (by rintro ⟨a,b,c,d,e,f,g⟩ ⟨h,i,j,k,l,m,n⟩ he; simpa using he)
instance {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (FanCaller M) := ⊤
instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (FanCaller M) :=
  ⟨fun _ => trivial⟩

/-- The tape-dependent part of the fan interpreter at a fixed finite map. -/
def SeededFanBorel : Prop :=
  ∀ (k : ℕ) (y : ST1.Sample (ST4.size k))
    (c : FanCaller (ST1.representative y.1)) (P unit : ℝ),
    Measurable (fun u : Seeds => callerMode (y,u) c) ∧
    Measurable (fun u : Seeds => callerTree (y,u) c P unit) ∧
    @Measurable Seeds (FanCaller (ST1.representative y.1)) _ _ (fun u => freshCaller (y,u) c.disk c.positive) ∧
    ∀ u, callerTree (⟨y.1,ST1.cornerMarks _⟩,u) c P unit = callerTree (y,u) c P unit

theorem diskFreshTree_measurable (hfan : SeededFanBorel) {p : ℕ} (D : S03.Disk p) (P unit : ℝ) :
    Measurable (fun u : Seeds => diskFreshTree D u P unit) := by
  unfold diskFreshTree
  split
  · exact measurable_const
  · rename_i J hJ
    have hm := P532.measurable_varying
      (fun c => (hfan _ J.sample c P unit).2.1)
      (hfan _ J.sample ⟨J.interior,[],[],[],0,false,true⟩ P unit).2.2.1
    convert hm using 1
    funext u a
    unfold I01.callerTree
    cases h : descendCaller (J.sample,u) (freshCaller (J.sample,u) J.interior true) a <;>
      simp only [h]

theorem diskQueryTree_measurable (hfan : SeededFanBorel) {p : ℕ} (D : S03.Disk p) (P unit : ℝ)
    (q : DiskEntry) : Measurable (fun u : Seeds => diskQueryTree D u P unit q) := by
  unfold diskQueryTree
  split
  · exact measurable_const
  · rename_i J hJ
    have hm := P532.measurable_varying
      (fun c => (hfan _ J.sample c P unit).2.1)
      (show Measurable (fun u : Seeds =>
        (diskQueryCaller J u q : FanCaller (ST1.representative J.sample.1))) by
          convert (measurable_const (a := diskQueryCaller J (fun _ => 0) q)) using 1
          funext u
          rfl)
    convert hm using 1
    funext u a
    unfold I01.callerTree
    cases h : descendCaller (J.sample,u) (diskQueryCaller J u q) a <;> simp only [h]

theorem referenceReadout_measurable (hfan : SeededFanBorel) (c : FiniteChartCode) (b : Fin c.blocks)
    (P : ℝ) (r : LocalReading c b) (hr : Measurable r) :
    Measurable (fun z : BlockAtom c b × BlockSeeds =>
      (blockParameter z.1 P,blockPayload z.1 z.2 P r)) := by
  apply Measurable.prodMk
  · exact (measurable_of_countable (fun a : BlockAtom c b => blockParameter a P)).comp
      measurable_fst
  · apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      apply Measurable.prodMk
      · exact (measurable_of_countable (fun a : BlockAtom c b =>
          (blockReadout a P (fun _ => 0) i).1)).comp measurable_fst
      · apply Measurable.prodMk
        · exact (measurable_of_countable (fun a : BlockAtom c b =>
            (blockReadout a P (fun _ => 0) i).2.1)).comp measurable_fst
        · exact ((measurable_of_countable (fun a : BlockAtom c b =>
            (blockReadout a P (fun _ => 0) i).2.2.1)).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp hr)
    · apply Measurable.of_eval
      intro q
      apply measurable_from_prod_countable_right
      intro a
      change Measurable (fun u : BlockSeeds => match q.unpair.2 with
        | 0 => diskFreshTree (blockDiskAt a q.unpair.1).1.2 (u q.unpair.1) P (pairAreaUnit P)
        | j+1 => diskQueryTree (blockDiskAt a q.unpair.1).1.2 (u q.unpair.1) P
            (pairAreaUnit P) (diskEntryQuery j))
      cases q.unpair.2 with
      | zero => exact (diskFreshTree_measurable hfan _ _ _).comp (measurable_pi_apply _)
      | succ j => exact (diskQueryTree_measurable hfan _ _ _ _).comp (measurable_pi_apply _)

theorem reference_probability_of_fan (hfan : SeededFanBorel) : I01.BlockReferenceProbability := by
  intro c b P r hr
  have := augmentedReference_probability c b P
  exact (Measure.isProbabilityMeasure_map_iff
    (referenceReadout_measurable hfan c b P r hr).aemeasurable).2 inferInstance

end CriticalFK.P551
