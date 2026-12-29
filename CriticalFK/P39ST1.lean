import CriticalFK.P39Trace
import CriticalFK.ST1LoopSpace

noncomputable section
open Set Topology MeasureTheory Metric
namespace CriticalFK.P39

theorem rawDistance_eq (f g : ST1.ParametrizedLoop) :
    ST1.rawLoopDistance f g = ST3.rawLoopDist f g := by
  unfold ST1.rawLoopDistance ST3.rawLoopDist
  congr 1
  ext h
  have hd (k : ST1.LoopCircle ≃ₜ ST1.LoopCircle) :
      sSup (range fun t => ST1.rho (f t) (g (k t))) =
        dist f (g.comp ⟨k, k.continuous⟩) := by
    rw [← BoundedContinuousFunction.dist_mkOfCompact,
      BoundedContinuousFunction.dist_eq_iSup]
    rfl
  simp only [hd]

def st1LoopEquiv : ST1.Loop ≃ ST3.Loop :=
  Quot.congrRight fun f g => by rw [rawDistance_eq]

@[simp] theorem st1LoopEquiv_loopOf (f : ST1.ParametrizedLoop) :
    st1LoopEquiv (ST1.loopOf f) = ST3.loopOf f := rfl

theorem st1LoopEquiv_out (a : ST1.Loop) :
    ST3.loopOf (Quot.out a) = st1LoopEquiv a := by
  rw [← st1LoopEquiv_loopOf]
  exact congrArg st1LoopEquiv (Quot.out_eq a)

theorem st1LoopEquiv_dist (a b : ST1.Loop) :
    dist (st1LoopEquiv a) (st1LoopEquiv b) = ST1.loopDistance a b := by
  rw [← st1LoopEquiv_out a, ← st1LoopEquiv_out b]
  change ST3.dLoop _ _ = _
  rw [ST3.dLoop_loopOf, ← rawDistance_eq]
  rfl

def st1LoopHomeomorph : ST1.Loop ≃ₜ ST3.Loop where
  toEquiv := st1LoopEquiv
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    have ho : IsOpen {b : ST1.Loop | ST1.loopDistance a b < ε} :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, ε, hε, rfl⟩
    have hn := ho.mem_nhds (show ST1.loopDistance a a < ε by
      rw [← st1LoopEquiv_dist, dist_self]; exact hε)
    filter_upwards [hn] with b hb
    change dist (st1LoopEquiv b) (st1LoopEquiv a) < ε
    simpa only [dist_comm, st1LoopEquiv_dist] using hb
  continuous_invFun := by
    apply continuous_generateFrom_iff.mpr
    rintro s ⟨a, ε, hε, rfl⟩
    have he : st1LoopEquiv.symm ⁻¹' {b | ST1.loopDistance a b < ε} =
        ball (st1LoopEquiv a) ε := by
      ext b
      simp only [mem_preimage, mem_ofPred_eq, mem_ball, ← st1LoopEquiv_dist,
        Equiv.apply_symm_apply, dist_comm]
    change IsOpen (st1LoopEquiv.symm ⁻¹' {b | ST1.loopDistance a b < ε})
    rw [he]
    exact isOpen_ball

def st1LoopMeasurableEquiv : ST1.Loop ≃ᵐ ST3.Loop :=
  st1LoopHomeomorph.toMeasurableEquiv

theorem st1_loop_standardBorel : StandardBorelSpace ST1.Loop := by
  have := ST3.loop_polish
  have := st1LoopHomeomorph.isClosedEmbedding.polishSpace
  infer_instance

theorem st1LoopEquiv_diameter (a : ST1.Loop) :
    (st1LoopEquiv a).diameter = ST1.loopDiameter a := by
  rw [← st1LoopEquiv_out a]
  simp only [ST3.Loop.diameter, ST3.trace_loopOf, ST1.loopDiameter]
  let f : ST1.ParametrizedLoop := Quot.out a
  have hb : BddAbove (range fun p : ST1.LoopCircle × ST1.LoopCircle =>
      ST1.rho (f p.1) (f p.2)) := by
    refine ⟨diam (range f), ?_⟩
    rintro _ ⟨p, rfl⟩
    exact dist_le_diam_of_mem (isCompact_range f.continuous).isBounded
      (mem_range_self _) (mem_range_self _)
  apply le_antisymm
  · apply diam_le_of_forall_dist_le_of_nonempty (range_nonempty f)
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact le_csSup hb ⟨(x, y), rfl⟩
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨p, rfl⟩
    exact dist_le_diam_of_mem (isCompact_range f.continuous).isBounded
      (mem_range_self _) (mem_range_self _)

theorem st1_diameter_measurable : Measurable ST1.loopDiameter := by
  have hm : Measurable st1LoopEquiv := st1LoopMeasurableEquiv.measurable
  simpa only [Function.comp_def, st1LoopEquiv_diameter] using
    diameter_measurable.comp hm

theorem st1_nonconstant_standardBorel : StandardBorelSpace ST1.NonconstantLoop := by
  have := st1_loop_standardBorel
  exact (measurableSet_lt measurable_const st1_diameter_measurable).standardBorel

end CriticalFK.P39
