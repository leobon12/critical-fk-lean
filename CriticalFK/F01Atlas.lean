import CriticalFK.F01ChartTransitions

/-! A complete local complex atlas, for applying the same constructions to
auxiliary surfaces obtained by gluing and doubling. The triangle atlas is a
proved instance; no atlas is added to the hypotheses of F01. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01

def overlap {X : Type*} [TopologicalSpace X]
    (c d : OpenPartialHomeomorph X ℂ) : Set ℂ := c.target ∩ c.symm ⁻¹' d.source

theorem isOpen_overlap {X : Type*} [TopologicalSpace X]
    (c d : OpenPartialHomeomorph X ℂ) : IsOpen (overlap c d) :=
  c.continuousOn_symm.isOpen_inter_preimage c.open_target d.open_source

structure ComplexAtlas (X : Type*) [TopologicalSpace X] where
  charts : Set (OpenPartialHomeomorph X ℂ)
  cover : ∀ x : X, ∃ c ∈ charts, x ∈ c.source
  compatible : ∀ c ∈ charts, ∀ d ∈ charts,
    DifferentiableOn ℂ (fun z => d (c.symm z)) (overlap c d)

namespace ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

def IsHolomorphicChart (c : OpenPartialHomeomorph X ℂ) : Prop :=
  ∀ e ∈ A.charts, ∀ z ∈ e.target, e.symm z ∈ c.source →
    DifferentiableAt ℂ (fun w => c (e.symm w)) z

theorem chart_mem_holomorphic {c : OpenPartialHomeomorph X ℂ} (hc : c ∈ A.charts) :
    A.IsHolomorphicChart c := by
  intro e he z hz hx
  exact (A.compatible e he c hc).differentiableAt ((isOpen_overlap e c).mem_nhds ⟨hz, hx⟩)

theorem exists_holomorphicChart (S : X ≃ₜ Sph) (x : X) :
    ∃ c : OpenPartialHomeomorph X ℂ, A.IsHolomorphicChart c ∧ x ∈ c.source := by
  obtain ⟨c, hc, hx⟩ := A.cover x
  exact ⟨c, A.chart_mem_holomorphic hc, hx⟩

abbrev chartOverlap (_A : ComplexAtlas X) := @overlap X _

theorem isOpen_chartOverlap (c d : OpenPartialHomeomorph X ℂ) :
    IsOpen (A.chartOverlap c d) := isOpen_overlap c d

theorem holomorphicChart_compatible (S : X ≃ₜ Sph)
    (c d : OpenPartialHomeomorph X ℂ) (hc : A.IsHolomorphicChart c)
    (hd : A.IsHolomorphicChart d) :
    DifferentiableOn ℂ (fun z => d (c.symm z)) (overlap c d) := by
  intro z hz
  obtain ⟨e, he, hxe⟩ := A.cover (c.symm z)
  let U : Set ℂ := (e.target ∩ e.symm ⁻¹' c.source) ∩ (e.target ∩ e.symm ⁻¹' d.source)
  have hU : IsOpen U :=
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target c.open_source).inter
      (e.continuousOn_symm.isOpen_inter_preimage e.open_target d.open_source)
  let F : ℂ → ℂ := fun w => c (e.symm w)
  let G : ℂ → ℂ := fun w => d (e.symm w)
  have hFd : DifferentiableOn ℂ F U := fun w hw =>
    (hc e he w hw.1.1 hw.1.2).differentiableWithinAt
  have hGd : DifferentiableOn ℂ G U := fun w hw =>
    (hd e he w hw.2.1 hw.2.2).differentiableWithinAt
  have hFi : InjOn F U := by
    intro w hw v hv h
    exact e.symm.injOn hw.1.1 hv.1.1 (c.injOn hw.1.2 hv.1.2 h)
  have hw0 : e (c.symm z) ∈ U := by
    refine ⟨⟨e.map_source hxe, ?_⟩, ⟨e.map_source hxe, ?_⟩⟩
    · change e.symm (e (c.symm z)) ∈ c.source
      rw [e.left_inv hxe]
      exact c.map_target hz.1
    · change e.symm (e (c.symm z)) ∈ d.source
      rw [e.left_inv hxe]
      exact hz.2
  have hF0 : F (e (c.symm z)) = z := by
    change c (e.symm (e (c.symm z))) = z
    rw [e.left_inv hxe, c.right_inv hz.1]
  have hzV : z ∈ F '' U := ⟨_, hw0, hF0⟩
  have hV : IsOpen (F '' U) :=
    IGBlueprint.Lib.N79_1Ring.isOpen_image_of_injOn hU hFd hFi hU Subset.rfl
  have hdInv := IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn hU hFd hFi
  have hdcomp : DifferentiableOn ℂ (fun w => G (Function.invFunOn F U w)) (F '' U) :=
    hGd.comp hdInv (fun w hw => Function.invFunOn_mem hw)
  apply DifferentiableAt.differentiableWithinAt
  apply (hdcomp.differentiableAt (hV.mem_nhds hzV)).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hzV] with w hw
  obtain ⟨v, hv, rfl⟩ := hw
  rw [hFi.leftInvOn_invFunOn hv]
  change d (c.symm (c (e.symm v))) = d (e.symm v)
  rw [c.left_inv hv.1.2]

def IsUniformization (f : X ≃ₜ Sph) : Prop :=
  ∀ e ∈ A.charts, ∀ z ∈ e.target, DifferentiableAt ℂ
    (fun w => QLE.StatementC.coordNear (f (e.symm z)) (f (e.symm w))) z

end ComplexAtlas

def SidePairing.complexAtlas {n : ℕ} (P : SidePairing n) (S : P.Space ≃ₜ Sph) :
    ComplexAtlas P.Space where
  charts := {c | P.IsHolomorphicChart c}
  cover := P.exists_holomorphicChart S
  compatible := fun c hc d hd => P.holomorphicChart_compatible S c d hc hd

theorem SidePairing.uniformization_of_atlas {n : ℕ} (P : SidePairing n)
    (S f : P.Space ≃ₜ Sph) (hf : (P.complexAtlas S).IsUniformization f) :
    P.IsUniformization f := by
  intro e he z hz
  exact hf e (he.holomorphic P S) z hz

end CriticalFK.F01
