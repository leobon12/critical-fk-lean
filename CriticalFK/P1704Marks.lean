import CriticalFK.P1704Equal

/-! P1704: an extraction whose finite maps get other marks is an extraction, if the finite maps keep their laws. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1704
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- p with other marks of the finite maps. -/
def remarked (p : PrimaryData Ω) (m : ∀ j ω, Marks (p.finite j ω)) : PrimaryData Ω where
  law := p.law
  scale := p.scale
  finite j ω := remark (p.finite j ω) (m j ω)
  limit := p.limit
  placement := p.placement

variable {p : PrimaryData Ω} {m : ∀ j ω, Marks (p.finite j ω)}

theorem cell_option (p : PrimaryData Ω) (ω : Ω) (j : ℕ) (a : S12.Address) : finitePrimaryCell p ω j a =
    ((finiteCaller (p.finite j ω) a).map fun c => p.placement ω j '' c.disk.cell).getD ∅ := by
  unfold finitePrimaryCell
  cases finiteCaller (p.finite j ω) a <;> rfl

theorem cell_remarked (ω : Ω) (j : ℕ) (a : S12.Address) :
    finitePrimaryCell (remarked p m) ω j a = finitePrimaryCell p ω j a := by
  rw [cell_option, cell_option p]
  exact congrArg (fun o : Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1)) =>
    (o.map fun c => p.placement ω j '' c.disk.cell).getD ∅) (finiteCaller_eq (p.finite j ω) (m j ω) a)

theorem exploration_remarked (h : ExplorationMesh p) : ExplorationMesh (remarked p m) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω ⟨h1,h2,h3,h4,h5⟩
  refine ⟨fun a ε hε => ?_,fun a ε hε v hv => ?_,fun ε hε => ⟨(h3 ε hε).1,fun a => ?_⟩,fun a ε hε => ?_,
    fun ε hε => ⟨(h5 ε hε).1,fun a => ?_⟩⟩
  · obtain ⟨s,hs,h6⟩ := h1 a ε hε
    refine ⟨s,hs,h6.mono fun j hj l r k1 k2 => ?_⟩
    have e := exploredCell_eq (p.finite j ω) (m j ω) a l r
    change Small ε (p.placement ω j '' exploredCell (remark (p.finite j ω) (m j ω)) a l r)
    rw [e]
    exact hj l r k1 fun i e a1 a2 a3 => k2 i e a1 a2 ((congrArg (·[i]?) (requestTrace_eq (p.finite j ω) (m j ω) a)).trans a3)
  · obtain ⟨h0,t,ht,ht',h6⟩ := h2 a ε hε v hv
    exact ⟨h0,t,ht,ht',h6.mono fun j hj l z k1 k2 => hj l z k1 ((requestState_eq (p.finite j ω) (m j ω) a l).symm.trans k2)⟩
  · obtain ⟨s,hs,h8⟩ := (h3 ε hε).2 a
    exact ⟨s,hs,h8.mono fun j hj l z e k1 k2 => hj l z e ((requestState_eq (p.finite j ω) (m j ω) a l).symm.trans k1)
      ((congrArg (·[l]?) (requestTrace_eq (p.finite j ω) (m j ω) a)).symm.trans k2)⟩
  · refine (h4 a ε hε).mono fun j hj e he => hj e ?_
    have := requestTrace_eq (p.finite j ω) (m j ω) a
    exact this ▸ he
  · refine ((h5 ε hε).2 a).mono fun j hj e he => hj e ?_
    have := requestTrace_eq (p.finite j ω) (m j ω) a
    exact this ▸ he

theorem cells_remarked (h : PrimaryCellComparison p) : PrimaryCellComparison (remarked p m) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω ⟨h1,h2⟩
  refine ⟨fun a ε hε => ?_,h2⟩
  simp only [cell_remarked]
  exact h1 a ε hε

theorem labels_remarked (h : PrimaryLabels p) : PrimaryLabels (remarked p m) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω hω a
  obtain ⟨h1,h2,h3,h4⟩ := hω a
  have e1 : ∀ j, finitePrimarySource ((remarked p m).finite j ω) a = finitePrimarySource (p.finite j ω) a := fun j => by
    unfold finitePrimarySource
    change sourceSeed _ (((finiteCaller (remark (p.finite j ω) (m j ω)) a).map (fun c => c.disk.key)).getD _) = _
    rw [finiteCaller_eq]; rfl
  have e2 : ∀ i j, finitePrimaryTarget ((remarked p m).finite j ω) a i = finitePrimaryTarget (p.finite j ω) a i := fun i j => by
    unfold finitePrimaryTarget
    change targetSeed _ (((finiteCaller (remark (p.finite j ω) (m j ω)) a).map (·.poolKey)).getD _) _ = _
    rw [finiteCaller_eq]; rfl
  refine ⟨h1.congr fun j => (e1 j).symm,fun i => (h2 i).congr fun j => (e2 i j).symm,h3,h4.congr fun j => ?_⟩
  exact (congrFun (finitePrimary_eq (p.finite j ω) (m j ω) _ _) a).symm

theorem requests_remarked (h : PrimaryRequests p) : PrimaryRequests (remarked p m) := by
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h] with ω hω a i hai hv
  obtain ⟨f,ε,ε',k,k',t,η,h1,h2,h3,h4,h5⟩ := hω a i hai hv
  refine ⟨f,ε,ε',k,k',t,η,h1,h2,h3,h4,h5.mono fun j ⟨a1,s,e,c,a2,a3,a4,a5,a6,a7⟩ => ⟨fun e he => a1 e ?_,s,e,c,
    (requestJump_eq (p.finite j ω) (m j ω) _ _ _ _ _).trans a2,(requestJump_eq (p.finite j ω) (m j ω) _ _ _ _ _).trans a3,a4,a5,(finiteCaller_eq (p.finite j ω) (m j ω) _).trans a6,
    (finiteCaller_eq (p.finite j ω) (m j ω) _).trans a7⟩⟩
  have := requestTrace_eq (p.finite j ω) (m j ω) a
  exact this ▸ he

theorem cauchy_remarked (h : PrimaryObservationCauchy p) : PrimaryObservationCauchy (remarked p m) := by
  intro q
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h q] with ω h1
  filter_upwards [h1] with w h2 hadm i hi ε hε
  obtain ⟨N,hN⟩ := h2 (hadm.mono fun j hj => valid_of _ _ hj) i hi ε hε
  refine ⟨N,fun j hj k hk => ?_⟩
  have e : ∀ j, (((finiteMosaicPieces ((remarked p m).finite j ω) ((remarked p m).scale j) q w)[i]?).map
      (fun q => (remarked p m).placement ω j '' q.cell)).getD ∅ = _ := fun j => image_eq (p.finite j ω) (m j ω) (p.scale j) q w i (p.placement ω j)
  dsimp only
  rw [e, e]
  exact hN j hj k hk

theorem read_option (p : PrimaryData Ω) (n : ℕ) (ω : Ω) (q : ℕ) : primaryFiniteRead p n ω q =
    ((finiteCaller (p.finite n ω) ((Encodable.decode (α := S12.Address) q.unpair.1).getD [])).map fun c =>
      callerPath (p.finite n ω).2.1 c (p.scale n) (Real.toNNReal (((Encodable.decode (α := ℚ) q.unpair.2).getD 0 : ℚ) : ℝ)) 0).getD 0 := by
  unfold primaryFiniteRead
  dsimp only
  cases finiteCaller (p.finite n ω) ((Encodable.decode (α := S12.Address) q.unpair.1).getD []) <;> rfl

theorem read_remarked (n : ℕ) : (primaryExperiment (remarked p m)).finiteRead n = (primaryExperiment p).finiteRead n := by
  funext ω q
  change primaryFiniteRead (remarked p m) n ω q = primaryFiniteRead p n ω q
  rw [read_option, read_option p]
  have h2 : ∀ c : FanCaller (ST1.representative (p.finite n ω).2.1.1.1),
      callerPath (remark (p.finite n ω) (m n ω)).2.1 c (p.scale n) = callerPath (p.finite n ω).2.1 c (p.scale n) := fun c =>
    P505.callerPath_marks (m n ω) (p.finite n ω).2.1.1.2 (p.finite n ω).2.1.2 c (p.scale n)
  refine (congrArg (fun o : Option (FanCaller (ST1.representative (p.finite n ω).2.1.1.1)) => (o.map fun c =>
      callerPath (remark (p.finite n ω) (m n ω)).2.1 c (p.scale n)
        (Real.toNNReal (((Encodable.decode (α := ℚ) q.unpair.2).getD 0 : ℚ) : ℝ)) 0).getD 0)
    (finiteCaller_eq (p.finite n ω) (m n ω) _)).trans ?_
  cases finiteCaller (p.finite n ω) ((Encodable.decode (α := S12.Address) q.unpair.1).getD []) with
  | none => rfl
  | some c => exact congrArg (fun w => w (Real.toNNReal (((Encodable.decode (α := ℚ) q.unpair.2).getD 0 : ℚ) : ℝ)) 0) (h2 c)

theorem joint_remarked (h : S12.L7_2_joint_repaired (primaryExperiment p)) :
    S12.L7_2_joint_repaired (primaryExperiment (remarked p m)) := by
  have e1 := read_remarked (p := p) (m := m)
  have e2 : (primaryExperiment (remarked p m)).finiteTree = (primaryExperiment p).finiteTree := by
    funext n ω; exact finitePrimary_eq _ _ _ _
  have e3 : (primaryExperiment (remarked p m)).triangles = (primaryExperiment p).triangles := by
    funext n ω a
    change ((finiteCaller (remark (p.finite n ω) (m n ω)) a).map _).getD 0 = _
    rw [finiteCaller_eq]; rfl
  have e4 : primaryExperiment (remarked p m) = { primaryExperiment p with
      finiteTree := (primaryExperiment (remarked p m)).finiteTree
      triangles := (primaryExperiment (remarked p m)).triangles
      finiteRead := (primaryExperiment (remarked p m)).finiteRead } := rfl
  rw [e4, e2, e3, funext e1]
  exact h

/-- **An extraction with other marks is an extraction**, if the finite maps keep their laws. -/
theorem primary_remarked (h : IsPrimaryExtraction p) (hm : ∀ j, Measurable ((remarked p m).finite j) ∧
    p.law.map ((remarked p m).finite j) = pairLaw (p.scale j)) : IsPrimaryExtraction (remarked p m) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  exact ⟨h1,fun j => ⟨(h2 j).1,hm j⟩,h3,h4,h5,joint_remarked h6,cells_remarked h7,labels_remarked h8,exploration_remarked h9,h10,
    requests_remarked h11,cauchy_remarked h12⟩

end CriticalFK.P1704
#print axioms CriticalFK.P1704.primary_remarked
