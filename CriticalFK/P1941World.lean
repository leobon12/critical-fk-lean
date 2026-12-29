import CriticalFK.P1941Gens
import CriticalFK.P652Law

/-! P1941, part 7: the fan `fanOf M` over `treeOf S f`: the node at a is the code of the sample of the tape at a, with fresh noise. All clauses of `IsFan`
but the last one, almost surely. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1941
open S44 (levelLaw)
open S48 (StepData LoopDisk unitLaw TreeSpace FanSpace Rim)
open P650
open P1854 (seedLaw germLaw tapeLaw sparesLaw gift Gift ChainAt gift_snoc)
open Gen (Lv Lo)

/-- Fresh noise at every address. -/
abbrev Vs := List ℕ → Nz
instance vs_space : MeasurableSpace Vs := MeasurableSpace.pi
def vsLaw : Measure Vs := Measure.infinitePi fun _ : List ℕ => nzLaw
instance : IsProbabilityMeasure vsLaw := by unfold vsLaw; infer_instance
abbrev Zw := Sd × Vs
instance zw_space : MeasurableSpace Zw := Prod.instMeasurableSpace

/-- Borel versions of the samples. -/
structure Reads (M : List ℕ → Sd → Smp) : Prop where
  meas : ∀ a, Measurable (M a)
  eq : ∀ᵐ ζ ∂seedLaw, ∀ a, sm ζ a = M a ζ

theorem exists_reads (C : ∀ a, ChainAt a) : ∃ M, Reads M :=
  ⟨fun a => (sm_ac C a).1.mk _, fun a => (sm_ac C a).1.measurable_mk, ae_all_iff.2 fun a => (sm_ac C a).1.ae_eq_mk⟩

variable {S : Code → StepData} {f : LoopDisk → I → Code} {M : List ℕ → Sd → Smp}

variable (S f M) in
def fanOf : FanSpace (treeOf S f) Zw where
  law := seedLaw.prod vsLaw
  node z a := (code (M a z.1), z.2 a)
  marks z := z.1.2.1
  start := none

/-- What holds at almost every seed. -/
structure Fine (S : Code → StepData) (M : List ℕ → Sd → Smp) (ζ : Sd) : Prop where
  read : ∀ a, M a ζ = sm ζ a
  good : ∀ a, Good (sm ζ a)
  kid : ∀ a, kidFld (sm ζ a) = kidM (sm ζ a)
  step : ∀ a, S (code (sm ζ a)) = step (sm ζ a)
  dense : ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, ζ.2.1 b (n + 1) ∈ Ioo u v

theorem fine_ae (F : Facts) (C : ∀ a, ChainAt a) (h : Steps S) (R : Reads M) : ∀ᵐ ζ ∂seedLaw, Fine S M ζ := by
  have q : Measure.QuasiMeasurePreserving (fun ζ : Sd => ζ.2.1) seedLaw P660.marksLaw :=
    (measurePreserving_fst (μ := P660.marksLaw) (ν := sparesLaw)).quasiMeasurePreserving.comp
      (measurePreserving_snd (μ := germLaw) (ν := tapeLaw)).quasiMeasurePreserving
  filter_upwards [R.eq, sm_ae C F.good, sm_ae C (kidM_eq F), sm_ae C h.same, q.ae P652.marks_dense] with ζ a b c d e
  exact ⟨fun x => (a x).symm, b, c, d, e⟩

theorem node_meas_at (R : Reads M) (a : List ℕ) : Measurable fun z : Zw => (fanOf S f M).node z a :=
  (code_meas.comp ((R.meas a).comp measurable_fst)).prodMk ((measurable_pi_apply a).comp measurable_snd)

/-- Nodes have no singular part. -/
theorem node_ac (C : ∀ a, ChainAt a) (R : Reads M) (a : List ℕ) :
    Measure.QuasiMeasurePreserving (fun z : Zw => (fanOf S f M).node z a) (seedLaw.prod vsLaw) (codeLaw.prod nzLaw) := by
  have q1 : Measure.QuasiMeasurePreserving (fun ζ => code (M a ζ)) seedLaw codeLaw := by
    refine ⟨code_meas.comp (R.meas a), ?_⟩
    have h1 := (sm_ac C a).2.map code_meas
    rw [AEMeasurable.map_map_of_aemeasurable code_meas.aemeasurable (sm_ac C a).1] at h1
    have h2 : seedLaw.map (fun ζ => code (M a ζ)) = seedLaw.map (code ∘ fun ζ => sm ζ a) := Measure.map_congr (R.eq.mono fun ζ hζ => (congrArg code (hζ a)).symm)
    rw [h2]; exact h1
  have q2 : MeasurePreserving (fun V : Vs => V a) vsLaw nzLaw := measurePreserving_eval_infinitePi (fun _ : List ℕ => nzLaw) a
  refine ⟨node_meas_at R a, ?_⟩
  have e := Measure.map_prod_map seedLaw vsLaw q1.measurable q2.measurable
  exact (e.symm.le.absolutelyContinuous).trans (q1.absolutelyContinuous.prod q2.quasiMeasurePreserving.absolutelyContinuous)

/-- What holds at almost every sample point. -/
structure FineZ (S : Code → StepData) (f : LoopDisk → I → Code) (M : List ℕ → Sd → Smp) (z : Zw) : Prop where
  fine : Fine S M z.1
  step : ∀ a, (treeOf S f).step ((fanOf S f M).node z a) = P650.step (sm z.1 a)

theorem fineZ_ae (F : Facts) (C : ∀ a, ChainAt a) (h : Steps S) (hf : Draws S f) (R : Reads M) : ∀ᵐ z ∂(fanOf S f M).law, FineZ S f M z := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (fine_ae F C h R), ae_all_iff.2 fun a => (node_ac (f := f) C R a).ae (step_tree F h hf)] with z a b
  refine ⟨a, fun x => (b x).trans ?_⟩
  show S (code (M x z.1)) = _
  rw [a.read, a.step]

variable {z : Zw}

theorem FineZ.path (h : FineZ S f M z) (a : List ℕ) : (fanOf S f M).path z a = P650.path (sm z.1 a) := congrArg StepData.path (h.step a)

theorem FineZ.disk (h : FineZ S f M z) (a : List ℕ) : (treeOf S f).disk ((fanOf S f M).node z a) = ((sm z.1 a).1.1, nst (sm z.1 a).1.2.2) :=
  congrArg StepData.disk (h.step a)

theorem FineZ.rim (h : FineZ S f M z) (a : List ℕ) : (fanOf S f M).rim z a = (gf z.1 a).rim := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton a i ih =>
    rw [P660.rim_snoc, ih, h.path]
    unfold gf
    rw [gift_snoc]
    rfl

theorem FineZ.given (h : FineZ S f M z) (a : List ℕ) (i : ℕ) :
    (treeOf S f).disk ((fanOf S f M).node z (a ++ [i])) = (fanOf S f M).given z a i := by
  have h1 : (treeOf S f).disk ((treeOf S f).shift (S48.bySize ((fanOf S f M).path z a) i) ((fanOf S f M).node z a)) =
      (dsk (sm z.1 a) (S48.bySize (P650.path (sm z.1 a)) i), nst (kidFld (sm z.1 a) i)) := by
    rw [h.path]
    exact congrFun (congrArg StepData.kids (h.step a)) _
  have hg : gf z.1 (a ++ [i]) = (gf z.1 a).child (sm z.1 a) i (a ++ [i]) := gift_snoc _ _ _ _
  have hd : (gf z.1 (a ++ [i])).disk = dsk (sm z.1 a) (S48.bySize (P650.path (sm z.1 a)) i) := by rw [hg]; rfl
  have hh : (gf z.1 (a ++ [i])).field = kidFld (sm z.1 a) i := by rw [hg]; rfl
  have hF : (fanOf S f M).Fresh z (a ++ [i]) ↔ (gf z.1 (a ++ [i])).rim.birth = a ++ [i] := by
    unfold S48.FanSpace.Fresh
    rw [h.rim]
    exact ⟨fun x => x.1, fun x => ⟨x, fun e => by simp at e⟩⟩
  rw [h.disk]
  unfold S48.FanSpace.given
  dsimp only
  rw [h1]
  show ((gf z.1 (a ++ [i])).start z.1.2.1 (a ++ [i]), nst (gf z.1 (a ++ [i])).field) = _
  rw [hh, ← hd]
  unfold Gift.start
  by_cases hb : (gf z.1 (a ++ [i])).rim.birth = a ++ [i]
  · rw [ite_eq_left hb, ite_eq_left (hF.2 hb)]; rfl
  · rw [ite_eq_right hb, ite_eq_right fun x => hb (hF.1 x)]

theorem FineZ.first (h : FineZ S f M z) (a : List ℕ) :
    ∃ u, ((fanOf S f M).rim z a).First (fun j => (fanOf S f M).marks z ((fanOf S f M).rim z a).birth (j + 1)) u ∧
      S07.sidePath ((fanOf S f M).path z a) .left 0 = ((fanOf S f M).rim z a).own u := by
  obtain ⟨h1, h2, h3⟩ := P652.window_rim (fanOf S f M) (fun w hw => by cases hw) z a
  obtain ⟨n, hn⟩ := h.fine.dense ((fanOf S f M).rim z a).birth _ _ h1 h2 h3
  refine ⟨_, P652.first_spec ⟨n, hn⟩, ?_⟩
  rw [h.path, h.rim]
  exact congrArg Prod.fst (h.fine.good a).start

/-- Root disk and marks. -/
theorem root_law (F : Facts) (C : ∀ a, ChainAt a) (h : Steps S) (hf : Draws S f) (R : Reads M) :
    (fanOf S f M).law.map (fun z => ((treeOf S f).disk ((fanOf S f M).node z []), (fanOf S f M).marks z)) = unitLaw.prod P660.marksLaw := by
  have h1 : MeasurePreserving (fun p : P660.Marks × LoopDisk => (p.1, S48.turn (p.1 [] 0) p.2)) (P660.marksLaw.prod unitLaw) (P660.marksLaw.prod unitLaw) := by
    refine MeasurePreserving.skew_product (g := fun (m : P660.Marks) y => S48.turn (m [] 0) y) (MeasurePreserving.id _) ?_ (ae_of_all _ fun m => P651.turn_law _)
    have m0 : Measurable fun m : P660.Marks => m [] 0 := (measurable_pi_apply 0).comp (measurable_pi_apply ([] : List ℕ))
    have m1 : Measurable fun p : P660.Marks × LoopDisk => (p.1 [] 0, p.2) := (m0.comp measurable_fst).prodMk measurable_snd
    exact P660.measurable_turn2.comp m1
  have h2 : MeasurePreserving (fun g : P1854.Germ => ((g.1, nst g.2) : LoopDisk)) germLaw unitLaw :=
    (MeasurePreserving.id (S05.K 2 1)).prod (MeasurePreserving.mk nst_spec.1 nst_spec.2.1)
  have h3 : MeasurePreserving (fun z : Zw => (((z.1.1.1, nst z.1.1.2) : LoopDisk), z.1.2.1)) (seedLaw.prod vsLaw) (unitLaw.prod P660.marksLaw) :=
    (h2.prod (measurePreserving_fst (μ := P660.marksLaw) (ν := sparesLaw))).comp measurePreserving_fst
  have h4 := (Measure.measurePreserving_swap (μ := P660.marksLaw) (ν := unitLaw)).comp
    (h1.comp ((Measure.measurePreserving_swap (μ := unitLaw) (ν := P660.marksLaw)).comp h3))
  refine (Measure.map_congr ?_).trans h4.map_eq
  filter_upwards [fineZ_ae F C h hf R] with z hz
  exact Prod.ext (hz.disk []) rfl

end CriticalFK.P1941
#print axioms CriticalFK.P1941.root_law
#print axioms CriticalFK.P1941.FineZ.given
#print axioms CriticalFK.P1941.FineZ.first
