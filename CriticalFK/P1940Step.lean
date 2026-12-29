import CriticalFK.P1940Draw
import CriticalFK.P1854Big

/-! P1940, part 6: **from an address to its child**: `Core a` and `Place a` give `Core (a ++ [i])`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1940
open S44 (levelLaw)
open P1854 P650
open P908 (Coord toCoord rankM childM measurable_rankM measurable_childM)

abbrev Pst := (S07.CornerPath × (ℕ → S05.D)) × (ℕ → ℕ → ℂ)

/-- Rim, length and sign of the child i with the address b, from those of the parent and the path. -/
def nextInfo (b : List ℕ) (i : ℕ) (q : Info × S07.CornerPath) : Info :=
  ((childM b (rankM q.2 i) q.1.1.1 q.2,q.1.1.2.1 * S07.jumpSize q.2 (rankM q.2 i),decide (S07.positiveJump q.2 (rankM q.2 i))),q.1.2)
/-- The state of the child. -/
def next (b : List ℕ) (i : ℕ) (q : Sta × Pst) : Sta :=
  ((q.2.1.2 (rankM q.2.1.1 i),fun k => ev q.1.1.2 (q.2.2 (rankM q.2.1.1 i) k)),nextInfo b i (q.1.2,q.2.1.1))

theorem at_rank {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : ℕ → X → Y} (hf : ∀ n, Measurable (f n)) {n : X → ℕ} (hn : Measurable n) :
    Measurable fun x => f (n x) x := by
  have h : Measurable fun z : ℕ × X => f z.1 z.2 := measurable_from_prod_countable_right hf
  exact h.comp (hn.prodMk measurable_id)

theorem positive_meas (n : ℕ) : Measurable fun v : S07.CornerPath => decide (S07.positiveJump v n) := by
  have e : {v : S07.CornerPath | S07.positiveJump v n} = {v | (S07.jumpEnumeration v n).isSome} ∩
      {v | 0 < S07.sideJump v (P660.jumpAt v n).2 (P660.jumpAt v n).1} := by
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, S07.positiveJump, P660.jumpAt]
    cases h : S07.jumpEnumeration v n with
    | none => simp
    | some j => simp
  refine measurable_to_bool ?_
  have e2 : (fun v : S07.CornerPath => decide (S07.positiveJump v n)) ⁻¹' {true} = {v : S07.CornerPath | S07.positiveJump v n} := by ext v; simp
  rw [e2, e]
  exact (P908.measurableSet_some n).inter (measurableSet_lt measurable_const (P660.measurable_height n))

theorem nextInfo_meas (b : List ℕ) (i : ℕ) : Measurable (nextInfo b i) := by
  have hr : Measurable fun q : Info × S07.CornerPath => rankM q.2 i := (measurable_rankM i).comp measurable_snd
  refine ((at_rank (f := fun n (q : Info × S07.CornerPath) => childM b n q.1.1.1 q.2) (fun n => (measurable_childM b n).comp (measurable_fst.fst.fst.prodMk measurable_snd)) hr).prodMk
    ((measurable_fst.fst.snd.fst.mul (at_rank (f := fun n (q : Info × S07.CornerPath) => S07.jumpSize q.2 n) (fun n => (P156.measurable_jumpSize n).comp measurable_snd) hr)).prodMk
      (at_rank (f := fun n (q : Info × S07.CornerPath) => decide (S07.positiveJump q.2 n)) (fun n => (positive_meas n).comp measurable_snd) hr))).prodMk measurable_fst.snd

theorem next_meas (b : List ℕ) (i : ℕ) : Measurable (next b i) := by
  have hr : Measurable fun q : Sta × Pst => rankM q.2.1.1 i := (measurable_rankM i).comp measurable_snd.fst.fst
  refine ((at_rank (f := fun n (q : Sta × Pst) => q.2.1.2 n) (fun n => (measurable_pi_apply n).comp measurable_snd.fst.snd) hr).prodMk
    (measurable_pi_iff.2 fun k => ?_)).prodMk ((nextInfo_meas b i).comp (measurable_fst.snd.prodMk measurable_snd.fst.fst))
  exact ev_meas.comp (measurable_fst.fst.snd.prodMk
    (at_rank (f := fun n (q : Sta × Pst) => q.2.2 n k) (fun n => (measurable_pi_apply k).comp ((measurable_pi_apply n).comp measurable_snd.snd)) hr))

section
variable {a : List ℕ} (i : ℕ)

/-- The child on one sample. -/
theorem snoc_eq {ζ : P1854.Seed} (hf : Fine (path (sam a ζ))) (hw : ∀ n c, pc (sam a ζ) n = some c → Fits (sam a ζ) n c)
    (hc : ContinuousOn (gift ζ.1 ζ.2 a).view (Metric.closedBall 0 1)) :
    sta (a ++ [i]) ζ = next (a ++ [i]) i (sta a ζ,past (sam a ζ)) ∧ field (a ++ [i]) ζ = fld (sam a ζ) (rankM (path (sam a ζ)) i) ∧
      ContinuousOn (gift ζ.1 ζ.2 (a ++ [i])).view (Metric.closedBall 0 1) := by
  have hr : S48.bySize (path (sam a ζ)) i = rankM (path (sam a ζ)) i := P908.bySize_eq hf.rank i
  have g : gift ζ.1 ζ.2 (a ++ [i]) = (gift ζ.1 ζ.2 a).child (sam a ζ) i (a ++ [i]) := gift_snoc _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · refine Prod.ext (Prod.ext ?_ (funext fun k => ?_)) (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl)
    · show (gift ζ.1 ζ.2 (a ++ [i])).disk = P650.dsk (sam a ζ) (rankM (path (sam a ζ)) i)
      rw [g, ← hr]; rfl
    · show (gift ζ.1 ζ.2 (a ++ [i])).view (dpt k) = ev (fun j => (gift ζ.1 ζ.2 a).view (dpt j)) ((step (sam a ζ)).shut (rankM (path (sam a ζ)) i) (dpt k))
      rw [g, ← hr]
      show (gift ζ.1 ζ.2 a).view ((step (sam a ζ)).map (S48.bySize (path (sam a ζ)) i) (dpt k)) = _
      have h1 := map_into hw (S48.bySize (path (sam a ζ)) i) (dpt k).2
      rw [map_shut _ _ (dpt k).2] at h1 ⊢
      exact (ev_eq hc h1).symm
    · show toCoord (gift ζ.1 ζ.2 (a ++ [i])).rim = _
      rw [g]
      exact P908.child_eq hf.good.1 hf.rank _ i _
    · show (gift ζ.1 ζ.2 (a ++ [i])).size = (gift ζ.1 ζ.2 a).size * S07.jumpSize (path (sam a ζ)) (rankM (path (sam a ζ)) i)
      rw [g, ← hr]; rfl
    · show (gift ζ.1 ζ.2 (a ++ [i])).plus = decide (S07.positiveJump (path (sam a ζ)) (rankM (path (sam a ζ)) i))
      rw [g, ← hr]; rfl
  · show (gift ζ.1 ζ.2 (a ++ [i])).field = _
    rw [g, ← hr]; rfl
  · rw [g]
    exact hc.comp (map_cont _ _) (map_into hw _)

variable (h : Core a) (hp : Place a) (K : Known)
include h hp K

theorem Core.snoc : Core (a ++ [i]) := by
  have aP : AEMeasurable (fun ζ => past (sam a ζ)) seedLaw := h.sam_meas hp (past_meas K.roots K.charts)
  have aF : AEMeasurable (fun ζ => fld (sam a ζ)) seedLaw := h.sam_meas hp (AEMeasurable.of_eval K.charts.1)
  have aV : AEMeasurable (fun ζ => path (sam a ζ)) seedLaw := h.sam_meas hp K.roots.1
  have aD : AEMeasurable (fun ζ => P650.dsk (sam a ζ)) seedLaw := h.sam_meas hp (AEMeasurable.of_eval (dsk_meas K.roots))
  have e : ∀ᵐ ζ ∂seedLaw, sta (a ++ [i]) ζ = next (a ++ [i]) i (sta a ζ,past (sam a ζ)) ∧
      field (a ++ [i]) ζ = fld (sam a ζ) (rankM (path (sam a ζ)) i) ∧ ContinuousOn (gift ζ.1 ζ.2 (a ++ [i])).view (Metric.closedBall 0 1) := by
    filter_upwards [h.sam_ae hp K.fine, h.sam_ae hp K.fits, h.cont] with ζ h1 h2 h3
    exact snoc_eq (a := a) i h1 h2 h3
  have aX : AEMeasurable (fun ζ => (sta a ζ,past (sam a ζ))) seedLaw := h.ms.prodMk aP
  have ms : AEMeasurable (sta (a ++ [i])) seedLaw :=
    ((next_meas (a ++ [i]) i).comp_aemeasurable aX).congr (e.mono fun ζ hζ => hζ.1.symm)
  have aY : AEMeasurable (fun ζ => (info a ζ,path (sam a ζ))) seedLaw := h.mi.prodMk aV
  have : IsProbabilityMeasure (seedLaw.map fun ζ => (sta a ζ,past (sam a ζ))) := (Measure.isProbabilityMeasure_map_iff aX).2 inferInstance
  have : IsProbabilityMeasure (seedLaw.map fun ζ => (info a ζ,path (sam a ζ))) := (Measure.isProbabilityMeasure_map_iff aY).2 inferInstance
  have hn1 : Measurable fun q : Sta × Pst => rankM q.2.1.1 i := (measurable_rankM i).comp measurable_snd.fst.fst
  have hn2 : Measurable fun q : Info × S07.CornerPath => rankM q.2 i := (measurable_rankM i).comp measurable_snd
  -- the field of the child
  have s1 := select (μ := seedLaw.map fun ζ => (sta a ζ,past (sam a ζ))) (π := levelLaw 0) hn1
  have k1 := s1.map_eq
  rw [← h.fields hp K, AEMeasurable.map_map_of_aemeasurable s1.measurable.aemeasurable (aX.prodMk aF)] at k1
  have aG : AEMeasurable (fun ζ => fld (sam a ζ) (rankM (path (sam a ζ)) i)) seedLaw := measurable_snd.comp_aemeasurable (s1.measurable.comp_aemeasurable (aX.prodMk aF))
  have mf : AEMeasurable (field (a ++ [i])) seedLaw := aG.congr (e.mono fun ζ hζ => hζ.2.1.symm)
  -- the disk of the child
  have s2 := select (μ := seedLaw.map fun ζ => (info a ζ,path (sam a ζ))) (π := S05.K 2 1) hn2
  have k2 := s2.map_eq
  rw [← h.disks hp K, AEMeasurable.map_map_of_aemeasurable s2.measurable.aemeasurable (aY.prodMk aD)] at k2
  have aH : AEMeasurable (fun ζ => P650.dsk (sam a ζ) (rankM (path (sam a ζ)) i)) seedLaw := measurable_snd.comp_aemeasurable (s2.measurable.comp_aemeasurable (aY.prodMk aD))
  refine ⟨ms, mf, ?_, ?_, e.mono fun ζ hζ => hζ.2.2⟩
  · have k3 := add_known aX aG k1 (next_meas (a ++ [i]) i) (e.mono fun ζ hζ => hζ.1)
    rw [← k3]
    exact Measure.map_congr (e.mono fun ζ hζ => Prod.ext rfl hζ.2.1)
  · have k3 := add_known aY aH k2 (nextInfo_meas (a ++ [i]) i) (q := info (a ++ [i])) (e.mono fun ζ hζ => congrArg Prod.snd hζ.1)
    rw [← k3]
    exact Measure.map_congr (e.mono fun ζ hζ => Prod.ext rfl (congrArg (fun x : Sta => x.1.1) hζ.1))
end

/-- The root. -/
theorem core_nil : Core [] := by
  have g : ∀ ζ : P1854.Seed, gift ζ.1 ζ.2 [] = ⟨S48.Rim.whole [],ζ.1.1,ζ.1.2,id,1,true⟩ := fun ζ => rfl
  have mt : Measurable fun ζ : P1854.Seed => (((ζ.1.1,fun i => (dpt i : ℂ)),((toCoord (S48.Rim.whole []),(1 : ℝ),true),ζ.2.1)) : Sta) :=
    (measurable_fst.fst.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_snd.fst)
  have q : MeasurePreserving (fun ζ : P1854.Seed => ((ζ.1.1,ζ.2.1),ζ.1.2)) seedLaw (((S05.K 2 1).prod P660.marksLaw).prod (levelLaw 0)) := by
    have q1 : MeasurePreserving (Prod.fst : Tape → P660.Marks) tapeLaw P660.marksLaw := measurePreserving_fst
    exact (swap_right (S05.K 2 1) (levelLaw 0) P660.marksLaw).comp ((MeasurePreserving.id germLaw).prod q1)
  refine ⟨mt.aemeasurable, measurable_fst.snd.aemeasurable, ?_, ?_, Eventually.of_forall fun ζ => ?_⟩
  · have m1 : Measurable fun x : S05.D × P660.Marks => (((x.1,fun i => (dpt i : ℂ)),((toCoord (S48.Rim.whole []),(1 : ℝ),true),x.2)) : Sta) :=
      (measurable_fst.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_snd)
    have q0 : seedLaw.map (fun ζ : P1854.Seed => (ζ.1.1,ζ.2.1)) = (S05.K 2 1).prod P660.marksLaw := (measurePreserving_fst.comp q).map_eq
    exact add_known (p := fun ζ : P1854.Seed => (ζ.1.1,ζ.2.1)) (f := fun ζ : P1854.Seed => ζ.1.2) (measurable_fst.fst.prodMk measurable_snd.fst).aemeasurable
      measurable_fst.snd.aemeasurable (by rw [q0]; exact q.map_eq) m1 (Eventually.of_forall fun ζ => rfl)
  · have m1 : Measurable fun x : P660.Marks => (((toCoord (S48.Rim.whole []),(1 : ℝ),true),x) : Info) := measurable_const.prodMk measurable_id
    have q1 := (Measure.measurePreserving_swap (μ := S05.K 2 1) (ν := P660.marksLaw)).comp (measurePreserving_fst.comp q)
    have q0 : seedLaw.map (fun ζ : P1854.Seed => ζ.2.1) = P660.marksLaw := (measurePreserving_fst.comp q1).map_eq
    exact add_known (p := fun ζ : P1854.Seed => ζ.2.1) (f := fun ζ : P1854.Seed => ζ.1.1) measurable_snd.fst.aemeasurable
      measurable_fst.fst.aemeasurable (by rw [q0]; exact q1.map_eq) m1 (Eventually.of_forall fun ζ => rfl)
  · exact continuousOn_id

end CriticalFK.P1940
