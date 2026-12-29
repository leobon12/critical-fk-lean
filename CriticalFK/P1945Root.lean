import CriticalFK.P1940

/-! P1945, part 4: **the field at an address is independent of the root disk together with what the chart shows** (`root_fresh`). It is `P1854.ChainAt.fresh` with
the root disk added: the place on the sphere is read from the root disk. Induction on the address with the pieces of P1940. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1945
open S44 (levelLaw)
open P1854 P650 P1940
open P908 (Coord toCoord rankM childM measurable_rankM measurable_childM)

/-- The root disk with the state of the address. -/
def rsta (a : List ℕ) (ζ : P1854.Seed) : S05.D × Sta := (ζ.1.1,sta a ζ)

/-- The field at a is independent of the root disk and the state. -/
def RootInd (a : List ℕ) : Prop := seedLaw.map (fun ζ => (rsta a ζ,P1940.field a ζ)) = (seedLaw.map (rsta a)).prod (levelLaw 0)

section
variable {a : List ℕ} (h : Core a) (hr : RootInd a)

include h in
theorem rsta_meas : AEMeasurable (rsta a) seedLaw := measurable_fst.fst.aemeasurable.prodMk h.ms
include h in
theorem rsta_prob : IsProbabilityMeasure (seedLaw.map (rsta a)) := (Measure.isProbabilityMeasure_map_iff (rsta_meas h)).2 inferInstance

include h hr

theorem root_draw : seedLaw.map (fun ζ => (rsta a ζ,noise a ζ)) = (seedLaw.map (rsta a)).prod noiseLaw := by
  have := rsta_prob h
  have k := future a.length (A := fun ζ => (rsta a ζ,P1940.field a ζ)) ((rsta_meas h).prodMk h.mf)
    (fun z m e e' he => by
      have g := gift_spares z m a he
      show ((z.1,(((gift z (m,e) a).disk,_),((_,_,_),m))),(gift z (m,e) a).field) = ((z.1,(((gift z (m,e') a).disk,_),((_,_,_),m))),(gift z (m,e') a).field)
      rw [g]) (B := fun e => e a) (measurable_pi_apply a) (fun e e' he => he a le_rfl)
  have e1 : sparesLaw.map (fun e => e a) = extLaw := (measurePreserving_eval_infinitePi (fun _ : List ℕ => extLaw) a).map_eq
  rw [e1, hr] at k
  have q := measurePreserving_prodAssoc (seedLaw.map (rsta a)) (levelLaw 0) extLaw
  have q' := q.map_eq
  have t : AEMeasurable (fun ζ : P1854.Seed => ((rsta a ζ,P1940.field a ζ),ζ.2.2 a)) seedLaw :=
    ((rsta_meas h).prodMk h.mf).prodMk ((measurable_pi_apply a).comp measurable_snd.snd).aemeasurable
  rw [← k, AEMeasurable.map_map_of_aemeasurable q.measurable.aemeasurable t] at q'
  exact q'

variable (hp : Place a) (K : Known)
include hp K

theorem root_fields : seedLaw.map (fun ζ => ((rsta a ζ,past (sam a ζ)),fld (sam a ζ))) =
    (seedLaw.map fun ζ => (rsta a ζ,past (sam a ζ))).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0) := by
  have := rsta_prob h
  have aP : AEMeasurable past law := past_meas K.roots K.charts
  have aF : AEMeasurable fld law := AEMeasurable.of_eval K.charts.1
  have j : MeasurePreserving (fun z : (S05.D × ℝ) × Noise => P1940.join z.1 z.2) (((S05.K 2 1).prod P475.un).prod noiseLaw) law := join_law
  have k0 : ((((S05.K 2 1).prod P475.un).prod noiseLaw).map fun z => ((z.1,past (P1940.join z.1 z.2)),fld (P1940.join z.1 z.2))) =
      (((S05.K 2 1).prod P475.un).prod noiseLaw |>.map fun z => (z.1,past (P1940.join z.1 z.2))).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0) := by
    have aL : AEMeasurable (fun w : Smp => ((w.1.1,w.1.2.1),past w)) law := (measurable_fst.fst.prodMk measurable_fst.snd.fst).aemeasurable.prodMk aP
    have e := K.fresh
    have aB := aL.prodMk aF
    rw [← j.map_eq] at e aL aB
    rw [AEMeasurable.map_map_of_aemeasurable aB j.measurable.aemeasurable, AEMeasurable.map_map_of_aemeasurable aL j.measurable.aemeasurable] at e
    exact e
  have mc : Measurable fun x : S05.D × Sta => param a x.2 := (param_meas a).comp measurable_snd
  have hc : (seedLaw.map (rsta a)).map (fun x : S05.D × Sta => param a x.2) ≪ (S05.K 2 1).prod P475.un := by
    have e := h.param_ac hp
    rw [AEMeasurable.map_map_of_aemeasurable (param_meas a).aemeasurable h.ms] at e
    rw [AEMeasurable.map_map_of_aemeasurable mc.aemeasurable (rsta_meas h)]
    exact e
  have q : Measure.QuasiMeasurePreserving (fun z : (S05.D × Sta) × Noise => P1940.join (param a z.1.2) z.2) ((seedLaw.map (rsta a)).prod noiseLaw) law :=
    join_law.quasiMeasurePreserving.comp (qmp (ρ := noiseLaw) mc hc)
  have k := fiber (F := fun z : (S05.D × ℝ) × Noise => past (P1940.join z.1 z.2)) (Q := fun z => fld (P1940.join z.1 z.2))
    (aP.comp_quasiMeasurePreserving j.quasiMeasurePreserving) (aF.comp_quasiMeasurePreserving j.quasiMeasurePreserving) k0 mc hc
  have b1 : AEMeasurable (fun z : (S05.D × Sta) × Noise => (z.1,past (P1940.join (param a z.1.2) z.2))) ((seedLaw.map (rsta a)).prod noiseLaw) :=
    measurable_fst.aemeasurable.prodMk (aP.comp_quasiMeasurePreserving q)
  have b2 := b1.prodMk (aF.comp_quasiMeasurePreserving q)
  rw [← root_draw h hr] at k b1 b2
  have t := (rsta_meas h).prodMk h.mn
  have k1 := (AEMeasurable.map_map_of_aemeasurable b2 t).symm.trans (k.trans (congrArg (fun M => Measure.prod M _) (AEMeasurable.map_map_of_aemeasurable b1 t)))
  simp only [sam_param]
  exact k1

theorem root_snoc (i : ℕ) : RootInd (a ++ [i]) := by
  have aP : AEMeasurable (fun ζ => past (sam a ζ)) seedLaw := h.sam_meas hp (past_meas K.roots K.charts)
  have aF : AEMeasurable (fun ζ => fld (sam a ζ)) seedLaw := h.sam_meas hp (AEMeasurable.of_eval K.charts.1)
  have e : ∀ᵐ ζ ∂seedLaw, sta (a ++ [i]) ζ = P1940.next (a ++ [i]) i (sta a ζ,past (sam a ζ)) ∧
      P1940.field (a ++ [i]) ζ = fld (sam a ζ) (rankM (path (sam a ζ)) i) ∧ ContinuousOn (gift ζ.1 ζ.2 (a ++ [i])).view (Metric.closedBall 0 1) := by
    filter_upwards [h.sam_ae hp K.fine, h.sam_ae hp K.fits, h.cont] with ζ h1 h2 h3
    exact snoc_eq (a := a) i h1 h2 h3
  have aX : AEMeasurable (fun ζ => (rsta a ζ,past (sam a ζ))) seedLaw := (rsta_meas h).prodMk aP
  have : IsProbabilityMeasure (seedLaw.map fun ζ => (rsta a ζ,past (sam a ζ))) := (Measure.isProbabilityMeasure_map_iff aX).2 inferInstance
  have hn1 : Measurable fun q : (S05.D × Sta) × Pst => rankM q.2.1.1 i := (measurable_rankM i).comp measurable_snd.fst.fst
  have s1 := select (μ := seedLaw.map fun ζ => (rsta a ζ,past (sam a ζ))) (π := levelLaw 0) hn1
  have k1 := s1.map_eq
  rw [← root_fields h hr hp K, AEMeasurable.map_map_of_aemeasurable s1.measurable.aemeasurable (aX.prodMk aF)] at k1
  have aG : AEMeasurable (fun ζ => fld (sam a ζ) (rankM (path (sam a ζ)) i)) seedLaw := measurable_snd.comp_aemeasurable (s1.measurable.comp_aemeasurable (aX.prodMk aF))
  have mg : Measurable fun q : (S05.D × Sta) × Pst => (q.1.1,P1940.next (a ++ [i]) i (q.1.2,q.2)) :=
    measurable_fst.fst.prodMk ((next_meas (a ++ [i]) i).comp (measurable_fst.snd.prodMk measurable_snd))
  have k3 := add_known aX aG k1 mg (q := rsta (a ++ [i])) (e.mono fun ζ hζ => Prod.ext rfl hζ.1)
  unfold RootInd
  rw [← k3]
  exact Measure.map_congr (e.mono fun ζ hζ => Prod.ext rfl hζ.2.1)
end

theorem root_nil : RootInd [] := by
  have q : MeasurePreserving (fun ζ : P1854.Seed => ((ζ.1.1,ζ.2.1),ζ.1.2)) seedLaw (((S05.K 2 1).prod P660.marksLaw).prod (levelLaw 0)) := by
    have q1 : MeasurePreserving (Prod.fst : Tape → P660.Marks) tapeLaw P660.marksLaw := measurePreserving_fst
    exact (swap_right (S05.K 2 1) (levelLaw 0) P660.marksLaw).comp ((MeasurePreserving.id germLaw).prod q1)
  have m1 : Measurable fun x : S05.D × P660.Marks => ((x.1,((x.1,fun i => (dpt i : ℂ)),((toCoord (S48.Rim.whole []),(1 : ℝ),true),x.2))) : S05.D × Sta) :=
    measurable_fst.prodMk ((measurable_fst.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_snd))
  have q0 : seedLaw.map (fun ζ : P1854.Seed => (ζ.1.1,ζ.2.1)) = (S05.K 2 1).prod P660.marksLaw := (measurePreserving_fst.comp q).map_eq
  exact add_known (p := fun ζ : P1854.Seed => (ζ.1.1,ζ.2.1)) (f := fun ζ : P1854.Seed => ζ.1.2) (measurable_fst.fst.prodMk measurable_snd.fst).aemeasurable
    measurable_fst.snd.aemeasurable (by rw [q0]; exact q.map_eq) m1 (Eventually.of_forall fun ζ => rfl)

/-- **The field is fresh, also given the root disk.** -/
theorem root_ind (K : Known) (a : List ℕ) : RootInd a := by
  induction a using List.reverseRecOn with
  | nil => exact root_nil
  | append_singleton a i ih =>
    obtain ⟨h, W⟩ := all_ae K a
    exact root_snoc h ih (place_of h W) K i

end CriticalFK.P1945
#print axioms CriticalFK.P1945.root_ind
