import CriticalFK.P1940Step
import CriticalFK.P1940Marks
import CriticalFK.P652Dense
import CriticalFK.P1854Plan

/-! P1940: **`P1854.Gap1`**: the laws of disk, field and sample at every address of a tape. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1940
open S44 (levelLaw)
open P1854 P650
open P908 (Coord toCoord)

/-! ### All addresses -/

theorem good_ae {a : List ℕ} (h : Core a) (hp : Place a) (K : Known) : ∀ᵐ ζ ∂seedLaw, Good ζ a := by
  have d : ∀ᵐ ζ ∂seedLaw, ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, ζ.2.1 b (n+1) ∈ Ioo u v :=
    (Measure.quasiMeasurePreserving_snd (μ := germLaw) (ν := tapeLaw)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := P660.marksLaw) (ν := sparesLaw)).ae P652.marks_dense)
  filter_upwards [h.sam_ae hp K.fine, h.sam_ae hp K.start, d] with ζ h1 h2 h3
  obtain ⟨w1, w2, w3⟩ := window ζ a
  exact ⟨h1, h2, h3 _ _ _ w1 w2 w3⟩

theorem target_place {ζ : P1854.Seed} {a : List ℕ} : (G ζ a).place ζ.2.1 ((G ζ a).first ζ.2.1) = target (info a ζ) := place_eq a ζ

/-- Some target is always left. -/
theorem left_ae (a : List ℕ) : ∀ᵐ ζ ∂seedLaw, (G ζ a).Left ζ.2.1 ((G ζ a).first ζ.2.1) := by
  have d : ∀ᵐ ζ ∂seedLaw, ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, ζ.2.1 b (n+1) ∈ Ioo u v :=
    (Measure.quasiMeasurePreserving_snd (μ := germLaw) (ν := tapeLaw)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := P660.marksLaw) (ν := sparesLaw)).ae P652.marks_dense)
  filter_upwards [d] with ζ h3
  obtain ⟨w1, w2, w3⟩ := window ζ a
  exact first_left (h3 _ _ _ w1 w2 w3)

theorem place_size {a : List ℕ} (h : Core a) (W : ∀ᵐ ζ ∂seedLaw, Walk ζ a) :
    (seedLaw.map (info a)).map (fun r => (target r,r.1.2.1)) ≪ P475.un.prod (seedLaw.map fun ζ => (G ζ a).size) := by
  have m : Measurable fun r : Info => (target r,r.1.2.1) := target_meas.prodMk measurable_fst.snd.fst
  refine Measure.AbsolutelyContinuous.mk fun N mN hN => ?_
  rw [AEMeasurable.map_map_of_aemeasurable m.aemeasurable h.mi, Measure.map_apply_of_aemeasurable (m.comp_aemeasurable h.mi) mN]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [one_place h W mN hN, left_ae a] with ζ h1 h2
  have k := h1 _ h2
  rw [target_place] at k
  exact k

theorem place_of {a : List ℕ} (h : Core a) (W : ∀ᵐ ζ ∂seedLaw, Walk ζ a) : Place a := by
  have : IsProbabilityMeasure (seedLaw.map fun ζ => (G ζ a).size) := (Measure.isProbabilityMeasure_map_iff h.mz).2 inferInstance
  have k := (place_size h W).map (f := Prod.fst) measurable_fst
  have m : Measurable fun r : Info => (target r,r.1.2.1) := target_meas.prodMk measurable_fst.snd.fst
  rw [Measure.map_map measurable_fst m, Measure.map_fst_prod, measure_univ, one_smul,
    AEMeasurable.map_map_of_aemeasurable (measurable_fst.comp m).aemeasurable h.mi] at k
  exact k

theorem all_ae (K : Known) (a : List ℕ) : Core a ∧ ∀ᵐ ζ ∂seedLaw, Walk ζ a := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨core_nil, Eventually.of_forall fun ζ b i r e => by simp at e⟩
  | append_singleton a i ih =>
    obtain ⟨h, W⟩ := ih
    have hp := place_of h W
    refine ⟨h.snoc i hp K, ?_⟩
    filter_upwards [W, good_ae h hp K] with ζ h1 h2 b j r e
    rcases List.eq_nil_or_concat r with rfl | ⟨r', x, rfl⟩
    · obtain ⟨e1, -⟩ := List.append_inj' e rfl
      rw [← e1]; exact h2
    · have e' : a ++ [i] = (b ++ j :: r') ++ [x] := by rw [e]; simp
      obtain ⟨e1, -⟩ := List.append_inj' e' rfl
      exact h1 b j r' e1

/-! ### The four laws -/

section
variable {a : List ℕ} (h : Core a)
include h

/-- Disk and field are a critical disk and a free field, independent of rim and marks. -/
theorem Core.germ : seedLaw.map (fun ζ => ((disk a ζ,field a ζ),info a ζ)) = germLaw.prod (seedLaw.map (info a)) := by
  have := h.prob
  have := h.probi
  have q1 : MeasurePreserving (fun x : Sta => (x.2,x.1.1)) (seedLaw.map (sta a)) ((seedLaw.map (info a)).prod (S05.K 2 1)) :=
    ⟨measurable_snd.prodMk measurable_fst.fst, by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_snd.prodMk measurable_fst.fst).aemeasurable h.ms]; exact h.dsk⟩
  have q2 := (Measure.measurePreserving_swap (μ := seedLaw.map (info a)) (ν := germLaw)).comp
    ((measurePreserving_prodAssoc (seedLaw.map (info a)) (S05.K 2 1) (levelLaw 0)).comp (q1.prod (MeasurePreserving.id (levelLaw 0))))
  have e := q2.map_eq
  rw [← h.ind, AEMeasurable.map_map_of_aemeasurable q2.measurable.aemeasurable (h.ms.prodMk h.mf)] at e
  exact e

/-- The spare variables which are not used yet. -/
def tail (a : List ℕ) (e : Spares) : Spares := fun b => if b.length < a.length then fun _ => (((0,0,0),1),(0,0)) else e b

omit h in
theorem tail_meas (a : List ℕ) : Measurable (tail a) := by
  refine measurable_pi_iff.2 fun b => ?_
  by_cases hb : b.length < a.length
  · simp only [tail, hb, ite_true]; exact measurable_const
  · simp only [tail, hb, ite_false]; exact measurable_pi_apply b

omit h in
theorem tail_late (a : List ℕ) (e e' : Spares) (he : ∀ b : List ℕ, a.length ≤ b.length → e b = e' b) : tail a e = tail a e' := by
  funext b
  by_cases hb : b.length < a.length
  · simp only [tail, hb, ite_true]
  · simp only [tail, hb, ite_false]; exact he b (not_lt.1 hb)

theorem Core.free : AEMeasurable (fun ζ : P1854.Seed => (((gift ζ.1 ζ.2 a).disk,(gift ζ.1 ζ.2 a).field),rest ζ a)) seedLaw ∧
    seedLaw.map (fun ζ => (((gift ζ.1 ζ.2 a).disk,(gift ζ.1 ζ.2 a).field),rest ζ a)) = germLaw.prod (seedLaw.map fun ζ => rest ζ a) := by
  have := h.probi
  have mt : AEMeasurable (fun ζ : P1854.Seed => tail a ζ.2.2) seedLaw := ((tail_meas a).comp measurable_snd.snd).aemeasurable
  have m1 : AEMeasurable (fun ζ => ((disk a ζ,field a ζ),info a ζ)) seedLaw := (h.md.prodMk h.mf).prodMk h.mi
  have m : AEMeasurable (fun ζ => ((disk a ζ,field a ζ),(info a ζ,tail a ζ.2.2))) seedLaw := (h.md.prodMk h.mf).prodMk (h.mi.prodMk mt)
  refine ⟨m, ?_⟩
  have k1 := future a.length m1 (fun z m e e' he => by
    show (((gift z (m,e) a).disk,(gift z (m,e) a).field),((_,_,_),m)) = (((gift z (m,e') a).disk,(gift z (m,e') a).field),((_,_,_),m))
    rw [gift_spares z m a he]) (tail_meas a) (tail_late a)
  have k2 := future a.length h.mi (fun z m e e' he => by
    show ((toCoord (gift z (m,e) a).rim,_,_),m) = ((toCoord (gift z (m,e') a).rim,_,_),m)
    rw [gift_spares z m a he]) (tail_meas a) (tail_late a)
  have : IsProbabilityMeasure (sparesLaw.map (tail a)) := (Measure.isProbabilityMeasure_map_iff (tail_meas a).aemeasurable).2 inferInstance
  rw [h.germ] at k1
  have q := measurePreserving_prodAssoc germLaw (seedLaw.map (info a)) (sparesLaw.map (tail a))
  have e := q.map_eq
  rw [← k1, ← k2, AEMeasurable.map_map_of_aemeasurable q.measurable.aemeasurable (m1.prodMk mt)] at e
  exact e

theorem Core.fresh : AEMeasurable (fun ζ : P1854.Seed => ((gift ζ.1 ζ.2 a).field,shown ζ a)) seedLaw ∧
    seedLaw.map (fun ζ => ((gift ζ.1 ζ.2 a).field,shown ζ a)) = (levelLaw 0).prod (seedLaw.map fun ζ => shown ζ a) := by
  have g : Measurable fun x : Sta => (x.1,x.2.1) := measurable_fst.prodMk measurable_snd.fst
  have ms : AEMeasurable (fun ζ => shown ζ a) seedLaw := g.comp_aemeasurable h.ms
  refine ⟨h.mf.prodMk ms, ?_⟩
  have : IsProbabilityMeasure (seedLaw.map fun ζ => shown ζ a) := (Measure.isProbabilityMeasure_map_iff ms).2 inferInstance
  have k := add_known h.ms h.mf h.ind g (q := fun ζ => shown ζ a) (Eventually.of_forall fun ζ => rfl)
  have e := (Measure.measurePreserving_swap (μ := seedLaw.map fun ζ => shown ζ a) (ν := levelLaw 0)).map_eq
  rw [← k, AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (ms.prodMk h.mf)] at e
  exact e

omit h in
theorem join_law2 : MeasurePreserving (fun z : ℝ × (S05.D × Noise) => P1940.join (z.2.1,z.1) z.2.2) (P475.un.prod ((S05.K 2 1).prod noiseLaw)) law := by
  have q1 := (measurePreserving_prodAssoc P475.un (S05.K 2 1) noiseLaw).symm
  have q2 := (Measure.measurePreserving_swap (μ := P475.un) (ν := S05.K 2 1)).prod (MeasurePreserving.id noiseLaw)
  exact join_law.comp (q2.comp q1)

theorem Core.mr : AEMeasurable (fun ζ => (info a ζ,(source a (info a ζ) (disk a ζ),noise a ζ))) seedLaw :=
  h.mi.prodMk (((source_meas a).comp_aemeasurable (h.mi.prodMk h.md)).prodMk h.mn)

variable (W : ∀ᵐ ζ ∂seedLaw, Walk ζ a)
include W

theorem Core.sample : AEMeasurable (fun ζ : P1854.Seed => (smp ζ.1 ζ.2 a,(gift ζ.1 ζ.2 a).size)) seedLaw ∧
    seedLaw.map (fun ζ => (smp ζ.1 ζ.2 a,(gift ζ.1 ζ.2 a).size)) ≪ P650.law.prod (seedLaw.map fun ζ => (gift ζ.1 ζ.2 a).size) := by
  have := h.probi
  have hS : IsProbabilityMeasure (seedLaw.map fun ζ => (G ζ a).size) := (Measure.isProbabilityMeasure_map_iff h.mz).2 inferInstance
  have m : AEMeasurable (fun ζ => (sam a ζ,(G ζ a).size)) seedLaw := (h.sam_meas (place_of h W) aemeasurable_id).prodMk h.mz
  refine ⟨m, ?_⟩
  have mc : Measurable fun r : Info => (target r,r.1.2.1) := target_meas.prodMk measurable_fst.snd.fst
  have q1 := qmp (ρ := (S05.K 2 1).prod noiseLaw) mc (place_size h W)
  have q2 := (join_law2.prod (MeasurePreserving.id (seedLaw.map fun ζ => (G ζ a).size))).comp
    (swap_right P475.un (seedLaw.map fun ζ => (G ζ a).size) ((S05.K 2 1).prod noiseLaw))
  have q := q2.quasiMeasurePreserving.comp q1
  have e := q.absolutelyContinuous
  rw [← h.draw2, AEMeasurable.map_map_of_aemeasurable q.measurable.aemeasurable h.mr] at e
  refine Eq.trans_le ?_ le_rfl |>.absolutelyContinuous.trans e
  refine Measure.map_congr (Eventually.of_forall fun ζ => ?_)
  exact Prod.ext (sam_eq a ζ) rfl

theorem Core.next (j : ℕ) : (seedLaw.restrict {ζ | (gift ζ.1 ζ.2 a).Left ζ.2.1 j ∧ j ≠ (gift ζ.1 ζ.2 a).first ζ.2.1}).map
      (fun ζ => ((smp ζ.1 ζ.2 a,(gift ζ.1 ζ.2 a).place ζ.2.1 j),(gift ζ.1 ζ.2 a).size)) ≪
    (P650.law.prod P1854.unif).prod (seedLaw.map fun ζ => (gift ζ.1 ζ.2 a).size) := by
  have := h.probi
  have hS : IsProbabilityMeasure (seedLaw.map fun ζ => (G ζ a).size) := (Measure.isProbabilityMeasure_map_iff h.mz).2 inferInstance
  rw [unif_eq]
  set S := seedLaw.map fun ζ => (G ζ a).size
  let pl : Info → ℝ := fun r => P652.ownC r.1.1 (r.2 r.1.1.1 (j+1))
  have mpl : Measurable pl := P652.measurable_own.comp (measurable_fst.fst.prodMk ((P652.measurable_entry (j+1)).comp (measurable_fst.fst.prodMk measurable_snd)))
  let c : Info → (ℝ × ℝ) × ℝ := fun r => ((target r,pl r),r.1.2.1)
  have mc : Measurable c := (target_meas.prodMk mpl).prodMk measurable_fst.snd.fst
  let f : ((ℝ × ℝ) × ℝ) × (S05.D × Noise) → (Smp × ℝ) × ℝ := fun z => ((P1940.join (z.2.1,z.1.1.1) z.2.2,z.1.1.2),z.1.2)
  have qf : MeasurePreserving f (((P475.un.prod P475.un).prod S).prod ((S05.K 2 1).prod noiseLaw)) ((law.prod P475.un).prod S) :=
    (((join_law2.prod (MeasurePreserving.id P475.un)).comp (swap_right P475.un P475.un ((S05.K 2 1).prod noiseLaw))).prod (MeasurePreserving.id S)).comp
      (swap_right (P475.un.prod P475.un) S ((S05.K 2 1).prod noiseLaw))
  have m : AEMeasurable (fun ζ => ((sam a ζ,pl (info a ζ)),(G ζ a).size)) seedLaw :=
    ((h.sam_meas (place_of h W) aemeasurable_id).prodMk (mpl.comp_aemeasurable h.mi)).prodMk h.mz
  refine Measure.AbsolutelyContinuous.mk fun N mN hN => ?_
  -- places for which the sample is not typical
  set B : Set ((ℝ × ℝ) × ℝ) := {p | ((S05.K 2 1).prod noiseLaw) {y | f (p,y) ∈ N} ≠ 0}
  have mfN : MeasurableSet (f ⁻¹' N) := qf.measurable mN
  have mB : MeasurableSet B := (measurable_measure_prodMk_left mfN) (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hB : ((P475.un.prod P475.un).prod S) B = 0 := by
    rw [← qf.measure_preimage mN.nullMeasurableSet, Measure.prod_apply mfN, lintegral_eq_zero_iff (measurable_measure_prodMk_left mfN)] at hN
    exact hN
  set N' : Set (Info × (S05.D × Noise)) := {z | c z.1 ∉ B ∧ f (c z.1,z.2) ∈ N}
  have mN' : MeasurableSet N' := (mc.comp measurable_fst mB.compl).inter (((mc.comp measurable_fst).prodMk measurable_snd) mfN)
  have z : ((seedLaw.map (info a)).prod ((S05.K 2 1).prod noiseLaw)) N' = 0 := by
    rw [Measure.prod_apply mN', lintegral_eq_zero_iff (measurable_measure_prodMk_left mN')]
    refine Eventually.of_forall fun r => ?_
    by_cases hr : c r ∈ B
    · exact measure_mono_null (fun y hy => absurd hr hy.1) measure_empty
    · exact measure_mono_null (fun y hy => hy.2) (not_not.1 hr)
  rw [← h.draw2] at z
  have k := ae_of_ae_map h.mr (measure_eq_zero_iff_ae_notMem.1 z)
  have main : ∀ᵐ ζ ∂seedLaw, (G ζ a).Left ζ.2.1 j → j ≠ (G ζ a).first ζ.2.1 → ((sam a ζ,pl (info a ζ)),(G ζ a).size) ∉ N := by
    filter_upwards [k, two_places h W mB hB, left_ae a] with ζ h1 h2 h3 h4 h5 h6
    have h7 := h2 _ j h5.symm h3 h4
    rw [target_place] at h7
    refine h1 ⟨h7, ?_⟩
    rw [sam_eq] at h6
    exact h6
  rw [Measure.map_apply_of_aemeasurable (show AEMeasurable (fun ζ : P1854.Seed => ((smp ζ.1 ζ.2 a,(gift ζ.1 ζ.2 a).place ζ.2.1 j),(gift ζ.1 ζ.2 a).size)) _ from m.restrict) mN,
    Measure.restrict_apply₀ (AEMeasurable.nullMeasurableSet_preimage (show AEMeasurable (fun ζ : P1854.Seed => ((smp ζ.1 ζ.2 a,(gift ζ.1 ζ.2 a).place ζ.2.1 j),(gift ζ.1 ζ.2 a).size)) _ from m.restrict) mN)]
  refine measure_eq_zero_iff_ae_notMem.2 (main.mono fun ζ h1 h2 => h1 h2.2.1 h2.2.2 h2.1)
end

theorem chain_of (K : Known) (a : List ℕ) : ChainAt a := by
  obtain ⟨h, W⟩ := all_ae K a
  exact ⟨h.free, h.fresh, h.sample W, h.next W⟩

/-- **`P1854.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S44.P5_3) (h2 : CriticalFK.S44.TourUnique) (h3 : CriticalFK.S44.Q13_fresh) (h4 : CriticalFK.S44.Q17_return)
    (h5 : CriticalFK.S44.Q17_clock) : CriticalFK.P1854.Gap1 := chain_of (known_of h1 h2 h3 h4 h5)

end CriticalFK.P1940
#print axioms CriticalFK.P1940.Gap1_of
