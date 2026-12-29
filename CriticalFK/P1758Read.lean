import CriticalFK.P1758Limit
import CriticalFK.P705Walls
import CriticalFK.P606Within

/-! P1758: the loops in a ring are read from the added field in the ring (S10.P6_1), at every place. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1602 CriticalFK.P1761 CriticalFK.P557 CriticalFK.S15
open S10 (WallSample AuxiliaryField LocalAuxiliaryField Occurs walls ValidSystem Enumerates unmarked scalarPullback localField
  auxiliaryLaw PreliminaryCoupling preliminaryLaw selectedWall)
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

/-- The walls inside a window from the field there, by a Borel map with good values. -/
theorem good_reader (hb : S10.U6_1b) (hh : S10.U6_1h) (U : Window) :
    ∃ R : LocalAuxiliaryField U → AuxiliaryField, Measurable R ∧ ∀ᵐ J ∂auxiliaryLaw,
      P801.SameContainedWalls (onSphere U) (walls false J) (walls false (R (localField U J))) ∧
        ValidSystem false (walls false (R (localField U J))) := by
  have := P206.auxiliary_standardBorel
  have := P208.localAuxiliary_standardBorel U
  have : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩
  have hK : S10.IsExteriorKernel U (S10.exteriorKernel U) := Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  have : IsMarkovKernel (S10.exteriorKernel U) := hK.1
  have h1 := P1069.contained_of hb hh U false
  have h2 := P1069.ae_pair_swap U (R := fun J J' => ∀ W, Occurs (walls false J) W →
    W.loop.trace ⊆ onSphere U → P1069.Occ false J' W) h1
  have hv : ∀ᵐ x ∂(auxiliaryLaw.map (localField U)).compProd (S10.exteriorKernel U), ValidSystem false (walls false x.2) := by
    have hm : Measurable fun J : AuxiliaryField => (localField U J,J) := (P203.measurable_localField U).prodMk measurable_id
    rw [← hK.2]
    exact Lib.N22_1.ae_map_pred_source_sigmaFinite hm (hh false).1.2.2
  have h3 : ∀ᵐ x ∂(auxiliaryLaw.map (localField U)).compProd ((S10.exteriorKernel U).prod (S10.exteriorKernel U)),
      P801.SameContainedWalls (onSphere U) (walls false x.2.1) (walls false x.2.2) ∧ ValidSystem false (walls false x.2.2) := by
    filter_upwards [h1, h2, P206.ae_conditional_product_right (κ := S10.exteriorKernel U) hv] with x h3 h4 h5
    refine ⟨⟨h3, fun V hV hVU => ?_⟩, h5⟩
    obtain ⟨W, hW, hs⟩ := h4 V hV hVU
    exact ⟨W, hW, P208.sameWall_symm hs⟩
  obtain ⟨F, hF, h4⟩ := P208.measurable_representative_of_conditional_pairs (auxiliaryLaw.map (localField U)) (S10.exteriorKernel U)
    (fun _ J J' => P801.SameContainedWalls (onSphere U) (walls false J) (walls false J') ∧ ValidSystem false (walls false J')) h3
  rw [← hK.2] at h4
  exact ⟨F, hF, ae_of_ae_map ((P203.measurable_localField U).prodMk measurable_id).aemeasurable h4⟩

/-- What holds for both colours of the coupling holds for the added field, together with the loops. -/
theorem added_ae (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) {p : WallSample → Prop}
    (hp : ∀ Q : Measure WallSample, PreliminaryCoupling false Q → ∀ᵐ w ∂Q, p w) {S : Measure Place} [IsProbabilityMeasure S]
    (hS : S ≪ sphereLoops.prod (gaussianReal 0 1)) :
    ∀ᵐ r ∂S ⊗ₘ addedKernel, r.1.1.2 = unmarked r.2.2 ∧ p r.2 := by
  have hb := (h6 false).1
  have hf := P513.FieldCompanionExtension_of hC h6
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hF := P644.Fair.up.measurable_F
  have hu : Measurable fun w : WallSample => unmarked w.2 := hb.2.2.2.1
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hp _ hb))
  obtain ⟨N', hN', hNm', hN0'⟩ := exists_measurable_superset_of_null (ae_iff.1 (hp _ (P644.Fair.Sym.image P644.Fair.up hC hb)))
  have hboth : ∀ᵐ w ∂preliminaryLaw false, w ∉ N ∧ P644.Fair.up.F w ∉ N' :=
    (measure_eq_zero_iff_ae_notMem.1 hN0).and (ae_of_ae_map hF.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0'))
  have h1 := P705.companion_ae hf h6 hboth
  have h2 : ∀ᵐ X ∂S, ∀ᵐ w ∂fieldCompanionKernel X.1, X.1.2 = unmarked w.2 ∧ w ∉ N ∧ P644.Fair.up.F w ∉ N' :=
    hS.ae_le (Measure.quasiMeasurePreserving_fst.ae h1)
  have hset : MeasurableSet {r : Place × WallSample | (r.2 ∉ N ∨ r.2 ∉ N') ∧ r.1.1.2 = unmarked r.2.2} :=
    ((measurable_snd hNm).compl.union (measurable_snd hNm').compl).inter
      (measurableSet_eq_fun measurable_fst.fst.snd (hu.comp measurable_snd))
  have h3 : ∀ᵐ r ∂S ⊗ₘ addedKernel, (r.2 ∉ N ∨ r.2 ∉ N') ∧ r.1.1.2 = unmarked r.2.2 := by
    refine (Measure.ae_compProd_iff hset).2 (h2.mono fun X hX => ?_)
    rw [addedKernel, Kernel.map_apply _ tossed_measurable, Kernel.prod_apply, Kernel.const_apply, Kernel.comap_apply]
    refine (ae_map_iff tossed_measurable.aemeasurable (measurable_prodMk_left (x := X) hset)).2 ?_
    refine (Measure.quasiMeasurePreserving_snd.ae hX).mono fun b ⟨k1,k2,k3⟩ => ?_
    unfold tossed
    split_ifs with h
    · exact ⟨.inl k2,k1⟩
    · rw [flip_eq]; exact ⟨.inr k3,k1.trans (P644.Fair.up.unmarked_F b.2).symm⟩
  refine h3.mono fun r hr => ⟨hr.2, ?_⟩
  rcases hr.1 with h | h
  · by_contra hc; exact h (hN hc)
  · by_contra hc; exact h (hN' hc)

/-- Loops of a collection and walls of a sequence which enumerates it. -/
theorem occurs_loop {S : S10.WallSystem} {Γ : LoopCollection} (h : Enumerates S Γ) {V : S10.Wall} (hV : Occurs S V)
    (hs : V.loop.IsSimple) : ∃ i : Occurrence Γ, occurrenceLoop i = V.loop := by
  obtain ⟨n, hn⟩ := hV
  have hd : 0 < V.loop.diameter :=
    Metric.diam_pos (P209.simple_trace_nontrivial hs) (P170.trace_isClosed _).isCompact.isBounded
  have h6 : 0 < Γ.multiplicity ⟨V.loop, hd⟩ := by
    have h8 : 0 < ({n | ∃ W', S n = some W' ∧ W'.loop = V.loop} : Set ℕ).encard := encard_pos.2 ⟨n, V, hn, rfl⟩
    rw [← h ⟨V.loop, hd⟩] at h8
    exact_mod_cast h8
  exact ⟨⟨(⟨V.loop, hd⟩, 0), h6⟩, rfl⟩

/-! ### The places -/

def zp : Option GridCode → ℂ
  | none => 0
  | some c => shellShift c
def rp : Option GridCode → ℝ
  | none => 1
  | some c => (ringAt c).radius
def τp (p : Option GridCode) : ℝ := label p * Real.log 2

theorem rp_pos : ∀ p, 0 < rp p
  | none => one_pos
  | some c => radius_pos c

theorem move_similar : ∀ p, move p = similar (zp p) (rp p) (rp_pos p)
  | none => Homeomorph.ext fun z => by
      cases z with
      | none => rfl
      | some z =>
        change OnePoint.some z = OnePoint.some (((1:ℝ):ℂ) * z + 0)
        congr 1; push_cast; ring
  | some c => rfl

theorem free_similar {p : Option GridCode} (hp : Valid p) : MarkFree (Metric.closedBall (zp p + rp p * 10) (4 * rp p)) := by
  cases p with
  | none =>
    refine ⟨isCompact_closedBall _ _, ?_, ?_⟩ <;>
    · rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [zp, rp]
      norm_num
  | some c =>
    have e : zp (some c) + rp (some c) * 10 = (ringAt c).center := by simp [zp, rp, shellShift]
    rw [e]; exact hp.1

theorem zoom_one (F : Fields) : zoomFields 0 ((1:ℝ):ℂ) 0 F = F := by
  have e : (fun w : ℂ => 0 + ((1:ℝ):ℂ) * w) = id := by funext w; simp
  have hc : MoT.Conf (id : ℂ → ℂ) (⊤ : Window) ⊤ := ⟨differentiableOn_id, injOn_id _, fun _ h => h⟩
  have hid : ∀ h : PlaneField, MoT.S03F1.comp ⊤ id h = h := fun h => by
    unfold MoT.S03F1.comp
    rw [Lib.N21_2.pullAdd_id_restrict le_rfl, Lib.N21_2.restrictField_self]
  unfold zoomFields
  rw [e, hid]
  refine Prod.ext ?_ ?_
  · change shift F.1 (2 * Real.log ‖((1:ℝ):ℂ)‖ + 0) = F.1
    have := shift_nil F.1
    simpa using this
  · change scalarPullback ⊤ ⊤ id (localField ⊤ F.2) = F.2
    rw [local_top]
    obtain ⟨h, hh⟩ := Quot.exists_rep F.2
    rw [← hh]
    change scalarPullback ⊤ ⊤ id (reduceField S10.commonPeriod h) = reduceField S10.commonPeriod h
    rw [P348.pull_red (W := ⊤) (U := ⊤) ⟨(0:ℂ), trivial⟩ hc, hid]

theorem near_zoom (p : Option GridCode) (F : Fields) :
    near p F = S16.localFields protoWindow (zoomFields (zp p) (rp p : ℂ) (τp p) F) := by
  cases p with
  | none =>
    change S16.localFields protoWindow F = S16.localFields protoWindow (zoomFields 0 ((1:ℝ):ℂ) (((0:ℕ):ℝ) * Real.log 2) F)
    rw [Nat.cast_zero, zero_mul, zoom_one]
  | some c => rfl

end CriticalFK.P1758
