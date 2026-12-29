import CriticalFK.P1815Classes
import CriticalFK.P1898

/-! P1815: **`P1868.Gap8`**: a pool for sources, targets and root point in every spot. `P1815Lists` to `P1815Read`: seeds for lists and points in growing windows; `P1815Place`,
`P1815Kernel`: the pool; `P1815Fresh`, `P1815Law`: `fresh`; `P1815Moved`: `moved`; `P1815Shown` to `P1815Classes`: `shows`. Here: the Borel versions and the assembly. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815
open P1759 (Spot Base level isPresent callerOf rootTrace rimLength AgreeIn Classes IsNaming)
open S11 S15 P557 P701 P1602 I01

section Law
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel SurfaceInput K13.Data}

/-- Callers have length, or all their points are the pole. -/
theorem mass_of {u : P1759.Frame} (h : P1896.Typ u) {n : ℕ} (hn : isPresent u.2 n) : len u.2 n univ ≠ 0 ∨ ∀ z, (K13.quantum (K13.withBase u.2) n).embed z = pole := by
  by_cases h1 : (callerOf u.2 n).kind = 1
  · exact .inr fun z => P1868.embed_half (D := ((u.2,fun _ => (0,fun _ => 0)),pole)) h.tidy ((P1896.half_iff _ _).1 h1) z
  · obtain ⟨s,hs,-,e,-⟩ := (h.disks n ⟨hn,h1⟩).circle
    refine .inl ?_
    rw [len_univ]
    exact fun h0 => (ENNReal.ofReal_pos.2 hs).ne' (e.symm.trans h0)

/-- **Borel versions** of presence, names and number of the blue root caller. -/
theorem reader_exists (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hm : S10.L6_8) (hF : I01.FieldInputMeasurable) (hx : IsSurface .free x)
    (hq : K13.IsExploration q (I01.inputLaw x)) (ht : P1868.IsTidy q (I01.inputLaw x)) {N : Spot → ℕ → Base → ℕ → ℕ}
    (hN : IsNaming ((K13.jointInput x q).map K13.frameOf) N) :
    ∃ R : Reader, ∀ a, ∀ᵐ w ∂K13.jointInput x q, Fits R N a w.2.1.1 ∧ Heavy R w.2.1.1 := by
  have im := hq.markov
  have iJ := P1990.joint_prob (q := q) h0 h1 hx
  have iΛ := K13.surface_finite hx
  have mb : Measurable fun w : P1868.Full => w.2.1.1 := measurable_snd.fst.fst
  -- the law of the base
  have hr : AEMeasurable (fun d : Base => K13.rootCaller (K13.withBase d) true) ((K13.jointInput x q).map fun w => w.2.1.1) := by
    have hin := hF .free Ω x hx .marks P1602.marks_ok
    have i0 := hin.1
    have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
    have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable (ae_of_all _ fun u => rfl)
    rw [P1868.inputLaw_fst hF hx] at e
    have e2 := congrArg (Measure.map fun r : SurfaceInput × K13.Data => r.2.1.1) e
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at e2
    have h3 := hq.root
    rw [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
    have e3 : (K13.jointInput x q).map (fun w => w.2.1.1) = ((I01.inputLaw x) ⊗ₘ q).map ((fun D : K13.Data => D.1.1) ∘ Prod.snd) := e2
    rw [e3]; exact h3
  obtain ⟨L,hL,hLg⟩ := P223.exists_liftFamily h1.1 h1.2.1 (P1628.U6_1f_measurability_of h1.1)
  obtain ⟨-,h2⟩ := P1896.frames_ae h0 h1 hm hF hx hq ht ((P223.ae_goodJ P201.U6_1a_new h1.1 h1.2.1).and hLg)
  let R : Reader := ⟨fun n => {b | P1898.modelIn L b n},fun n => measurableSet_setOfPred.2 (P1898.modelIn_meas P201.U6_1a_new.1.2 h1.2.1 hL n),
    fun a k n => (hN.measurable a k n).mk,fun a k n => (hN.measurable a k n).measurable_mk,hr.mk,hr.measurable_mk⟩
  refine ⟨R,fun a => ?_⟩
  have n1 : ∀ᵐ w ∂K13.jointInput x q, ∀ k n, N a k w.2.1.1 n = R.nm a k n w.2.1.1 := ae_all_iff.2 fun k => ae_all_iff.2 fun n => by
    have h3 := (hN.measurable a k n).ae_eq_mk
    exact ae_of_ae_map K13.frameOf_measurable.aemeasurable (ae_of_ae_map measurable_snd.aemeasurable h3)
  have n2 := ae_of_ae_map mb.aemeasurable hr.ae_eq_mk
  have n3 := ae_all_iff.2 fun k => ae_of_ae_map K13.frameOf_measurable.aemeasurable (hN.apart a k)
  filter_upwards [n1,n2,n3,ae_of_ae_map K13.frameOf_measurable.aemeasurable h2,P1550.nice_ae h0 h1 hm hF hx hq ht] with w w1 w2 w3 w4 w5
  have hb : P223.GoodB L (P1896.baseOf w.2.1.1) := ⟨fun _ => w4.2.1,fun _ => w4.2.2⟩
  have ne : ∀ {n k}, len w.2.1.1 n (lev a k) ≠ 0 → rimLength w.2.1.1 n (level a k) ≠ 0 := fun {n k} h h' => by
    rw [rim_len] at h'
    exact h (Measure.restrict_eq_zero.1 h')
  have hroot : K13.IsRoot (K13.withBase w.2.1.1) true (R.rt w.2.1.1) := by
    obtain ⟨T,hT,-⟩ := w5.shown.tour
    have e : R.rt w.2.1.1 = K13.rootCaller (K13.withBase w.2.1.1) true := w2.symm
    rw [e]; exact hT.roots true
  have F : Fits R N a w.2.1.1 := ⟨fun n => (P1898.present_model hb n).symm,fun k n => (w1 k n).symm,
    fun k n m hn hm' hnm r1 r2 => w3 k n m hn hm' hnm (ne r1) (ne r2),w2.symm,hroot.1.1⟩
  refine ⟨F,fun n hn => mass_of w5.typ hn,(mass_of w5.typ F.root).resolve_right fun h => ?_⟩
  have hT := root_rim w5.typ hroot
  obtain ⟨v,-,e⟩ := rim_in w5.typ (n := R.rt w.2.1.1) hroot.1 hT.1 (z := 1) norm_one
  exact OnePoint.coe_ne_infty v (e.symm.trans (h 1))

/-- One spot. -/
theorem pool_one (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hx : IsSurface .free x) (hq : K13.IsExploration q (I01.inputLaw x)) (R : Reader)
    (hR : ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, R.rt u.2 = K13.rootCaller (K13.withBase u.2) true) (a : Spot) :
    ((K13.jointInput x q) ⊗ₘ R.pool a).map (fun r => (K13.frameOf r.1,r.2)) = ((K13.jointInput x q).map K13.frameOf).prod I01.seedsLaw := by
  have im := hq.markov
  have iJ := P1990.joint_prob (q := q) h0 h1 hx
  have iF := (Measure.isProbabilityMeasure_map_iff (μ := K13.jointInput x q) K13.frameOf_measurable.aemeasurable).2 iJ
  have is : IsProbabilityMeasure I01.seedsLaw := by unfold I01.seedsLaw; infer_instance
  have mf := K13.frameOf_measurable
  have me : Measurable fun f : Unit → I01.Seeds => f () := measurable_pi_apply ()
  have h := congrArg (Measure.map (Prod.map id fun f : Unit → I01.Seeds => f ())) (pool_fresh h0 h1 hx hq R hR (p := fun _ : Unit => a) fun i j hij => absurd (Subsingleton.elim i j) hij)
  rw [Measure.map_map (measurable_id.prodMap me) (by fun_prop), ← Measure.map_prod_map _ _ measurable_id me, Measure.map_id,
    (measurePreserving_eval (fun _ : Unit => I01.seedsLaw) ()).map_eq] at h
  have e : (P1759.piKernel fun _ : Unit => R.pool a).map (fun f => f ()) = R.pool a := by
    ext1 w
    rw [Kernel.map_apply _ me]
    exact (measurePreserving_eval (fun _ : Unit => R.pool a w) ()).map_eq
  have e2 : (K13.jointInput x q) ⊗ₘ R.pool a = ((K13.jointInput x q) ⊗ₘ P1759.piKernel fun _ : Unit => R.pool a).map (Prod.map id fun f => f ()) := by
    rw [← Measure.compProd_map me, e]
  rw [← h, e2, Measure.map_map (by fun_prop) (measurable_id.prodMap me)]
  rfl

end Law

/-- **`P1868.Gap8`**: recipes for sources, targets and root point in every spot. -/
theorem Gap8_of (h0 : CriticalFK.S02.CLE4SphereLaw) (h1 : CriticalFK.S10.P6_1) (hm : CriticalFK.S10.L6_8) : CriticalFK.P1868.Gap8 := by
  have hF : I01.FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of h0 h1.1)
  intro Ω _ x hx q hq ht N hN
  have im := hq.markov
  have iJ := P1990.joint_prob (q := q) h0 h1 hx
  have mf := K13.frameOf_measurable
  obtain ⟨R,hR⟩ := reader_exists h0 h1 hm hF hx hq ht hN
  have hRu : ∀ a, ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, Fits R N a u.2 ∧ Heavy R u.2 := fun a =>
    P192.ae_map_push mf (P := fun u : P1759.Frame => Fits R N a u.2 ∧ Heavy R u.2) (hR a)
  have hrt : ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, R.rt u.2 = K13.rootCaller (K13.withBase u.2) true := (hRu .proto).mono fun u hu => hu.1.rt
  refine ⟨R.pool,fun a => inferInstance,⟨fun I _ p hp => pool_fresh h0 h1 hx hq R hrt hp,?_,fun a ha P _ _ κ _ hκ => ?_⟩⟩
  · obtain ⟨G,r,g1,g2,g3⟩ := hN.moved
    refine ⟨{w | K13.frameOf w ∈ G ∧ Fits R N .proto w.2.1.1 ∧ ∀ c, Fits R N (.shell c) w.2.1.1},?_,fun c i hc hi w hw w' hw' hA => ?_⟩
    · filter_upwards [ae_of_ae_map mf.aemeasurable g1,hR .proto,ae_all_iff.2 fun c => hR (.shell c)] with w a1 a2 a3 using ⟨a1,a2.1,fun c => (a3 c).1⟩
    · have hM := g3 c i hc hi _ hw.1 _ hw'.1 ⟨hA.1.1.1,hA.1.1.2.1⟩
      rw [pool_moved (hw.2.2 c) hw'.2.1 (g2 c) hM hA]
  · have hE := pool_one h0 h1 hx hq R hrt a
    have is : IsProbabilityMeasure I01.seedsLaw := by unfold I01.seedsLaw; infer_instance
    let κ' : Kernel P1868.Full P := κ.comap K13.frameOf mf
    have t0 : ∀ᵐ r ∂(K13.jointInput x q) ⊗ₘ R.pool a, Copy R N a (enc₀.symm r.2) r.1 := by
      filter_upwards [told_ae h0 h1 hx hq R a (hRu a),P599.ae_fst_compProd _ (R.pool a) ((P1550.nice_ae h0 h1 hm hF hx hq ht).and (hR a))] with r a1 a2
      exact ⟨a2.1,a2.2.1,a1⟩
    have t1 : ∀ᵐ r ∂(K13.jointInput x q) ⊗ₘ (κ' ×ₖ R.pool a), Copy R N a (enc₀.symm r.2.2) r.1 := by
      have e1 : ((K13.jointInput x q) ⊗ₘ (κ' ×ₖ R.pool a)).map (Prod.map id Prod.snd) = (K13.jointInput x q) ⊗ₘ R.pool a := by
        rw [← Measure.compProd_map measurable_snd]
        congr 1
        exact (Kernel.snd_eq _).symm.trans (Kernel.snd_prod _ _)
      rw [← e1] at t0
      exact ae_of_ae_map (measurable_id.prodMap measurable_snd).aemeasurable t0
    have k1 := P1550.onFull_typical (U := a.win) (κ' ×ₖ R.pool a) (T := fun r => Copy R N a (enc₀.symm r.2.2) r.1) t1
    have k2 := P1550.onFull_frame (U := a.win) κ (R.pool a) hE (hN.agree a ha P κ hκ)
    have k3 := P1550.onFull_data (Λ := K13.jointInput x q) (U := a.win) (κ' ×ₖ R.pool a)
    intro _
    filter_upwards [k1,k2,k3] with l l1 l2 l3
    filter_upwards [l1,l2,l3] with ω m1 m2 m3 V O hV hO
    exact classes_same ha m1 (fun s t => congrArg Prod.fst (m3 s t)) m2 hV hO

end CriticalFK.P1815
#print axioms CriticalFK.P1815.Gap8_of
