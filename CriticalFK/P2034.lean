import CriticalFK.P1815
import CriticalFK.P1550Plan

/-! P2034: **`P1550.Gap2`**: seeds for sources, targets and root point in a countable family of disjoint windows at once. The pool of one window is that of `P1868.Gap8` at the spot
`patch (C i)` (`P1815.Reader.pool`); given the exploration the windows are independent (`allK`). `all_fresh`: the seeds are fresh given the frame (`P1815.pools_all`). `shown_of`: what
the seeds show (`P1815.told_ae`), with one function for all names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P2034
open P1759 (Spot Base level isPresent rimLength Apart IsNaming)
open P1815 (Reader J₀ Pl Lst Fits Heavy Told Uses pts partsOf partsOf_meas enc₀ lev lens len tb sb pread tread sub code)
open I01 (Seeds seedsLaw)

/-! ### The pool of all windows -/

section Pool
variable (R : Reader) {I : Type} [Countable I] (C : I → Window)

/-- Independent pools for all windows, from base and ends. -/
def allK : Kernel (Base × P1990.Ends) (I → Seeds) :=
  ⟨fun w => Measure.infinitePi fun i => R.poolK (.patch (C i)) w,
    P227.measurable_infinitePi (ν := fun i w => R.poolK (.patch (C i)) w) (fun i => (R.poolK (.patch (C i))).measurable) fun _ _ => inferInstance⟩

instance : IsMarkovKernel (allK R C) := ⟨fun w => by change IsProbabilityMeasure (Measure.infinitePi fun i => R.poolK (.patch (C i)) w); infer_instance⟩

def all : Kernel P1868.Full (I → Seeds) := (allK R C).comap partsOf partsOf_meas
instance : IsMarkovKernel (all R C) := by unfold all; infer_instance

/-- One window sees the pool of its spot. -/
theorem all_eval (i : I) : (all R C).map (fun e => e i) = R.pool (.patch (C i)) := by
  ext1 w
  rw [Kernel.map_apply _ (measurable_pi_apply i)]
  exact (measurePreserving_eval_infinitePi (fun i => R.poolK (.patch (C i)) (partsOf w)) i).map_eq
end Pool

/-- **The seeds of all windows are fresh given fields, central loop and base** (`P1815.pool_fresh` for countable families). -/
theorem all_fresh (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {Ω : Type} [MeasurableSpace Ω] {κ : I01.SurfaceKind} {x : I01.RawSurfaceData Ω} (hx : I01.IsSurface κ x)
    {q : Kernel K13.Input K13.Data} (hq : K13.IsExploration q (I01.inputLaw x)) (R : Reader)
    (hR : ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, R.rt u.2 = K13.rootCaller (K13.withBase u.2) true) {I : Type} [Countable I] {C : I → Window}
    (hd : Pairwise fun i j => Disjoint (C i : Set ℂ) (C j : Set ℂ)) :
    ((K13.jointInput x q) ⊗ₘ all R C).map (fun r => (K13.frameOf r.1,r.2)) = ((K13.jointInput x q).map K13.frameOf).prod (Measure.infinitePi fun _ => seedsLaw) := by
  have := hq.markov
  have iJ := P1990.joint_prob (q := q) hC h6 hx
  have : IsProbabilityMeasure seedsLaw := by unfold I01.seedsLaw; infer_instance
  have hp : Apart fun i => Spot.patch (C i) := hd
  obtain ⟨η,iη,h1,h2⟩ := P1815.frame_fresh hC h6 hx hq
  have iF : IsProbabilityMeasure (P1815.frameLaw x q) := (Measure.isProbabilityMeasure_map_iff K13.frameOf_measurable.aemeasurable).2 iJ
  refine Measure.ext fun A hA => ?_
  have m1 : Measurable fun r : P1868.Full × (I → Seeds) => (K13.frameOf r.1,r.2) := (K13.frameOf_measurable.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply m1 hA, Measure.compProd_apply (m1 hA), Measure.prod_apply hA]
  let g : P1759.Frame × P1990.Ends → ℝ≥0∞ := fun v => allK R C (v.1.2,v.2) (Prod.mk v.1 ⁻¹' A)
  have mg : Measurable g := by
    let K' : Kernel (P1759.Frame × P1990.Ends) (I → Seeds) := (allK R C).comap (fun v => (v.1.2,v.2)) (by fun_prop)
    have mA : MeasurableSet {v : (P1759.Frame × P1990.Ends) × (I → Seeds) | (v.1.1,v.2) ∈ A} := (measurable_fst.fst.prodMk measurable_snd) hA
    exact Kernel.measurable_kernel_prodMk_left (κ := K') mA
  have mp : Measurable fun r : P1868.Full => (K13.frameOf r,P1990.endsAt r) := K13.frameOf_measurable.prodMk P1990.endsAt_measurable
  have e1 : ∫⁻ w, all R C w (Prod.mk w ⁻¹' ((fun r : P1868.Full × (I → Seeds) => (K13.frameOf r.1,r.2)) ⁻¹' A)) ∂K13.jointInput x q =
      ∫⁻ w, g (K13.frameOf w,P1990.endsAt w) ∂K13.jointInput x q := lintegral_congr fun w => rfl
  rw [e1, ← lintegral_map mg mp, h2, Measure.lintegral_compProd mg]
  refine lintegral_congr_ae ?_
  filter_upwards [h1,hR] with u hu hu'
  have mk : Measurable fun s => Measure.infinitePi fun i => R.poolK (.patch (C i)) (u.2,s) := (allK R C).measurable.comp measurable_prodMk_left
  rw [hu, ← P1815.pools_all R hp hu', Measure.bind_apply (measurable_prodMk_left hA) mk.aemeasurable]
  rfl

/-! ### What the seeds show -/

/-- Reading an entry of a list. -/
def dec (v : Bool × Pl) : Option Pl := if v.1 then some v.2 else none

theorem dec_enc (o : Option Pl) : dec (P1990.enc pole o) = o := by cases o <;> rfl

section Read
variable (a : Spot) (K : ℕ)

def readS (c : ℕ → ℕ) (π : Measure Sph) (s : Seeds) : Sph := pread pole (sb a) (fun k => π.restrict (lev a k)) (fun k => enc₀.symm s (.inl (k,c k))) K
def readT (c : ℕ → ℕ) (π : Measure Sph) (s : Seeds) (j : ℕ) : Option Sph :=
  dec (tread pole (tb a) (fun k => π.restrict (lev a k)) (fun k => enc₀.symm s (.inr (.inl (k,c k)))) K j)
def readR (π : Measure Sph) (s : Seeds) : Sph := pread pole (sb a) (fun k => π.restrict (lev a k)) (fun k => enc₀.symm s (.inr (.inr k))) K
end Read

theorem lens_eq (a : Spot) (b : Base) (n : ℕ) {k K : ℕ} (hk : k ≤ K) : lens a b n k = (rimLength b n (level a K)).restrict (lev a k) := by
  unfold P1815.lens
  rw [P1815.rim_len, Measure.restrict_restrict (P1815.lev_meas a k), inter_eq_self_of_subset_left (show lev a k ⊆ onSphere (level a K) from P1815.lev_mono a hk)]

theorem rim_ne {a : Spot} {b : Base} {n K : ℕ} (h : len b n (lev a K) ≠ 0) : rimLength b n (level a K) ≠ 0 := fun h' => by
  rw [P1815.rim_len] at h'
  exact h (Measure.restrict_eq_zero.1 h')

/-- From `Told` to `Shown`. -/
theorem shown_of {R : Reader} {N : Spot → ℕ → Base → ℕ → ℕ} {C : Window} {w : P1868.Full} {s : Seeds} (F : Fits R N (.patch C) w.2.1.1)
    (T : Told R (.patch C) w.2.1.1 (pts w.2.1.1 (partsOf w).2) (enc₀.symm s)) (K : ℕ) :
    P1550.Shown N C K (readS (.patch C) K) (readT (.patch C) K) (readR (.patch C) K) w s := by
  have hc : ∀ n k, k ≤ K → R.nm (.patch C) k n w.2.1.1 = P1550.code N C K w.2.1.1 n k := fun n k hk => by
    unfold P1550.code; rw [ite_eq_left hk, F.nm]
  refine ⟨fun n hn => ⟨fun h => ?_,fun j => ?_⟩,fun h => ?_⟩
  · obtain ⟨h1,h2⟩ := T.src n ((F.pr n).2 hn.1) K h
    refine ⟨rim_ne h1,h2.trans ?_⟩
    exact P1815.pread_congr (fun k hk => lens_eq _ _ _ hk) fun k hk => by rw [hc n k hk]
  · have h1 := T.tgt n ((F.pr n).2 hn.1) K
    have h2 : tread pole (tb (.patch C)) (lens (.patch C) w.2.1.1 n) (fun k => enc₀.symm s (.inr (.inl (k,R.nm (.patch C) k n w.2.1.1)))) K =
        tread pole (tb (.patch C)) (fun k => (rimLength w.2.1.1 n (level (.patch C) K)).restrict (lev (.patch C) k))
          (fun k => enc₀.symm s (.inr (.inl (k,P1550.code N C K w.2.1.1 n k)))) K :=
      P1815.tread_congr (fun k hk => lens_eq _ _ _ hk) fun k hk => by rw [hc n k hk]
    have h3 := congrArg dec (congrFun (h1.trans h2) j)
    rw [P1815.sub_code, dec_enc] at h3
    exact h3
  · obtain ⟨h1,h2⟩ := T.root K h
    have hr : R.rt w.2.1.1 = K13.rootCaller w.2.1 true := F.rt
    rw [← hr]
    exact ⟨rim_ne h1,h2.trans (P1815.pread_congr (fun k hk => lens_eq _ _ _ hk) fun _ _ => rfl)⟩

/-- **`P1550.Gap2`**: seeds for the ends in a countable family of disjoint windows at once. -/
theorem Gap2_of (h0 : CriticalFK.S02.CLE4SphereLaw) (h1 : CriticalFK.S10.P6_1) (hm : CriticalFK.S10.L6_8) : CriticalFK.P1550.Gap2 := by
  have hF : I01.FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of h0 h1.1)
  intro Ω _ x hx q hq ht N hN I _ C _ hd
  have im := hq.markov
  have iJ := P1990.joint_prob (q := q) h0 h1 hx
  have mf := K13.frameOf_measurable
  obtain ⟨R,hR⟩ := P1815.reader_exists h0 h1 hm hF hx hq ht hN
  have hRu : ∀ a, ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, Fits R N a u.2 ∧ Heavy R u.2 := fun a =>
    P192.ae_map_push mf (P := fun u : P1759.Frame => Fits R N a u.2 ∧ Heavy R u.2) (hR a)
  have hrt : ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, R.rt u.2 = K13.rootCaller (K13.withBase u.2) true := (hRu .proto).mono fun u hu => hu.1.rt
  refine ⟨all R C,inferInstance,all_fresh h0 h1 hx hq R hrt hd,fun i K => ⟨readS (.patch (C i)) K,readT (.patch (C i)) K,readR (.patch (C i)) K,?_⟩⟩
  have t0 : ∀ᵐ r ∂(K13.jointInput x q) ⊗ₘ R.pool (.patch (C i)), P1550.Shown N (C i) K (readS (.patch (C i)) K) (readT (.patch (C i)) K) (readR (.patch (C i)) K) r.1 r.2 := by
    filter_upwards [P1815.told_ae h0 h1 hx hq R (.patch (C i)) (hRu _),P599.ae_fst_compProd _ (R.pool (.patch (C i))) (hR (.patch (C i)))] with r a1 a2
    exact shown_of a2.1 a1 K
  have me : Measurable fun e : I → Seeds => e i := measurable_pi_apply i
  rw [← all_eval R C i, Measure.compProd_map me] at t0
  exact ae_of_ae_map (measurable_id.prodMap me).aemeasurable t0

end CriticalFK.P2034
#print axioms CriticalFK.P2034.Gap2_of
