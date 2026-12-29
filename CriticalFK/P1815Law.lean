import CriticalFK.P1815Kernel

/-! P1815, part 10: **the pools of disjoint spots are independent and uniform, given fields, central loop and base** (`draw_law`, `pool_fresh`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815
open P1759 (Spot Base level Apart)
open K13 (Data)

theorem inner_sub (U : Window) (k : ℕ) : (P1759.inner U k : Set ℂ) ⊆ U := fun z hz => by
  by_contra h
  have h1 : Metric.infDist z (U : Set ℂ)ᶜ = 0 := Metric.infDist_zero_of_mem h
  have h2 : 1 / ((k : ℝ) + 1) < Metric.infDist z (U : Set ℂ)ᶜ := hz.2
  rw [h1] at h2
  exact absurd h2 (not_lt.2 (by positivity))

theorem level_sub (a : Spot) (k : ℕ) : (level a k : Set ℂ) ⊆ a.win := by
  cases a with
  | shell c => rw [P1898.level_eq]; exact (image_mono (inner_sub _ k)).trans (P1898.simil_ring c)
  | proto => exact inner_sub _ k
  | patch U => exact inner_sub _ k

theorem lev_grid {I : Type} {p : I → Spot} (h : Apart p) : Grid fun i => lev (p i) where
  meas := fun i k => lev_meas (p i) k
  mono := fun i _ _ hk => lev_mono (p i) hk
  disj := fun _ _ k l hij => disjoint_image_of_injective (OnePoint.coe_injective) ((h hij).mono (level_sub _ k) (level_sub _ l))

/-! ### The law of the ends on the sphere -/

theorem ends_law (b : Base) : Ends pole (len b) (len b (K13.rootCaller (K13.withBase b) true)) ((K13.freshLaw b).map (pts b)) := by
  let e := fun n => (K13.quantum (K13.withBase b) n).embed
  have me : ∀ n, Measurable (e n) := embed_meas b
  let s := fun n => S11.seedLaw (0 : ℂ) (K13.rim (K13.withBase b) n)
  have ip : ∀ n, IsProbabilityMeasure ((s n).map (e n)) := fun n => (Measure.isProbabilityMeasure_map_iff (me n).aemeasurable).2 inferInstance
  refine ⟨fun n => (s n).map (e n),fun n => Measure.infinitePi fun _ : ℕ => (s n).map (e n),(s (K13.rootCaller (K13.withBase b) true)).map (e _),ip,fun n => inferInstance,ip _,?_,
    fun n h => ⟨len_nrm h,?_⟩,fun h => len_nrm h⟩
  · have m1 : ∀ n, Measurable fun l : ℕ → ℂ => fun i => e n (l i) := fun n => measurable_pi_iff.2 fun i => (me n).comp (measurable_pi_apply i)
    have h1 : ∀ n, (S11.callerEndpointLaw (K13.alone (K13.withBase b)).1 0 n).map (Prod.map (e n) fun l i => e n (l i)) = ((s n).map (e n)).prod (Measure.infinitePi fun _ : ℕ => (s n).map (e n)) := fun n => by
      have h2 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => s n) (f := fun _ => e n) fun _ => me n
      rw [← h2, Measure.map_prod_map _ _ (me n) (m1 n)]
      rfl
    have ie : ∀ n, IsProbabilityMeasure (S11.callerEndpointLaw (K13.alone (K13.withBase b)).1 0 n) := fun n => P227.endpointLaw_prob 0 _
    have mp : ∀ n, Measurable (Prod.map (e n) fun (l : ℕ → ℂ) i => e n (l i)) := fun n => (me n).prodMap (m1 n)
    have h3 := Measure.infinitePi_map_pi (μ := fun n => S11.callerEndpointLaw (K13.alone (K13.withBase b)).1 0 n) (f := fun n => Prod.map (e n) fun (l : ℕ → ℂ) i => e n (l i)) mp
    have m2 : Measurable fun (x : ℕ → S11.CallerEndpoints) (n : ℕ) => Prod.map (e n) (fun (l : ℕ → ℂ) i => e n (l i)) (x n) :=
      measurable_pi_iff.2 fun n => (mp n).comp (measurable_pi_apply n)
    simp only [h1] at h3
    rw [← h3]
    have h4 := Measure.map_prod_map (Measure.infinitePi fun n => S11.callerEndpointLaw (K13.alone (K13.withBase b)).1 0 n) ((s (K13.rootCaller (K13.withBase b) true)).map (e (K13.rootCaller (K13.withBase b) true))) m2 measurable_id
    rw [Measure.map_id] at h4
    rw [h4]
    rfl
  · dsimp only; rw [len_nrm h]

/-! ### All seeds -/

section Draw
variable (R : Reader) {I : Type} {p : I → Spot} {b : Base}

theorem slaw_sub (i : I) (k : ℕ) (ν : ℕ → Measure Pl) (νr : Measure Pl) (ω : Pts Pl) (c : User) :
    slaw (A := fun i => lev (p i)) pole (fun i => tb (p i)) (fun i => sb (p i)) ν νr (i,k) ω c = slaw (A := lev) pole tb sb ν νr (p i,k) ω c := by cases c <;> rfl

theorem Reader.cls_src {a : Spot} {j : J₀} {n : ℕ} (h : R.cls a b j = .src n) : ∃ k m, j = .inl (k,m) ∧ R.Act a k m b n := by
  rcases j with ⟨k,m⟩ | ⟨k,m⟩ | k <;> unfold Reader.cls at h <;> dsimp only at h <;> split_ifs at h with h1
  exact ⟨k,m,rfl,by have := P598.least_spec h1; rwa [User.src.inj h] at this⟩
theorem Reader.cls_tgt {a : Spot} {j : J₀} {n : ℕ} (h : R.cls a b j = .tgt n) : ∃ k m, j = .inr (.inl (k,m)) ∧ R.Act a k m b n := by
  rcases j with ⟨k,m⟩ | ⟨k,m⟩ | k <;> unfold Reader.cls at h <;> dsimp only at h <;> split_ifs at h with h1
  exact ⟨k,m,rfl,by have := P598.least_spec h1; rwa [User.tgt.inj h] at this⟩
theorem Reader.cls_root {a : Spot} {j : J₀} (h : R.cls a b j = .root) : ∃ k, j = .inr (.inr k) ∧ len b (R.rt b) (lev a k) ≠ 0 := by
  rcases j with ⟨k,m⟩ | ⟨k,m⟩ | k <;> unfold Reader.cls at h <;> dsimp only at h <;> split_ifs at h with h1
  exact ⟨k,rfl,h1⟩

theorem Reader.uses : Uses (fun i => lev (p i)) (len b) (len b (R.rt b)) (fun q : I × J₀ => (q.1,lv q.2)) fun q => R.cls (p q.1) b q.2 where
  root := fun ⟨i,j⟩ h => by obtain ⟨k,rfl,h1⟩ := R.cls_root h; exact h1
  src := fun ⟨i,j⟩ n h => by obtain ⟨k,m,rfl,h1⟩ := R.cls_src h; exact h1.2.2
  tgt := fun ⟨i,j⟩ n h => by obtain ⟨k,m,rfl,h1⟩ := R.cls_tgt h; exact h1.2.2
  one := fun ⟨i,j⟩ ⟨i',j'⟩ h h0 hp => by
    obtain ⟨rfl,hk⟩ := Prod.mk.inj hp
    dsimp only at h h0 hk
    refine Prod.ext rfl ?_
    cases hc : R.cls (p i) b j with
    | none => exact absurd hc h0
    | root =>
      obtain ⟨k,rfl,-⟩ := R.cls_root hc
      obtain ⟨k',rfl,-⟩ := R.cls_root (h ▸ hc)
      exact congrArg (fun k => (.inr (.inr k) : J₀)) hk
    | src n =>
      obtain ⟨k,m,rfl,h1⟩ := R.cls_src hc
      obtain ⟨k',m',rfl,h2⟩ := R.cls_src (h ▸ hc)
      change k = k' at hk; subst hk
      have : m = m' := h1.2.1.symm.trans h2.2.1
      rw [this]
    | tgt n =>
      obtain ⟨k,m,rfl,h1⟩ := R.cls_tgt hc
      obtain ⟨k',m',rfl,h2⟩ := R.cls_tgt (h ▸ hc)
      change k = k' at hk; subst hk
      have : m = m' := h1.2.1.symm.trans h2.2.1
      rw [this]

variable (hp : Apart p) (hb : R.rt b = K13.rootCaller (K13.withBase b) true)
include hp hb

/-- **All seeds of disjoint spots are independent and uniform**, given the base. -/
theorem draw_law [Countable I] : (K13.freshLaw b).bind (fun s => Measure.infinitePi fun q : I × J₀ => R.seed (p q.1) b (pts b s) q.2) = Measure.infinitePi fun _ : I × J₀ => lam := by
  have mb : Measurable (pts b) := pts_meas.comp measurable_prodMk_left
  have ms : Measurable fun s => Measure.infinitePi fun q : I × J₀ => R.seed (p q.1) b (pts b s) q.2 :=
    P227.measurable_infinitePi (ν := fun (q : I × J₀) s => R.seed (p q.1) b (pts b s) q.2) (fun q => (R.seed_meas (p q.1) q.2).comp (measurable_const.prodMk mb)) fun q _ => inferInstance
  refine Measure.eq_infinitePi _ fun F C hC => ?_
  rw [Measure.bind_apply (.pi F.countable_toSet fun _ _ => hC _) ms.aemeasurable]
  have e : ∀ s, (Measure.infinitePi fun q : I × J₀ => R.seed (p q.1) b (pts b s) q.2) (Set.pi F C) = ∏ q ∈ F, R.seed (p q.1) b (pts b s) q.2 (C q) := fun s =>
    Measure.infinitePi_pi _ fun q _ => hC q
  simp only [e]
  have mP : Measurable fun ω : Pts Pl => ∏ q ∈ F, R.seed (p q.1) b ω q.2 (C q) := Finset.measurable_prod _ fun q _ =>
    (Measure.measurable_coe (hC q)).comp ((R.seed_meas (p q.1) q.2).comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_map mP mb]
  have h := draw_free (lev_grid hp) pole (fun i => tb (p i)) (fun i => sb (p i)) (R.uses (p := p) (b := b)) (W := (K13.freshLaw b).map (pts b)) (by rw [hb]; exact ends_law b) hC F
  rw [← h]
  refine lintegral_congr fun ω => Finset.prod_congr rfl fun q _ => ?_
  rw [slaw_sub]; rfl

/-- The pools of disjoint spots, given the base. -/
theorem pools_all [Countable I] : (K13.freshLaw b).bind (fun s => Measure.infinitePi fun i => R.poolK (p i) (b,s)) = Measure.infinitePi fun _ : I => I01.seedsLaw := by
  let Φ : (I × J₀ → ℝ) → I → I01.Seeds := fun x i => enc₀ fun j => x (i,j)
  have mΦ : Measurable Φ := measurable_pi_iff.2 fun i => enc₀.measurable.comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)
  have h1 : ∀ μ : I → J₀ → Measure ℝ, ∀ [∀ i j, IsProbabilityMeasure (μ i j)], (Measure.infinitePi fun q : I × J₀ => μ q.1 q.2).map Φ = Measure.infinitePi fun i => (Measure.infinitePi (μ i)).map enc₀ := fun μ _ => by
    have h2 := Measure.infinitePi_map_curry μ
    have h3 := Measure.infinitePi_map_pi (μ := fun i => Measure.infinitePi (μ i)) (f := fun _ => enc₀) fun _ => enc₀.measurable
    have m3 : Measurable fun (x : I → J₀ → ℝ) (i : I) => enc₀ (x i) := measurable_pi_iff.2 fun i => enc₀.measurable.comp (measurable_pi_apply i)
    rw [← h3, ← h2, Measure.map_map m3 (MeasurableEquiv.measurable _)]
    rfl
  have mb : Measurable (pts b) := pts_meas.comp measurable_prodMk_left
  have ms : Measurable fun s => Measure.infinitePi fun q : I × J₀ => R.seed (p q.1) b (pts b s) q.2 :=
    P227.measurable_infinitePi (ν := fun (q : I × J₀) s => R.seed (p q.1) b (pts b s) q.2) (fun q => (R.seed_meas (p q.1) q.2).comp (measurable_const.prodMk mb)) fun q _ => inferInstance
  have h := congrArg (Measure.map Φ) (draw_law R hp hb)
  rw [h1 (fun _ _ => lam), enc_law] at h
  rw [← h]
  refine Measure.ext fun A hA => ?_
  have mk : Measurable fun s => Measure.infinitePi fun i => R.poolK (p i) (b,s) :=
    P227.measurable_infinitePi (ν := fun i s => R.poolK (p i) (b,s)) (fun i => (R.poolK (p i)).measurable.comp measurable_prodMk_left) fun i _ => inferInstance
  rw [Measure.bind_apply hA mk.aemeasurable, Measure.map_apply mΦ hA, Measure.bind_apply (mΦ hA) ms.aemeasurable]
  refine lintegral_congr fun s => ?_
  rw [← Measure.map_apply mΦ hA, h1 (fun i j => R.seed (p i) b (pts b s) j)]
  rfl

theorem pools_law [Fintype I] : (K13.freshLaw b).bind (fun s => Measure.pi fun i => R.poolK (p i) (b,s)) = Measure.pi fun _ : I => I01.seedsLaw := by
  have : IsProbabilityMeasure I01.seedsLaw := by unfold I01.seedsLaw; infer_instance
  have h := pools_all R hp hb
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

end Draw

/-- **`fresh`**: given fields, central loop and base the pools are fresh. -/
theorem pool_fresh (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {Ω : Type} [MeasurableSpace Ω] {κ : I01.SurfaceKind} {x : I01.RawSurfaceData Ω} (hx : I01.IsSurface κ x)
    {q : Kernel K13.Input Data} (hq : K13.IsExploration q (I01.inputLaw x)) (R : Reader)
    (hR : ∀ᵐ u ∂(K13.jointInput x q).map K13.frameOf, R.rt u.2 = K13.rootCaller (K13.withBase u.2) true) {I : Type} [Fintype I] {p : I → Spot} (hp : Apart p) :
    ((K13.jointInput x q) ⊗ₘ P1759.piKernel fun i => R.pool (p i)).map (fun r => (K13.frameOf r.1,r.2)) = ((K13.jointInput x q).map K13.frameOf).prod (Measure.pi fun _ => I01.seedsLaw) := by
  have := hq.markov
  have iJ := P1990.joint_prob (q := q) hC h6 hx
  have : IsProbabilityMeasure I01.seedsLaw := by unfold I01.seedsLaw; infer_instance
  obtain ⟨η,iη,h1,h2⟩ := frame_fresh hC h6 hx hq
  have iF : IsProbabilityMeasure (frameLaw x q) := (Measure.isProbabilityMeasure_map_iff K13.frameOf_measurable.aemeasurable).2 iJ
  let K : Kernel (Base × P1990.Ends) (I → I01.Seeds) := P1759.piKernel fun i => R.poolK (p i)
  have e0 : ∀ w, (P1759.piKernel fun i => R.pool (p i)) w = K (partsOf w) := fun w => rfl
  refine Measure.ext fun A hA => ?_
  have m1 : Measurable fun r : P1868.Full × (I → I01.Seeds) => (K13.frameOf r.1,r.2) := (K13.frameOf_measurable.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply m1 hA, Measure.compProd_apply (m1 hA), Measure.prod_apply hA]
  let g : P1759.Frame × P1990.Ends → ℝ≥0∞ := fun v => K (v.1.2,v.2) (Prod.mk v.1 ⁻¹' A)
  have mg : Measurable g := by
    let K' : Kernel (P1759.Frame × P1990.Ends) (I → I01.Seeds) := K.comap (fun v => (v.1.2,v.2)) (by fun_prop)
    have mA : MeasurableSet {v : (P1759.Frame × P1990.Ends) × (I → I01.Seeds) | (v.1.1,v.2) ∈ A} := (measurable_fst.fst.prodMk measurable_snd) hA
    exact Kernel.measurable_kernel_prodMk_left (κ := K') mA
  have mp : Measurable fun r : P1868.Full => (K13.frameOf r,P1990.endsAt r) := K13.frameOf_measurable.prodMk P1990.endsAt_measurable
  have e1 : ∫⁻ w, (P1759.piKernel fun i => R.pool (p i)) w (Prod.mk w ⁻¹' ((fun r : P1868.Full × (I → I01.Seeds) => (K13.frameOf r.1,r.2)) ⁻¹' A)) ∂K13.jointInput x q =
      ∫⁻ w, g (K13.frameOf w,P1990.endsAt w) ∂K13.jointInput x q := lintegral_congr fun w => rfl
  rw [e1, ← lintegral_map mg mp, h2, Measure.lintegral_compProd mg]
  refine lintegral_congr_ae ?_
  filter_upwards [h1,hR] with u hu hu'
  have mk : Measurable fun s => Measure.pi fun i => R.poolK (p i) (u.2,s) := K.measurable.comp measurable_prodMk_left
  rw [hu, ← pools_law R hp hu', Measure.bind_apply (measurable_prodMk_left hA) mk.aemeasurable]
  rfl

end CriticalFK.P1815
#print axioms CriticalFK.P1815.pool_fresh
