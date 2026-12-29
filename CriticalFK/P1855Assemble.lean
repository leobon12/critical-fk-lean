import CriticalFK.P1855Trial

/-! P1855: **`P1761.Explored` from fair coins, dictionary, good set and local loops** (`explored_core`), for one law with its exploration. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open I01 K13 P1832 S10

/-- Given marked sphere, height and J, the directions of J' against J are fair coins. -/
def FairBits (Λ : Measure Input) (q : Kernel Input Data) : Prop :=
  AEMeasurable (fun p : (FieldInput × Data) × Coins => (castOf p.1,bitsOf p)) ((trial Λ q).prod P1759.coins) ∧
  ((trial Λ q).prod P1759.coins).map (fun p => (castOf p.1,bitsOf p)) = ((trial Λ q).map castOf).prod P1759.coins

/-- The dictionary holds almost surely. -/
def Worded (Λ : Measure Input) (q : Kernel Input Data) : Prop :=
  ∀ᵐ p ∂(trial Λ q).prod P1759.coins, Dict (castOf p.1) (bitsOf p) (baseOf p.1)

/-- Both fields near a disk. -/
def nearOf (U : Window) (X : Cast) : S15.LocalPair U :=
  S16.localFields U (inputFields .marks (((fun _ => .inl ()),(X.1,fun _ _ => false)),X.2))

instance base_standard : StandardBorelSpace Base := by
  have h1 := P227.quantum_standard
  have h2 := P206.auxiliary_standardBorel
  have h3 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  infer_instance
instance base_nonempty : Nonempty Base := ⟨(Classical.arbitrary Slice).1⟩
instance side_countable : Countable Side := ⟨fun s => if s = .left then 0 else 1,fun s t h => by cases s <;> cases t <;> simp_all⟩

/-- Equal fields in U show the same loops in U. -/
def LoopsNear (Λ : Measure Input) : Prop := ∀ U : Window, ∃ G : Set Cast, (∀ᵐ s ∂P1761.painted Λ, (s.1.2.1,s.2) ∈ G) ∧
  ∀ X ∈ G, ∀ X1 ∈ G, nearOf U X = nearOf U X1 → SameLocalWalls (onSphere U) (wallsOf X) (wallsOf X1)

theorem nearOf_eq (U : Window) (s : FieldInput) : nearOf U (s.1.2.1,s.2) = S16.localFields U (inputFields .marks s) := by
  unfold nearOf
  exact congrArg (S16.localFields U) (by simp only [inputFields])

theorem nearOf_measurable (U : Window) : Measurable (nearOf U) := by
  have h : Measurable fun X : Cast => ((((fun _ => .inl ()),(X.1,fun _ _ => false)),X.2) : FieldInput) := by fun_prop
  exact (P589.localFields_measurable U).comp (P1761.fields_measurable.comp h)

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data} [IsMarkovKernel (P705.paintedKernel .marks)]

theorem trial_input (hq : IsMarkovKernel q) : (trial Λ q).map (fun r => (r.1.1,r.2)) = Λ ⊗ₘ q := by
  have hm : Measurable fun r : FieldInput × Data => ((r.1.1,r.2) : Input × Data) := by fun_prop
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have m1 : Measurable fun s : FieldInput => ∫⁻ D, F (s.1,D) ∂q s.1 :=
    (hF.lintegral_kernel_prod_right' (κ := q)).comp measurable_fst
  have m0 : Measurable fun r : FieldInput × Data => F (r.1.1,r.2) := hF.comp hm
  rw [lintegral_map hF hm, trial, Measure.lintegral_compProd m0, Measure.lintegral_compProd hF]
  refine (Measure.lintegral_compProd (μ := Λ) (κ := (P705.paintedKernel .marks).comap (fun v : Input => v.2.1.1) (by fun_prop)) m1).trans ?_
  refine lintegral_congr fun v => ?_
  dsimp only
  rw [lintegral_const, measure_univ, mul_one]

theorem trial_ae (hq : IsMarkovKernel q) {P : Input × Data → Prop} (h : ∀ᵐ r ∂(Λ ⊗ₘ q), P r) : ∀ᵐ r ∂trial Λ q, P (r.1.1,r.2) := by
  rw [← trial_input hq] at h
  exact ae_of_ae_map (by fun_prop : Measurable fun r : FieldInput × Data => ((r.1.1,r.2) : Input × Data)).aemeasurable h

omit [IsMarkovKernel (P705.paintedKernel .marks)] in
/-- Almost every ground is full. -/
theorem full_ae (hE : IsExploration q Λ) {S : Set Tour} {g : Sphered × Data → Input} (hS : ∀ᵐ r ∂(Λ ⊗ₘ q), r ∈ S)
    (hg' : ∀ r ∈ S, g (r.1.2.1,r.2) = r.1) : ∀ᵐ r ∂(Λ ⊗ₘ q), Full S g (r.1.2.1,r.2.1.1) := by
  have hq := hE.markov
  have hr : Measurable fun r : Input × Data => ((r.1.2.1,r.2) : Sphered × Data) := by fun_prop
  have hb : Measurable fun r : Input × Data => ((r.1.2.1,r.2.1.1) : Sphered × Base) := by fun_prop
  have hroot : AEMeasurable (fun e : Sphered × Base => rootCaller (withBase e.2) true) ((Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2.1.1)) := by
    refine AEMeasurable.comp_measurable (g := fun d : Base => rootCaller (withBase d) true) ?_ measurable_snd
    have h3 := hE.root
    rw [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
    rwa [Measure.map_map measurable_snd hb]
  have h1 : ∀ᵐ p ∂(Λ ⊗ₘ q).map (fun r => ((r.1.2.1,r.2) : Sphered × Data)), (g p,p.2) ∈ S ∧ (g p).2.1 = p.1 :=
    P192.ae_map_push hr (hS.mono fun r h => by
      have := hg' r h
      dsimp only
      rw [this]; exact ⟨h,rfl⟩)
  rw [hE.fresh] at h1
  have h2 := ae_of_ae_map hb.aemeasurable (Measure.ae_ae_of_ae_bind (freshPair_ae hroot) h1)
  filter_upwards [h2] with r h3
  have hm : Measurable fun s : Fresh => ((r.1.2.1,((r.2.1.1,s.1),s.2)) : Sphered × Data) := by fun_prop
  exact ae_of_ae_map hm.aemeasurable h3

/-- **Given the cast the input is drawn by `inputK`.** -/
theorem trial_draw (hE : IsExploration q Λ) {N : Base → ℕ} (hN : Measurable N) (hN' : ∀ᵐ r ∂(Λ ⊗ₘ q), N r.2.1.1 = rootCaller (withBase r.2.1.1) true)
    {g : Sphered × Data → Input} (hg : Measurable g) (hS : ∀ᵐ r ∂(Λ ⊗ₘ q), g (r.1.2.1,r.2) = r.1)
    {R : (FieldInput × Data) × Coins → (Cast × Coins) × Base} (hR : Measurable R)
    (hRe : ∀ᵐ p ∂(trial Λ q).prod P1759.coins, R p = ((castOf p.1,bitsOf p),baseOf p.1)) (T : Kernel (Cast × Coins) Base) [IsMarkovKernel T]
    (eρ : ((trial Λ q).prod P1759.coins).map R = (((trial Λ q).map castOf).prod P1759.coins) ⊗ₘ T) :
    (P1761.painted Λ).map (fun s : FieldInput => (((s.1.2.1,s.2),s.1) : Cast × Input)) = ((trial Λ q).map castOf) ⊗ₘ inputK T hN g := by
  have hq := hE.markov
  have iμ : IsProbabilityMeasure (trial Λ q) := trial_prob hq
  let μ := trial Λ q
  let ν : Measure Cast := μ.map castOf
  let ρ := (μ.prod P1759.coins).map R
  have eρ : ρ = (ν.prod P1759.coins) ⊗ₘ T := eρ
  have iν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff castOf_measurable.aemeasurable).2 iμ
  let ψ : FieldInput → Cast × Input := fun s => ((s.1.2.1,s.2),s.1)
  have hψ : Measurable ψ := by fun_prop
  have iK := inputK_markov T hN hg
  change (P1761.painted Λ).map ψ = ν ⊗ₘ inputK T hN g
  ext C hC
  have mr : Measurable fun x : (Cast × Base) × Fresh => (x.1.1,(tourAt g (x.1.1.1,x.1.2) x.2).1) :=
    measurable_fst.fst.prodMk (hg.comp (by fun_prop : Measurable fun x : (Cast × Base) × Fresh => (x.1.1.1,((x.1.2,x.2.1),x.2.2))))
  let H : Cast × Base → ℝ≥0∞ := fun x => freshK hN x.2 {s | (x.1,(tourAt g (x.1.1,x.2) s).1) ∈ C}
  have hH : Measurable H := Kernel.measurable_kernel_prodMk_left (κ := (freshK hN).comap (Prod.snd : Cast × Base → Base) measurable_snd) (mr hC)
  have h1 : (ν ⊗ₘ inputK T hN g) C = ∫⁻ p, H (p.1.1,p.2) ∂ρ := by
    have m1 : Measurable fun p : (Cast × Coins) × Base => H (p.1.1,p.2) := hH.comp (by fun_prop)
    rw [eρ, Measure.lintegral_compProd m1, lintegral_prod _ (m1.lintegral_kernel_prod_right' (κ := T)).aemeasurable, Measure.compProd_apply hC]
    refine lintegral_congr fun X => ?_
    rw [inputK_apply T hN hg X (measurable_prodMk_left hC)]
    rfl
  have h2 : ∫⁻ p, H (p.1.1,p.2) ∂ρ = ∫⁻ r, H (castOf r,baseOf r) ∂μ := by
    have m1 : Measurable fun p : (Cast × Coins) × Base => H (p.1.1,p.2) := hH.comp (by fun_prop)
    have m2 : Measurable fun r : FieldInput × Data => H (castOf r,baseOf r) := hH.comp (castOf_measurable.prodMk baseOf_measurable)
    rw [lintegral_map m1 hR]
    refine (lintegral_congr_ae (g := fun p => H (castOf p.1,baseOf p.1)) (hRe.mono fun p hp => by dsimp only; rw [hp])).trans ?_
    have m5 : Measurable fun p : (FieldInput × Data) × Coins => H (castOf p.1,baseOf p.1) := m2.comp measurable_fst
    rw [lintegral_prod _ m5.aemeasurable]
    refine lintegral_congr fun r => ?_
    dsimp only
    rw [lintegral_const, measure_univ, mul_one]
  have mI : Measurable (C.indicator (1 : Cast × Input → ℝ≥0∞)) := measurable_one.indicator hC
  have m3 : Measurable fun p : Cast × Data => C.indicator (1 : Cast × Input → ℝ≥0∞) (p.1,g (p.1.1,p.2)) :=
    mI.comp (measurable_fst.prodMk (hg.comp (by fun_prop)))
  have h3 := trial_fresh hE hN hN' m3
  have h4 : ∀ r : FieldInput × Data, ∫⁻ s, C.indicator (1 : Cast × Input → ℝ≥0∞) (castOf r,g ((castOf r).1,((baseOf r,s.1),s.2))) ∂freshK hN (baseOf r) =
      H (castOf r,baseOf r) := fun r => by
    have hm : MeasurableSet {s : Fresh | (castOf r,(tourAt g ((castOf r).1,baseOf r) s).1) ∈ C} := (mr.comp (measurable_prodMk_left (x := (castOf r,baseOf r)))) hC
    exact lintegral_indicator_one hm
  rw [h1, h2, ← lintegral_congr h4, ← h3, Measure.map_apply hψ hC]
  have h5 : ∀ᵐ r ∂μ, C.indicator (1 : Cast × Input → ℝ≥0∞) (castOf r,g ((castOf r).1,r.2)) = (ψ ⁻¹' C).indicator 1 r.1 :=
    (trial_ae hq (P := fun r => g (r.1.2.1,r.2) = r.1) hS).mono fun r hr => by
      have : g ((castOf r).1,r.2) = r.1.1 := hr
      rw [this]; rfl
  have m4 : Measurable fun r : FieldInput × Data => (ψ ⁻¹' C).indicator (1 : FieldInput → ℝ≥0∞) r.1 := (measurable_one.indicator (hψ hC)).comp measurable_fst
  rw [lintegral_congr_ae h5]
  refine Eq.trans ?_ (Measure.lintegral_compProd (μ := P1761.painted Λ) (κ := q.comap Prod.fst measurable_fst) m4).symm
  simp only [lintegral_const, measure_univ, mul_one]
  exact (lintegral_indicator_one (hψ hC)).symm

theorem explored_core (hE : IsExploration q Λ) {S : Set Tour} (hG : GoodSet S) (hS : ∀ᵐ r ∂(Λ ⊗ₘ q), r ∈ S) (hF : FairBits Λ q) (hD : Worded Λ q)
    (hL : LoopsNear Λ) : P1761.Explored Λ := by
  have hq := hE.markov
  have iμ : IsProbabilityMeasure (trial Λ q) := trial_prob hq
  obtain ⟨S,g,-,hG,hS,hg,hg'⟩ := exists_reader hG hS
  obtain ⟨N,hN,hN'⟩ := exists_root hE
  let μ := trial Λ q
  let ν : Measure Cast := μ.map castOf
  have iν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff castOf_measurable.aemeasurable).2 iμ
  obtain ⟨hF1,hF2⟩ := hF
  let R : (FieldInput × Data) × Coins → (Cast × Coins) × Base := fun p => (hF1.mk _ p,baseOf p.1)
  have hR : Measurable R := hF1.measurable_mk.prodMk (baseOf_measurable.comp measurable_fst)
  have hRe : ∀ᵐ p ∂μ.prod P1759.coins, R p = ((castOf p.1,bitsOf p),baseOf p.1) := hF1.ae_eq_mk.mono fun p hp => Prod.ext hp.symm rfl
  let ρ := (μ.prod P1759.coins).map R
  have iρ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  let T : Kernel (Cast × Coins) Base := ρ.condKernel
  have eρ : ρ = (ν.prod P1759.coins) ⊗ₘ T := by
    have h1 : ρ.fst = ν.prod P1759.coins := by
      rw [Measure.fst, Measure.map_map measurable_fst hR, ← hF2]
      exact Measure.map_congr hF1.ae_eq_mk.symm
    rw [← h1]; exact (ρ.disintegrate ρ.condKernel).symm
  -- good casts
  have g1 : ∀ᵐ p ∂ρ, Dict p.1.1 p.1.2 p.2 ∧ Full S g (p.1.1.1,p.2) ∧ N p.2 = rootCaller (withBase p.2) true := by
    refine P192.ae_map_push hR ?_
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := P1759.coins)).ae (trial_ae hq ((full_ae hE hS hg').and hN'))
    filter_upwards [hRe, hD, h2] with p e a b
    rw [e]; exact ⟨a,b⟩
  have gC : ∀ᵐ X ∂ν, GoodCast T (N := N) g S X := by
    rw [eρ] at g1
    exact Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_compProd g1)
  -- the law of cast and input
  let ψ : FieldInput → Cast × Input := fun s => ((s.1.2.1,s.2),s.1)
  have hψ : Measurable ψ := by fun_prop
  have iK := inputK_markov T hN hg
  have law : (P1761.painted Λ).map ψ = ν ⊗ₘ inputK T hN g := trial_draw hE hN hN' hg (hS.mono hg') hR hRe T eρ
  intro z U
  obtain ⟨G,hG1,hG2⟩ := hL U
  have eν : ν = (P1761.painted Λ).map fun s => (s.1.2.1,s.2) := by
    have := congrArg (Measure.map Prod.fst) law
    rw [Measure.map_map measurable_fst hψ, ← Measure.fst, Measure.fst_compProd] at this
    exact this.symm
  have gG : ∀ᵐ X ∂ν, X ∈ G := by rw [eν]; exact P192.ae_map_push (by fun_prop) hG1
  have gA := gC.and gG
  have iL : StandardBorelSpace (S15.LocalPair U) := P589.localPair_standardBorel U
  obtain ⟨κ,hκ,h⟩ := kernel_of_exchange (inputK T hN g) (D := DiskSet z U) (P1761.disk_meas z U) (cd := codeAt) code_measurable (out := outAt z U) (out_measurable z U)
    (ins := P1761.inside) P1761.inside_measurable (nearOf_measurable U) (P1761.near_measurable U) (G := {X | GoodCast T (N := N) g S X ∧ X ∈ G}) gA
    (fun X hX a => by
      have hm : MeasurableSet {v : Input | v.2.1 = X.1} := measurableSet_eq_fun (by fun_prop) measurable_const
      have h0 : inputK T hN g X {v : Input | v.2.1 = X.1}ᶜ = 0 := by
        rw [inputK_apply T hN hg X hm.compl]
        refine (lintegral_congr_ae (hX.1.mono fun e he => ?_)).trans lintegral_zero
        refine (lintegral_congr_ae (he.mono fun d ⟨hd,hf,hn⟩ => ?_)).trans lintegral_zero
        change freshAt (d,N d) _ = 0
        rw [hn, ← fresh_eq]
        exact measure_eq_zero_iff_ae_notMem.2 (hf.mono fun s hs h => h hs.2)
      refine (measure_eq_zero_iff_ae_notMem.1 h0).mono fun v hv => ?_
      have hv' : v.2.1 = X.1 := not_not.1 hv
      refine Prod.ext ?_ rfl
      change S16.localFields U (inputFields .marks (v,X.2)) = nearOf U X
      rw [← nearOf_eq]; dsimp only; rw [hv'])
    (fun X hX X1 hX1 hm a a' c P R hP hR => exchange hN hg hG hX.1 hX1.1 ⟨congrArg Prod.fst hm,hG2 X hX.2 X1 hX1.2 hm⟩ z a a' c hP hR)
    (fun X hX a => by
      let Cs : Set P1761.Code := ⋃ (m : ℕ) (t : Side), {c | ∃ Q, Side0 X Q m t ∧ P1761.codeOf (closure Q) = c}
      have hCs : Cs.Countable := by
        refine countable_iUnion fun m => ?_
        refine countable_iUnion fun t => Subsingleton.countable ?_
        rintro _ ⟨Q,⟨W,a1,a2,-⟩,rfl⟩ _ ⟨Q',⟨V,b1,b2,-⟩,rfl⟩
        obtain rfl : W = V := Option.some.inj (a1.symm.trans b1)
        rw [← a2, ← b2]
      refine ⟨Cs,hCs,by_contra fun h => ?_⟩
      obtain ⟨Q,m,t,h1,h2,-⟩ := places_of hN hg hG hX.1 (E := Csᶜ) hCs.measurableSet.compl h
      exact h2 (mem_iUnion₂.2 ⟨m,t,Q,h1,rfl⟩))
  refine ⟨κ,hκ,fun a => ?_⟩
  have h := h a
  have hDa : MeasurableSet {r : Cast × Input | r.2 ∈ DiskSet z U a} := measurable_snd (P1761.disk_meas z U a)
  have e1 : (ν ⊗ₘ inputK T hN g).restrict {r | r.2 ∈ DiskSet z U a} = ((P1761.painted Λ).restrict {s | P1761.DiskAt z U s.1 a}).map ψ := by
    rw [← law, Measure.restrict_map hψ hDa]; rfl
  have mp : Measurable fun r : Cast × Input => (outAt z U a r,P1761.inside a r.2) := (out_measurable z U a).prodMk ((P1761.inside_measurable a).comp measurable_snd)
  rw [e1, Measure.map_map mp hψ, Measure.map_map (out_measurable z U a) hψ] at h
  exact h

end CriticalFK.P1855
#print axioms CriticalFK.P1855.explored_core
