import CriticalFK.P1855Coin

/-! P1855: `exchange`, the identity which `kernel_of_exchange` asks for. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open I01 K13 P1832 S10

abbrev DiskSet (z : ℂ) (U : Window) (a : S12.Address) : Set Input := {v | P1761.DiskAt z U v a}
abbrev codeAt (a : S12.Address) (v : Input) : P1761.Code := P1586.coreCode v a
abbrev outAt (z : ℂ) (U : Window) (a : S12.Address) (r : Cast × Input) : P1761.Outer := P1761.outer z U a (r.2,r.1.2)

theorem code_measurable (a : S12.Address) : Measurable (codeAt a) := (measurable_pi_apply a).comp P1586.coreCode_measurable
theorem out_measurable (z : ℂ) (U : Window) (a : S12.Address) : Measurable (outAt z U a) :=
  (P1761.outer_measurable z U a).comp (measurable_snd.prodMk measurable_fst.snd)

theorem bit_measurable (z : ℂ) (U : Window) (a : S12.Address) (c : P1761.Code) {P : Set P1761.Outer} {R : Set P1586.Content} (hP : MeasurableSet P)
    (hR : MeasurableSet R) (X : Cast) : MeasurableSet (Bit (DiskSet z U) codeAt (outAt z U) P1761.inside a c P R X) :=
  (P1761.disk_meas z U a).inter ((measurableSet_eq_fun (code_measurable a) measurable_const).inter
    ((((out_measurable z U a).comp measurable_prodMk_left) hP).inter ((P1761.inside_measurable a) hR)))

theorem NearSame.sym {U : Window} {X X1 : Cast} (h : NearSame U X X1) : NearSame U X1 X := ⟨h.field.symm,P220.sameLocalWalls_symm h.loops⟩

theorem coin_right {X X1 : Cast} {Q : Set Sph} {m m1 : ℕ} {t t1 : Side} (hX : Rooted (wallsOf X) (centre X.1)) (hX1 : Rooted (wallsOf X1) (centre X1.1))
    (hQ : Side0 X Q m t) (hQ1 : Side0 X1 Q m1 t1) : ∀ i k k', CoinR X X1 Q i k → CoinR X X1 Q i k' → k = k' := fun i k k' h h' =>
  coin_left hX hX1 hQ hQ1 k k' i (coin_swap h) (coin_swap h')

variable {T : Kernel (Cast × Coins) Base} [IsMarkovKernel T] {N : Base → ℕ} (hN : Measurable N) {g : Sphered × Data → Input} {S : Set Tour}

theorem ev_eq (z : ℂ) (U : Window) (a : S12.Address) (Q : Set Sph) (P : Set P1761.Outer) (R : Set P1586.Content) (X : Cast) (d : Base) :
    {s | (tourAt g (X.1,d) s).1 ∈ Bit (DiskSet z U) codeAt (outAt z U) P1761.inside a (P1761.codeOf (closure Q)) P R X} =
      Ev g z U a Q P R X.2 (X.1,d) := by
  ext s; exact and_assoc.symm

/-- The exchange for four fixed bases. -/
theorem swap_bases (hg : Measurable g) (hS : GoodSet S) {X X1 : Cast} {U : Window} (hNr : NearSame U X X1) {Q : Set Sph} {m m1 : ℕ} {t t1 : Side}
    (hQ : Side0 X Q m t) (hQ1 : Side0 X1 Q m1 t1) (hU : closure Q ⊆ onSphere U) (hb : ¬rootSide X.1 true ⊆ Q) (hb1 : ¬rootSide X1.1 true ⊆ Q)
    {e f e1 f1 : Coins} (hc : ∀ i k, CoinR X X1 Q i k → Sum.elim f f1 i = Sum.elim e e1 k) {d d' d1 d1' : Base}
    (h : Dict X e d ∧ Full S g (X.1,d) ∧ N d = rootCaller (withBase d) true) (h' : Dict X f d' ∧ Full S g (X.1,d') ∧ N d' = rootCaller (withBase d') true)
    (k : Dict X1 e1 d1 ∧ Full S g (X1.1,d1) ∧ N d1 = rootCaller (withBase d1) true)
    (k' : Dict X1 f1 d1' ∧ Full S g (X1.1,d1') ∧ N d1' = rootCaller (withBase d1') true)
    (z : ℂ) (a a' : S12.Address) {P : Set P1761.Outer} {R : Set P1586.Content} (hP : MeasurableSet P) (hR : MeasurableSet R) :
    let B := fun (Y : Cast) a P R (d : Base) => freshK hN d
      {s | (tourAt g (Y.1,d) s).1 ∈ Bit (DiskSet z U) codeAt (outAt z U) P1761.inside a (P1761.codeOf (closure Q)) P R Y}
    B X a P R d' * B X1 a' univ univ d1' = B X a P univ d * B X1 a' univ R d1 := by
  intro B
  have hB : ∀ (Y : Cast) a P R (d : Base), N d = rootCaller (withBase d) true → B Y a P R d = freshLaw d (Ev g z U a Q P R Y.2 (Y.1,d)) := fun Y a P R d hd => by
    change freshAt (d,N d) _ = _
    rw [hd, ← fresh_eq, ev_eq]
  have hM : ∀ (Y : Cast) a {P} {R} (d : Base), MeasurableSet P → MeasurableSet R → MeasurableSet (Ev g z U a Q P R Y.2 (Y.1,d)) := fun Y a P R d hP hR => by
    rw [← ev_eq]
    have : Measurable fun s : Fresh => (tourAt g (Y.1,d) s).1 := hg.comp (measurable_const.prodMk ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    exact this (bit_measurable z U a _ hP hR Y)
  rw [hB _ _ _ _ _ h.2.2, hB _ _ _ _ _ h'.2.2, hB _ _ _ _ _ k.2.2, hB _ _ _ _ _ k'.2.2]
  refine swap_ends hS h.2.1 k.2.1 h'.2.1 k'.2.1 rfl rfl (hQ.regular h.1.rooted) (outLike h.1 h'.1 hQ (fun n hn => hc (.inl n) (.inl n) ⟨rfl,hn⟩) hb)
    (outLike k.1 k'.1 hQ1 (fun n hn => hc (.inr n) (.inr n) ⟨rfl,hn⟩) hb1)
    (inLike h'.1 k.1 hNr hQ hQ1 hU fun n n1 s R a b c => hc (.inl n) (.inr n1) ⟨s,R,a,b,c⟩)
    (inLike k'.1 h.1 hNr.sym hQ1 hQ hU fun n n1 s R a b c => hc (.inr n) (.inl n1) ⟨s,R,a,b,c⟩)
    z U a a' P R X.2 X1.2 (hM X a d' hP hR) (hM X1 a' d1' .univ .univ) (hM X a d hP .univ) (hM X1 a' d1 .univ hR)

/-- **Exchange of the insides of two casts which agree in U.** -/
theorem exchange (hg : Measurable g) (hS : GoodSet S) {X X1 : Cast} {U : Window} (hX : GoodCast T (N := N) g S X) (hX1 : GoodCast T (N := N) g S X1)
    (hNr : NearSame U X X1) (z : ℂ) (a a' : S12.Address) (c : P1761.Code) {P : Set P1761.Outer} {R : Set P1586.Content}
    (hP : MeasurableSet P) (hR : MeasurableSet R) :
    let B := fun (Y : Cast) a P R => inputK T hN g Y (Bit (DiskSet z U) codeAt (outAt z U) P1761.inside a c P R Y)
    B X a P R * B X1 a' univ univ = B X a P univ * B X1 a' univ R := by
  intro B
  have mono : ∀ (Y : Cast) a P R, B Y a P R ≤ inputK T hN g Y {v | P1761.DiskAt z U v a ∧ P1586.coreCode v a = c} := fun Y a P R =>
    measure_mono fun v hv => ⟨hv.1,hv.2.1⟩
  by_cases z1 : inputK T hN g X {v | P1761.DiskAt z U v a ∧ P1586.coreCode v a = c} = 0
  · rw [le_zero_iff.1 ((mono X a P R).trans_eq z1), le_zero_iff.1 ((mono X a P univ).trans_eq z1), zero_mul, zero_mul]
  by_cases z2 : inputK T hN g X1 {v | P1761.DiskAt z U v a' ∧ P1586.coreCode v a' = c} = 0
  · rw [le_zero_iff.1 ((mono X1 a' univ univ).trans_eq z2), le_zero_iff.1 ((mono X1 a' univ R).trans_eq z2), mul_zero, mul_zero]
  obtain ⟨Q,m,t,hQ,rfl,hU,hb⟩ := place_of hN hg hS hX z1
  obtain ⟨Q1,m1,t1,hQ1,hc1,hU1,hb1⟩ := place_of hN hg hS hX1 z2
  have rX : Rooted (wallsOf X) (centre X.1) := by
    obtain ⟨e,he⟩ := hX.exists; obtain ⟨d,hd⟩ := he.exists; exact hd.1.rooted
  have rX1 : Rooted (wallsOf X1) (centre X1.1) := by
    obtain ⟨e,he⟩ := hX1.exists; obtain ⟨d,hd⟩ := he.exists; exact hd.1.rooted
  obtain rfl : Q = Q1 := by
    rw [← hQ.regular rX, ← hQ1.regular rX1, code_inj isClosed_closure isClosed_closure hc1]
  let μ2 : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
  obtain ⟨Ω,_,μ,E,F,hμ,mE,mF,lE,lF,hG⟩ := couple (E := Bool) (A := ℕ) (B := ℕ) (C := ℕ) (D := ℕ) (fun _ => μ2) (fun _ => μ2) (CoinR X X1 Q) (fun _ _ x y => x = y)
    (coin_left rX rX1 hQ hQ1) (coin_right rX rX1 hQ hQ1) fun _ _ _ => ⟨id,measurable_id,Measure.map_id,ae_of_all _ fun _ => rfl⟩
  have pair : ∀ {W : Ω → ℕ ⊕ ℕ → Bool}, Measurable W → μ.map (fun ω => ((fun a => W ω (.inl a)),(fun b => W ω (.inr b)))) = P1759.coins.prod P1759.coins →
      μ.map (fun ω a => W ω (.inl a)) = P1759.coins ∧ μ.map (fun ω a => W ω (.inr a)) = P1759.coins ∧
      ∀ {u v : Coins → ℝ≥0∞}, Measurable u → Measurable v → ∫⁻ ω, u (fun a => W ω (.inl a)) * v (fun a => W ω (.inr a)) ∂μ =
        (∫⁻ e, u e ∂P1759.coins) * ∫⁻ e, v e ∂P1759.coins := by
    intro W hW h
    have w1 : Measurable fun ω => fun a => W ω (.inl a) := measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp hW
    have w2 : Measurable fun ω => fun a => W ω (.inr a) := measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp hW
    refine ⟨?_,?_,fun {u v} hu hv => ?_⟩
    · have := congrArg (Measure.map Prod.fst) h
      rw [Measure.map_map measurable_fst (w1.prodMk w2), ← Measure.fst, Measure.fst_prod] at this
      exact this
    · have := congrArg (Measure.map Prod.snd) h
      rw [Measure.map_map measurable_snd (w1.prodMk w2), ← Measure.snd, Measure.snd_prod] at this
      exact this
    · rw [← lintegral_prod_mul hu.aemeasurable hv.aemeasurable, ← h]
      have hm : Measurable fun z : Coins × Coins => u z.1 * v z.2 := (hu.comp measurable_fst).mul (hv.comp measurable_snd)
      exact (lintegral_map hm (w1.prodMk w2)).symm
  obtain ⟨e1,e2,e3⟩ := pair mE lE
  obtain ⟨f1,f2,f3⟩ := pair mF lF
  have mm : ∀ (W : Ω → ℕ ⊕ ℕ → Bool), Measurable W → Measurable (fun ω a => W ω (.inl a) : Ω → Coins) ∧ Measurable (fun ω a => W ω (.inr a) : Ω → Coins) := fun W hW =>
    ⟨measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp hW,measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp hW⟩
  let b := fun (Y : Cast) a P R (d : Base) => freshK hN d
    {s | (tourAt g (Y.1,d) s).1 ∈ Bit (DiskSet z U) codeAt (outAt z U) P1761.inside a (P1761.codeOf (closure Q)) P R Y}
  have mb : ∀ (Y : Cast) a {P} {R}, MeasurableSet P → MeasurableSet R → Measurable (b Y a P R) := fun Y a P R hP hR => by
    have hr : Measurable fun q : Base × Fresh => (tourAt g (Y.1,q.1) q.2).1 :=
      hg.comp (measurable_const.prodMk ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))
    exact Kernel.measurable_kernel_prodMk_left (κ := freshK hN) (hr (bit_measurable z U a _ hP hR Y))
  let α := fun (Y : Cast) a P R (e : Coins) => ∫⁻ d, b Y a P R d ∂T (Y,e)
  have mα : ∀ (Y : Cast) a {P} {R}, MeasurableSet P → MeasurableSet R → Measurable (α Y a P R) := fun Y a P R hP hR =>
    ((mb Y a hP hR).lintegral_kernel (κ := T)).comp measurable_prodMk_left
  have hBα : ∀ (Y : Cast) a {P} {R}, MeasurableSet P → MeasurableSet R → B Y a P R = ∫⁻ e, α Y a P R e ∂P1759.coins := fun Y a P R hP hR =>
    inputK_apply T hN hg Y (bit_measurable z U a _ hP hR Y)
  rw [hBα X a hP hR, hBα X1 a' .univ .univ, hBα X a hP .univ, hBα X1 a' .univ hR, ← f3 (mα X a hP hR) (mα X1 a' .univ .univ),
    ← e3 (mα X a hP .univ) (mα X1 a' .univ hR)]
  have q1 := ae_of_ae_map (mm E mE).1.aemeasurable (by rw [e1]; exact hX)
  have q2 := ae_of_ae_map (mm E mE).2.aemeasurable (by rw [e2]; exact hX1)
  have q3 := ae_of_ae_map (mm F mF).1.aemeasurable (by rw [f1]; exact hX)
  have q4 := ae_of_ae_map (mm F mF).2.aemeasurable (by rw [f2]; exact hX1)
  refine lintegral_congr_ae ?_
  filter_upwards [q1, q2, q3, q4, hG] with ω r1 r2 r3 r4 hω
  refine four_draws (mb X a hP hR) (mb X1 a' .univ .univ) (mb X a hP .univ) (mb X1 a' .univ hR) ?_
  filter_upwards [r3] with d' hd'
  filter_upwards [r4] with d1' hd1'
  filter_upwards [r1] with d hd
  filter_upwards [r2] with d1 hd1
  refine swap_bases hN hg hS hNr hQ hQ1 hU hb hb1 (fun i k h => ?_) hd hd' hd1 hd1' z a a' hP hR
  have := hω i k h
  rcases i with i | i <;> rcases k with k | k <;> exact this

end CriticalFK.P1855
#print axioms CriticalFK.P1855.exchange
