import CriticalFK.P1767Swap
import CriticalFK.P1855Exchange

/-! P1767: **exchange of the turned contents for two casts which agree in U** (`exchangeT`): `P1855.exchange` with the readings of `P1767Swap`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1767
open I01 K13 P1832 S10 P1855 P1586

/-- The disk at a has the place Q and the direction b, and its turned content is in R. -/
def BitT (K : Set ℂ) (U : Window) (Q : Set Sph) (a : S12.Address) (b : Bool) (R : Set Content) : Set Input := {v | AtK K U a Q b v ∧ coreT a v ∈ R}

theorem bitT_measurable {K : Set ℂ} (hK : IsCompact K) (U : Window) (Q : Set Sph) (a : S12.Address) (b : Bool) {R : Set Content} (hR : MeasurableSet R) :
    MeasurableSet (BitT K U Q a b R) := by
  have h1 : MeasurableSet {v : Input | coreCode v a = P1761.codeOf (closure Q)} := measurableSet_eq_fun (code_measurable a) measurable_const
  have h2 : MeasurableSet {v : Input | upAt a v = b} := measurableSet_eq_fun (upAt_measurable a) measurable_const
  exact ((disk_measurable hK U a).inter (h1.inter h2)).inter (coreT_measurable a hR)

variable {T : Kernel (Cast × Coins) Base} [IsMarkovKernel T] {N : Base → ℕ} (hN : Measurable N) {g : Sphered × Data → Input} {S : Set Tour}

/-- The exchange for four fixed bases. -/
theorem swap_basesT (hg : Measurable g) (hS : GoodSet S) {X X1 : Cast} {U : Window} (hNr : NearSame U X X1) {Q : Set Sph} {m m1 : ℕ} {t t1 : Side}
    (hQ : Side0 X Q m t) (hQ1 : Side0 X1 Q m1 t1) (hU : closure Q ⊆ onSphere U) (hb : ¬rootSide X.1 true ⊆ Q) (hb1 : ¬rootSide X1.1 true ⊆ Q)
    {e f e1 f1 : Coins} (hc : ∀ i k, CoinR X X1 Q i k → Sum.elim f f1 i = Sum.elim e e1 k) {d d' d1 d1' : Base}
    (h : Dict X e d ∧ Full S g (X.1,d) ∧ N d = rootCaller (withBase d) true) (h' : Dict X f d' ∧ Full S g (X.1,d') ∧ N d' = rootCaller (withBase d') true)
    (k : Dict X1 e1 d1 ∧ Full S g (X1.1,d1) ∧ N d1 = rootCaller (withBase d1) true)
    (k' : Dict X1 f1 d1' ∧ Full S g (X1.1,d1') ∧ N d1' = rootCaller (withBase d1') true)
    {K : Set ℂ} (hK : IsCompact K) (a a' : S12.Address) (b b' : Bool) {R : Set P1586.Content} (hR : MeasurableSet R) :
    let B := fun (Y : Cast) a b R (d : Base) => freshK hN d {s | (tourAt g (Y.1,d) s).1 ∈ BitT K U Q a b R}
    B X a b R d' * B X1 a' b' univ d1' = B X a b univ d * B X1 a' b' R d1 := by
  intro B
  have hB : ∀ (Y : Cast) a b R (d : Base), N d = rootCaller (withBase d) true → B Y a b R d = freshLaw d (EvT g K U a Q b R (Y.1,d)) := fun Y a b R d hd => by
    change freshAt (d,N d) _ = _
    rw [hd, ← fresh_eq]; rfl
  have hM : ∀ (Y : Cast) a b {R} (d : Base), MeasurableSet R → MeasurableSet (EvT g K U a Q b R (Y.1,d)) := fun Y a b R d hR => by
    have : Measurable fun s : Fresh => (tourAt g (Y.1,d) s).1 := hg.comp (measurable_const.prodMk ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    exact this (bitT_measurable hK U Q a b hR)
  rw [hB _ _ _ _ _ h.2.2, hB _ _ _ _ _ h'.2.2, hB _ _ _ _ _ k.2.2, hB _ _ _ _ _ k'.2.2]
  exact swap_turned hS h.2.1 k.2.1 h'.2.1 k'.2.1 (hQ.regular h.1.rooted) (outLike h.1 h'.1 hQ (fun n hn => hc (.inl n) (.inl n) ⟨rfl,hn⟩) hb)
    (outLike k.1 k'.1 hQ1 (fun n hn => hc (.inr n) (.inr n) ⟨rfl,hn⟩) hb1)
    (inLike h'.1 k.1 hNr hQ hQ1 hU fun n n1 s R a b c => hc (.inl n) (.inr n1) ⟨s,R,a,b,c⟩)
    (inLike k'.1 h.1 hNr.sym hQ1 hQ hU fun n n1 s R a b c => hc (.inr n) (.inl n1) ⟨s,R,a,b,c⟩)
    K U a a' b b' R (hM X a b d' hR) (hM X1 a' b' d1' .univ) (hM X a b d .univ) (hM X1 a' b' d1 hR)

/-- **Exchange of the turned contents of two casts which agree in U.** -/
theorem exchangeT (hg : Measurable g) (hS : GoodSet S) {X X1 : Cast} {U : Window} (hX : GoodCast T (N := N) g S X) (hX1 : GoodCast T (N := N) g S X1)
    (hNr : NearSame U X X1) {Q : Set Sph} {m m1 : ℕ} {t t1 : Side} (hQ : Side0 X Q m t) (hQ1 : Side0 X1 Q m1 t1) (hU : closure Q ⊆ onSphere U)
    (hb : ¬rootSide X.1 true ⊆ Q) (hb1 : ¬rootSide X1.1 true ⊆ Q) {K : Set ℂ} (hK : IsCompact K) (a a' : S12.Address) (β β' : Bool)
    {R : Set P1586.Content} (hR : MeasurableSet R) :
    let B := fun (Y : Cast) a β R => inputK T hN g Y (BitT K U Q a β R)
    B X a β R * B X1 a' β' univ = B X a β univ * B X1 a' β' R := by
  intro B
  have rX : Rooted (wallsOf X) (centre X.1) := by
    obtain ⟨e,he⟩ := hX.exists; obtain ⟨d,hd⟩ := he.exists; exact hd.1.rooted
  have rX1 : Rooted (wallsOf X1) (centre X1.1) := by
    obtain ⟨e,he⟩ := hX1.exists; obtain ⟨d,hd⟩ := he.exists; exact hd.1.rooted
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
  let b := fun (Y : Cast) a β R (d : Base) => freshK hN d {s | (tourAt g (Y.1,d) s).1 ∈ BitT K U Q a β R}
  have mb : ∀ (Y : Cast) a β {R}, MeasurableSet R → Measurable (b Y a β R) := fun Y a β R hR => by
    have hr : Measurable fun q : Base × Fresh => (tourAt g (Y.1,q.1) q.2).1 :=
      hg.comp (measurable_const.prodMk ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))
    exact Kernel.measurable_kernel_prodMk_left (κ := freshK hN) (hr (bitT_measurable hK U Q a β hR))
  let α := fun (Y : Cast) a β R (e : Coins) => ∫⁻ d, b Y a β R d ∂T (Y,e)
  have mα : ∀ (Y : Cast) a β {R}, MeasurableSet R → Measurable (α Y a β R) := fun Y a β R hR =>
    ((mb Y a β hR).lintegral_kernel (κ := T)).comp measurable_prodMk_left
  have hBα : ∀ (Y : Cast) a β {R}, MeasurableSet R → B Y a β R = ∫⁻ e, α Y a β R e ∂P1759.coins := fun Y a β R hR =>
    inputK_apply T hN hg Y (bitT_measurable hK U Q a β hR)
  rw [hBα X a β hR, hBα X1 a' β' .univ, hBα X a β .univ, hBα X1 a' β' hR, ← f3 (mα X a β hR) (mα X1 a' β' .univ),
    ← e3 (mα X a β .univ) (mα X1 a' β' hR)]
  have q1 := ae_of_ae_map (mm E mE).1.aemeasurable (by rw [e1]; exact hX)
  have q2 := ae_of_ae_map (mm E mE).2.aemeasurable (by rw [e2]; exact hX1)
  have q3 := ae_of_ae_map (mm F mF).1.aemeasurable (by rw [f1]; exact hX)
  have q4 := ae_of_ae_map (mm F mF).2.aemeasurable (by rw [f2]; exact hX1)
  refine lintegral_congr_ae ?_
  filter_upwards [q1, q2, q3, q4, hG] with ω r1 r2 r3 r4 hω
  refine four_draws (mb X a β hR) (mb X1 a' β' .univ) (mb X a β .univ) (mb X1 a' β' hR) ?_
  filter_upwards [r3] with d' hd'
  filter_upwards [r4] with d1' hd1'
  filter_upwards [r1] with d hd
  filter_upwards [r2] with d1 hd1
  refine swap_basesT hN hg hS hNr hQ hQ1 hU hb hb1 (fun i k h => ?_) hd hd' hd1 hd1' hK a a' β β' hR
  have := hω i k h
  rcases i with i | i <;> rcases k with k | k <;> exact this

end CriticalFK.P1767
#print axioms CriticalFK.P1767.exchangeT
