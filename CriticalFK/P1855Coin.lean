import CriticalFK.P1855Dict
import CriticalFK.P1855Kernel
import CriticalFK.P1759Defs

/-! P1855: **exchange of the insides for two casts which agree near the disk** (`exchange`). The coins of the loops strictly inside Q are exchanged by one more
coupling; given cast and coins the bases are drawn independently. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open I01 K13 P1832 S10

/-- Coins which are coupled: outside of Q with the cast of the same side, inside with the other one. -/
def CoinR (X X1 : Cast) (Q : Set Sph) : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop
  | .inl n, .inl k => n = k ∧ ¬Inner X Q n
  | .inr n, .inr k => n = k ∧ ¬Inner X1 Q n
  | .inl n, .inr k => ∃ s R, Side0 X R n s ∧ Side0 X1 R k s ∧ R ⊂ Q
  | .inr n, .inl k => ∃ s R, Side0 X1 R n s ∧ Side0 X R k s ∧ R ⊂ Q

theorem cross_unique {X X1 : Cast} {Q : Set Sph} {m : ℕ} {t : Side} (hX : Rooted (wallsOf X) (centre X.1)) (hX1 : Rooted (wallsOf X1) (centre X1.1))
    (hQ : Side0 X1 Q m t) {n n' k : ℕ} (h : ∃ s R, Side0 X R n s ∧ Side0 X1 R k s ∧ R ⊂ Q) (h' : ∃ s R, Side0 X R n' s ∧ Side0 X1 R k s ∧ R ⊂ Q) : n = n' := by
  obtain ⟨s,R,a1,a2,a3⟩ := h
  obtain ⟨s',R',b1,b2,b3⟩ := h'
  have := a2.strict hX1 b2 hQ a3
  subst this
  obtain ⟨W,c1,c2,-⟩ := a2
  obtain ⟨V,d1,d2,-⟩ := b2
  obtain rfl : W = V := Option.some.inj (c1.symm.trans d1)
  rw [← d2, c2] at b1
  exact (a1.unique hX b1).1

theorem coin_left {X X1 : Cast} {Q : Set Sph} {m m1 : ℕ} {t t1 : Side} (hX : Rooted (wallsOf X) (centre X.1)) (hX1 : Rooted (wallsOf X1) (centre X1.1))
    (hQ : Side0 X Q m t) (hQ1 : Side0 X1 Q m1 t1) : ∀ i i' k, CoinR X X1 Q i k → CoinR X X1 Q i' k → i = i' := by
  rintro (n | n) (n' | n') (k | k) h h'
  · exact congrArg _ (h.1.trans h'.1.symm)
  · exact congrArg _ (cross_unique hX hX1 hQ1 h h')
  · obtain ⟨rfl,h2⟩ := h; obtain ⟨s,R,b1,b2,b3⟩ := h'; exact absurd ⟨s,R,b2,b3⟩ h2
  · obtain ⟨rfl,h2⟩ := h'; obtain ⟨s,R,b1,b2,b3⟩ := h; exact absurd ⟨s,R,b2,b3⟩ h2
  · obtain ⟨rfl,h2⟩ := h'; obtain ⟨s,R,b1,b2,b3⟩ := h; exact absurd ⟨s,R,b2,b3⟩ h2
  · obtain ⟨rfl,h2⟩ := h; obtain ⟨s,R,b1,b2,b3⟩ := h'; exact absurd ⟨s,R,b2,b3⟩ h2
  · exact congrArg _ (cross_unique hX1 hX hQ h h')
  · exact congrArg _ (h.1.trans h'.1.symm)

theorem coin_swap {X X1 : Cast} {Q : Set Sph} {i k : ℕ ⊕ ℕ} (h : CoinR X X1 Q i k) : CoinR X X1 Q k i := by
  rcases i with n | n <;> rcases k with k | k
  · obtain ⟨rfl,h⟩ := h; exact ⟨rfl,h⟩
  · obtain ⟨s,R,a,b,c⟩ := h; exact ⟨s,R,b,a,c⟩
  · obtain ⟨s,R,a,b,c⟩ := h; exact ⟨s,R,b,a,c⟩
  · obtain ⟨rfl,h⟩ := h; exact ⟨rfl,h⟩

/-- Equal products under independent draws. -/
theorem four_draws {B : Type*} [MeasurableSpace B] {μ₁ μ₂ μ₃ μ₄ : Measure B} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄] {f₁ f₂ f₃ f₄ : B → ℝ≥0∞} (h1 : Measurable f₁) (h2 : Measurable f₂) (h3 : Measurable f₃)
    (h4 : Measurable f₄) (h : ∀ᵐ a ∂μ₁, ∀ᵐ b ∂μ₂, ∀ᵐ c ∂μ₃, ∀ᵐ d ∂μ₄, f₁ a * f₂ b = f₃ c * f₄ d) :
    (∫⁻ a, f₁ a ∂μ₁) * ∫⁻ b, f₂ b ∂μ₂ = (∫⁻ c, f₃ c ∂μ₃) * ∫⁻ d, f₄ d ∂μ₄ := by
  have e : ∀ᵐ a ∂μ₁, ∀ᵐ b ∂μ₂, f₁ a * f₂ b = (∫⁻ c, f₃ c ∂μ₃) * ∫⁻ d, f₄ d ∂μ₄ := h.mono fun a ha => ha.mono fun b hb => by
    have k1 : ∀ᵐ c ∂μ₃, f₁ a * f₂ b = f₃ c * ∫⁻ d, f₄ d ∂μ₄ := hb.mono fun c hc => by
      rw [← lintegral_const_mul _ h4, ← lintegral_congr_ae hc, lintegral_const, measure_univ, mul_one]
    rw [← lintegral_mul_const _ h3, ← lintegral_congr_ae k1, lintegral_const, measure_univ, mul_one]
  have e2 : ∀ᵐ a ∂μ₁, f₁ a * ∫⁻ b, f₂ b ∂μ₂ = (∫⁻ c, f₃ c ∂μ₃) * ∫⁻ d, f₄ d ∂μ₄ := e.mono fun a ha => by
    rw [← lintegral_const_mul _ h2, lintegral_congr_ae ha, lintegral_const, measure_univ, mul_one]
  rw [← lintegral_mul_const _ h1, lintegral_congr_ae e2, lintegral_const, measure_univ, mul_one]

/-! ### The draw of the input over a cast -/
abbrev Coins := ℕ → Bool

section Draw
variable (T : Kernel (Cast × Coins) Base) [IsMarkovKernel T] {N : Base → ℕ} (hN : Measurable N) (g : Sphered × Data → Input)

instance coins_prob : IsProbabilityMeasure P1759.coins := by unfold P1759.coins; infer_instance

/-- The fresh ends, as a kernel. -/
def freshK : Kernel Base Fresh := ⟨fun d => freshAt (d,N d),freshAt_measurable.comp (measurable_id.prodMk hN)⟩
instance freshK_markov : IsMarkovKernel (freshK hN) := ⟨fun _ => freshAt_prob _⟩

/-- Coins, base and ends over a cast. -/
def drawK : Kernel Cast ((Coins × Base) × Fresh) := (Kernel.const Cast P1759.coins ⊗ₖ T) ⊗ₖ (freshK hN).comap (fun p : Cast × (Coins × Base) => p.2.2) (by fun_prop)
instance drawK_markov : IsMarkovKernel (drawK T hN) := by unfold drawK; infer_instance

variable {g} in
theorem read_measurable (hg : Measurable g) : Measurable fun p : Cast × ((Coins × Base) × Fresh) => g (p.1.1,((p.2.1.2,p.2.2.1),p.2.2.2)) := hg.comp (by fun_prop)

/-- The input over a cast. -/
def inputK : Kernel Cast Input := (Kernel.deterministic id measurable_id ×ₖ drawK T hN).map fun p => g (p.1.1,((p.2.1.2,p.2.2.1),p.2.2.2))
variable {g} in
theorem inputK_markov (hg : Measurable g) : IsMarkovKernel (inputK T hN g) := by
  unfold inputK; exact Kernel.IsMarkovKernel.map _ (read_measurable hg)

variable {g} in
theorem inputK_apply (hg : Measurable g) (X : Cast) {B : Set Input} (hB : MeasurableSet B) : inputK T hN g X B =
    ∫⁻ e, ∫⁻ d, freshK hN d {s | (tourAt g (X.1,d) s).1 ∈ B} ∂T (X,e) ∂P1759.coins := by
  have hr := read_measurable hg
  have hr1 : Measurable fun q : (Coins × Base) × Fresh => g (X.1,((q.1.2,q.2.1),q.2.2)) := hr.comp measurable_prodMk_left
  rw [inputK, Kernel.map_apply' _ hr _ hB, Kernel.prod_apply, Kernel.deterministic_apply, id, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left (hr hB)]
  have hB1 : MeasurableSet (Prod.mk X ⁻¹' ((fun p : Cast × ((Coins × Base) × Fresh) => g (p.1.1,((p.2.1.2,p.2.2.1),p.2.2.2))) ⁻¹' B)) := measurable_prodMk_left (hr hB)
  rw [drawK, Kernel.compProd_apply hB1]
  have hm : Measurable fun p : Coins × Base => freshK hN p.2 {s | (tourAt g (X.1,p.2) s).1 ∈ B} :=
    Kernel.measurable_kernel_prodMk_left (κ := (freshK hN).comap (Prod.snd : Coins × Base → Base) measurable_snd) (hr1 hB)
  exact (Kernel.lintegral_compProd _ _ X hm).trans (by simp only [Kernel.const_apply])

/-- X is a good cast: almost all coins, bases and ends make a good exploration, with the dictionary of `Dict`. -/
def GoodCast (S : Set Tour) (X : Cast) : Prop :=
  ∀ᵐ e ∂P1759.coins, ∀ᵐ d ∂T (X,e), Dict X e d ∧ Full S g (X.1,d) ∧ N d = rootCaller (withBase d) true

variable {T g} {S : Set Tour}

/-- A disk of positive chance over a good cast is a side of a loop of the cast. -/
theorem places_of (hg : Measurable g) (hS : GoodSet S) {X : Cast} (hX : GoodCast T (N := N) g S X) {z : ℂ} {U : Window} {a : S12.Address}
    {E : Set P1761.Code} (hE : MeasurableSet E) (h : inputK T hN g X {v | P1761.DiskAt z U v a ∧ P1586.coreCode v a ∈ E} ≠ 0) :
    ∃ Q m t, Side0 X Q m t ∧ P1761.codeOf (closure Q) ∈ E ∧ closure Q ⊆ onSphere U ∧ ¬rootSide X.1 true ⊆ Q := by
  by_contra hc
  refine h ?_
  have hB : MeasurableSet {v : Input | P1761.DiskAt z U v a ∧ P1586.coreCode v a ∈ E} := (P1761.disk_meas z U a).inter
    (((measurable_pi_apply a).comp P1586.coreCode_measurable) hE)
  rw [inputK_apply T hN hg X hB]
  refine (lintegral_congr_ae (hX.mono fun e he => ?_)).trans lintegral_zero
  refine (lintegral_congr_ae (he.mono fun d ⟨hd,hf,hn⟩ => ?_)).trans lintegral_zero
  change freshAt (d,N d) _ = 0
  rw [hn, ← fresh_eq]
  refine measure_eq_zero_iff_ae_notMem.2 (hf.mono fun s ⟨hs,hu⟩ ⟨h1,h2⟩ => hc ?_)
  have hr := ground_at hu
  obtain ⟨V,hV,nV,tV⟩ := told (hS.typical _ hs)
  obtain ⟨k0,k1,k2,k3,-⟩ := (disk_iff (hS.typical _ hs) (tV a) z U).1 h1
  obtain ⟨-,-,-,l1,l2,l3⟩ := positive_fresh hV k0 k1 k2
  have hreg : ∀ k, region (tourAt g (X.1,d) s) k = region (bare (X.1,d)) k := fun k => rfl
  obtain ⟨n,t,hQ⟩ := (hd.sides _).1 ⟨(V a).caller,l1.1.1,l2,rfl⟩
  refine ⟨_,n,t,hQ,?_,?_,?_⟩
  · have h2' : P1761.codeOf (closure (region (bare (X.1,d)) (V a).caller)) = P1586.coreCode (tourAt g (X.1,d) s).1 a := by
      rw [← hreg, ← l3]
      funext i
      change _ = decide (K13.core _ a ∩ _).Nonempty
      rw [(tV a).2.1]; rfl
    rw [h2']; exact h2
  · rw [← hreg, ← l3]; exact k3
  · rw [← (hd.root true).2.2, ← hreg, ← hreg, ← l3]
    have := region_off hV nV k0 k1 (b := []) fun h => k0 (List.prefix_nil.1 h)
    rwa [hV.blue.caller] at this

theorem place_of (hg : Measurable g) (hS : GoodSet S) {X : Cast} (hX : GoodCast T (N := N) g S X) {z : ℂ} {U : Window} {a : S12.Address} {c : P1761.Code}
    (h : inputK T hN g X {v | P1761.DiskAt z U v a ∧ P1586.coreCode v a = c} ≠ 0) :
    ∃ Q m t, Side0 X Q m t ∧ c = P1761.codeOf (closure Q) ∧ closure Q ⊆ onSphere U ∧ ¬rootSide X.1 true ⊆ Q := by
  obtain ⟨Q,m,t,h1,h2,h3⟩ := places_of hN hg hS hX (measurableSet_singleton c) h
  exact ⟨Q,m,t,h1,(mem_singleton_iff.1 h2).symm,h3⟩

end Draw
end CriticalFK.P1855
