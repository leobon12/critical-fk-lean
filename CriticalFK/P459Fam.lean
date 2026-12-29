import CriticalFK.P459Law
import MoT.S04J0

/-! # P459, part 8: the family of both sides -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P459
open S42

variable {n1 : ℝ → ℝ → ℝ≥0∞} {μ : Measure SidePath} {M : ℝ × ℝ → Measure SidePath}
  {Q B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))} {N : Pt → Nest}

lemma measurable_row (σ : List ℕ) : Measurable fun N : Nest => N.row σ := Measurable.of_eval fun k => measurable_pi_apply (k :: σ)

lemma measurable_upTo (n : ℕ) : Measurable fun N : Nest => N.upToLevel n := by
  refine Measurable.of_eval fun σ => ?_
  show Measurable fun N : Nest => if σ.length ≤ n then N σ else none
  split_ifs
  exacts [measurable_pi_apply σ, measurable_const]

lemma measurable_kernel {K : ℝ × ℝ → Measure (Chain (ℝ × ℝ))} (hK : Measurable K) {F : Chain (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p => ∫⁻ y, F y ∂K p := (Measure.measurable_lintegral hF).comp hK

/-- The factor of one node before and after the use of the kernel. -/
def fac (f : Chain (ℝ × ℝ) → ℝ≥0∞) (σ : List ℕ) (N : Nest) : ℝ≥0∞ := (N σ).elim 1 fun _ => f (Chain.mk (N.row σ))
def facK (B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))) (f : Chain (ℝ × ℝ) → ℝ≥0∞) (σ : List ℕ) (N : Nest) : ℝ≥0∞ :=
  (N σ).elim 1 fun p => ∫⁻ y, f y ∂B p.2

lemma measurable_fac {f : Chain (ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) (σ : List ℕ) : Measurable (fac f σ) := by
  have h1 : Measurable fun o : Option (ℝ × (ℝ × ℝ)) => o.elim (1 : ℝ≥0∞) fun _ => 0 := S04J0.measurable_elim 1 measurable_const
  have h2 : Measurable fun o : Option (ℝ × (ℝ × ℝ)) => o.elim (0 : ℝ≥0∞) fun _ => 1 := S04J0.measurable_elim 0 measurable_const
  have e : fac f σ = fun N => (N σ).elim (1 : ℝ≥0∞) (fun _ => 0) + (N σ).elim (0 : ℝ≥0∞) (fun _ => 1) * f (Chain.mk (N.row σ)) := by
    funext N; unfold fac; cases N σ <;> simp
  rw [e]
  exact (h1.comp (measurable_pi_apply σ)).add ((h2.comp (measurable_pi_apply σ)).mul
    (hf.comp (Chain.measurable_mk.comp (measurable_row σ))))

lemma measurable_facK (hB : Measurable B) {f : Chain (ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) (σ : List ℕ) : Measurable (facK B f σ) :=
  (S04J0.measurable_elim 1 ((measurable_kernel hB hf).comp measurable_snd)).comp (measurable_pi_apply σ)

lemma lintegral_unit {f : (Unit → ℝ) → ℝ≥0∞} :
    ∫⁻ x in univ.pi fun _ : Unit => Ioi (0 : ℝ), f x = ∫⁻ a, f (fun _ => a) ∂half := by
  have h := (volume_preserving_funUnique Unit ℝ).symm
  rw [← h.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  have e : (MeasurableEquiv.funUnique Unit ℝ).symm ⁻¹' (univ.pi fun _ : Unit => Ioi (0 : ℝ)) = Ioi 0 := by
    ext a; simp [MeasurableEquiv.funUnique]
  rw [e]; rfl

lemma split_sides (S : Finset (S07.Side × List ℕ)) (g : S07.Side → List ℕ → ℝ≥0∞) :
    ∏ j ∈ S, g j.1 j.2 = (∏ σ ∈ (S.filter (·.1 = .left)).image Prod.snd, g .left σ) *
      ∏ σ ∈ (S.filter (·.1 = .right)).image Prod.snd, g .right σ := by
  have key : ∀ s : S07.Side, ∏ σ ∈ (S.filter (·.1 = s)).image Prod.snd, g s σ = ∏ j ∈ S.filter (·.1 = s), g j.1 j.2 := by
    intro s
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.1 hj).2]
    · intro j hj j' hj' h
      exact Prod.ext ((Finset.mem_filter.1 hj).2.trans (Finset.mem_filter.1 hj').2.symm) h
  have e : S.filter (·.1 = S07.Side.right) = S.filter fun j => ¬ j.1 = S07.Side.left := by
    refine Finset.filter_congr fun j _ => ?_
    rcases j with ⟨_ | _, _⟩ <;> simp
  rw [key, key, e, Finset.prod_filter_mul_prod_filter_not]

theorem family_two (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hM : IsBridge n1 μ M) (hQ : Measurable Q) (hB : Measurable B)
    (hN : Measurable N) (hF : Family n1 Q B (bridgeLaw n1 M) (fun (_ : Unit) q => q.1.1) (fun q => q.1.2) (fun _ => N))
    {k : ℝ≥0∞} (hk0 : 0 < k) (hk : k < ⊤)
    (hlaw : ∀ F : Pt × Pt → ℝ≥0∞, Measurable F → ∫⁻ q, F (smp .left q, smp .right q) ∂cornerMix = k * two n1 M F)
    (hprod : ∀ (G : (S07.Side → ℝ) × ℝ → ℝ≥0∞) (g : S07.Side → Pt → ℝ≥0∞), Measurable G → (∀ s, Measurable (g s)) →
      ∫⁻ z in univ.pi fun _ : S07.Side => Ioi (0 : ℝ), ∫⁻ T in Ioi 0,
        G (z, T) * ∏ s, (n1 (z s) T * ∫⁻ x, g s ((z s, T), x) ∂M (z s, T)) =
      two n1 M fun p => G (both (p.1.1.1, p.2.1.1), p.1.1.2) * (g .left p.1 * g .right p.2))
    (hae : ∀ P : Pt → Prop, (∀ᵐ q ∂bridgeLaw n1 M, P q) → ∀ᵐ q ∂cornerMix, ∀ s, P (smp s q)) :
    Family n1 Q B cornerMix (fun s q => q.1 s) (fun q => (Real.pi / 2) * q.2.1.toReal) fun s q => N (smp s q) := by
  have := hM.prob
  have eb : ∀ q : (S07.Side → ℝ) × S07.CornerPath, both (q.1 .left, q.1 .right) = q.1 := fun q => by
    funext s; cases s <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Measurable.aemeasurable ?_
    exact (measurable_fst.prodMk (measurable_smp .left).fst.snd).prodMk (Measurable.of_eval fun s => hN.comp (measurable_smp s))
  · filter_upwards [hae _ hF.top] with q hq s
    exact hq s ()
  · filter_upwards [hae _ hF.dead] with q hq s
    exact hq s ()
  · obtain ⟨c, hc0, hc, hr⟩ := hF.root
    refine ⟨k * (c * c), ENNReal.mul_pos hk0.ne' (ENNReal.mul_pos hc0.ne' hc0.ne').ne', ENNReal.mul_lt_top hk (ENNReal.mul_lt_top hc hc),
      fun G F hG hf => ?_⟩
    let A : S07.Side → Pt → ℝ≥0∞ := fun s q => F s (Chain.mk ((N q).row []))
    let A' : S07.Side → Pt → ℝ≥0∞ := fun s q => c * ∫⁻ y, F s y ∂Q q.1
    have hA : ∀ s, Measurable (A s) := fun s => (hf s).comp (Chain.measurable_mk.comp ((measurable_row []).comp hN))
    have hA' : ∀ s, Measurable (A' s) := fun s => ((measurable_kernel hQ (hf s)).comp measurable_fst).const_mul c
    have one : ∀ s (H : (ℝ × ℝ) × Unit → ℝ≥0∞), Measurable H →
        ∫⁻ q, H (q.1, ()) * A s q ∂bridgeLaw n1 M = ∫⁻ q, H (q.1, ()) * A' s q ∂bridgeLaw n1 M := by
      intro s H hH
      have hH' : Measurable fun p : ℝ × ℝ => H (p, ()) := hH.comp (measurable_id.prodMk measurable_const)
      have h1 := hr (fun w => H ((w.1 (), w.2), ())) (fun _ => F s)
        (hH'.comp (((measurable_pi_apply ()).comp measurable_fst).prodMk measurable_snd)) fun _ => hf s
      simp only [Finset.univ_unique, Finset.prod_singleton] at h1
      refine h1.trans ?_
      have m1 : Measurable fun q : Pt => H (q.1, ()) * A' s q := (hH'.comp measurable_fst).mul (hA' s)
      have m0 : Measurable fun p : ℝ × ℝ => H (p, ()) * (n1 p.1 p.2 * ∫⁻ y, F s y ∂Q p) := hH'.mul (hn.mul (measurable_kernel hQ (hf s)))
      rw [bridge_lintegral hn hM m1, lintegral_unit]
      have h2 := lintegral_prod (μ := half) (ν := half) _ m0.aemeasurable
      refine (congrArg (c * ·) h2.symm).trans ?_
      rw [← lintegral_const_mul _ m0]
      refine lintegral_congr fun p => ?_
      simp only [A', lintegral_const, measure_univ, mul_one]
      ring
    have hG' : Measurable fun w : ((ℝ × ℝ) × Unit) × ((ℝ × ℝ) × Unit) => G (both (w.1.1.1, w.2.1.1), w.1.1.2) :=
      hG.comp ((measurable_both.comp (by fun_prop)).prodMk (by fun_prop))
    have st := two_step (Y := fun _ => ()) hn hM measurable_const hA hA' one hG'
    have mA : Measurable fun p : Pt × Pt => G (both (p.1.1.1, p.2.1.1), p.1.1.2) * (A .left p.1 * A .right p.2) :=
      (hG.comp ((measurable_both.comp (by fun_prop)).prodMk (by fun_prop))).mul
        (((hA _).comp measurable_fst).mul ((hA _).comp measurable_snd))
    have l1 := hlaw _ mA
    have l2 := hprod G A' hG hA'
    have lhs : ∫⁻ q, G (fun i => q.1 i, Real.pi / 2 * q.2.1.toReal) * ∏ i, F i (Chain.mk ((N (smp i q)).row [])) ∂cornerMix =
        k * two n1 M fun p => G (both (p.1.1.1, p.2.1.1), p.1.1.2) * (A .left p.1 * A .right p.2) := by
      rw [← l1]
      refine lintegral_congr fun q => ?_
      rw [prod_side]
      show _ = G (both (q.1 .left, q.1 .right), _) * _
      rw [eb]; rfl
    rw [lhs, st, ← l2, mul_assoc]
    congr 1
    have m2 : Measurable fun p : (S07.Side → ℝ) × ℝ => G p * ∏ s, (n1 (p.1 s) p.2 * ∫⁻ y, F s y ∂Q (p.1 s, p.2)) :=
      hG.mul (Finset.measurable_prod _ fun s _ => Measurable.comp (g := fun p : ℝ × ℝ => n1 p.1 p.2 * ∫⁻ y, F s y ∂Q p)
        (f := fun p : (S07.Side → ℝ) × ℝ => (p.1 s, p.2)) (hn.mul (measurable_kernel hQ (hf s))) (((measurable_pi_apply s).comp measurable_fst).prodMk measurable_snd))
    rw [← lintegral_const_mul _ m2.lintegral_prod_right']
    refine lintegral_congr fun z => ?_
    have m4 : Measurable fun T : ℝ => G (z, T) * ∏ s, (n1 (z s) T * ∫⁻ y, F s y ∂Q (z s, T)) := m2.comp measurable_prodMk_left
    refine Eq.trans ?_ (lintegral_const_mul _ m4)
    refine lintegral_congr fun T => ?_
    simp only [A', prod_side, lintegral_const, measure_univ, mul_one]
    ring
  · intro n S hS f G hf hG
    let S' : S07.Side → Finset (List ℕ) := fun s => (S.filter (·.1 = s)).image Prod.snd
    let A : S07.Side → Pt → ℝ≥0∞ := fun s q => ∏ σ ∈ S' s, fac (f (s, σ)) σ (N q)
    let A' : S07.Side → Pt → ℝ≥0∞ := fun s q => ∏ σ ∈ S' s, facK B (f (s, σ)) σ (N q)
    have hA : ∀ s, Measurable (A s) := fun s => Finset.measurable_prod _ fun σ _ => (measurable_fac (hf _) σ).comp hN
    have hA' : ∀ s, Measurable (A' s) := fun s => Finset.measurable_prod _ fun σ _ => (measurable_facK hB (hf _) σ).comp hN
    have hY : Measurable fun q => (N q).upToLevel (n + 1) := (measurable_upTo _).comp hN
    have one : ∀ s (H : (ℝ × ℝ) × Nest → ℝ≥0∞), Measurable H →
        ∫⁻ q, H (q.1, (N q).upToLevel (n + 1)) * A s q ∂bridgeLaw n1 M =
          ∫⁻ q, H (q.1, (N q).upToLevel (n + 1)) * A' s q ∂bridgeLaw n1 M := by
      intro s H hH
      let i : List ℕ ↪ Unit × List ℕ := ⟨fun σ => ((), σ), fun _ _ h => (Prod.mk.inj h).2⟩
      have h1 := hF.step n ((S' s).map i) (by
          intro j hj
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_map.1 hj
          obtain ⟨⟨t, ρ⟩, ht, rfl⟩ := Finset.mem_image.1 hσ
          exact hS _ (Finset.mem_filter.1 ht).1) (fun j => f (s, j.2))
        (fun w => H ((w.1.1 (), w.1.2), w.2 ())) (fun j => hf _) (hH.comp (by fun_prop))
      simp only [Finset.prod_map] at h1
      exact h1
    have hG' : Measurable fun w : ((ℝ × ℝ) × Nest) × ((ℝ × ℝ) × Nest) =>
        G ((both (w.1.1.1, w.2.1.1), w.1.1.2), fun s => match s with | .left => w.1.2 | .right => w.2.2) := by
      refine hG.comp (((measurable_both.comp (by fun_prop)).prodMk (by fun_prop)).prodMk (Measurable.of_eval fun s => ?_))
      cases s
      exacts [measurable_fst.snd, measurable_snd.snd]
    have st := two_step hn hM hY hA hA' one hG'
    have m : ∀ {C : S07.Side → Pt → ℝ≥0∞}, (∀ s, Measurable (C s)) → Measurable fun p : Pt × Pt =>
        G ((both (p.1.1.1, p.2.1.1), p.1.1.2), fun s => match s with
          | .left => (N p.1).upToLevel (n + 1) | .right => (N p.2).upToLevel (n + 1)) * (C .left p.1 * C .right p.2) := by
      intro C hC
      exact (hG'.comp (((measurable_fst.comp measurable_fst).prodMk (hY.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk (hY.comp measurable_snd)))).mul
        (((hC _).comp measurable_fst).mul ((hC _).comp measurable_snd))
    have l1 := (hlaw _ (m hA)).trans ((congrArg (k * ·) st).trans (hlaw _ (m hA')).symm)
    have ee : ∀ q : (S07.Side → ℝ) × S07.CornerPath, ((both ((smp .left q).1.1, (smp .right q).1.1), (smp .left q).1.2),
        fun s : S07.Side => match s with
          | .left => (N (smp .left q)).upToLevel (n + 1) | .right => (N (smp .right q)).upToLevel (n + 1)) =
        (((fun i => q.1 i, Real.pi / 2 * q.2.1.toReal), fun i => (N (smp i q)).upToLevel (n + 1)) :
          ((S07.Side → ℝ) × ℝ) × (S07.Side → Nest)) := fun q => by
      refine Prod.ext (Prod.ext (eb q) rfl) (funext fun s => ?_)
      cases s <;> rfl
    simp only [ee] at l1
    refine Eq.trans (lintegral_congr fun q => ?_) (l1.trans (lintegral_congr fun q => ?_))
    · congr 1
      exact split_sides S fun s σ => fac (f (s, σ)) σ (N (smp s q))
    · congr 1
      exact (split_sides S fun s σ => facK B (f (s, σ)) σ (N (smp s q))).symm

end CriticalFK.P459
