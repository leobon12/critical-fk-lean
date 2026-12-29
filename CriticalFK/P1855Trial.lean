import CriticalFK.P1855Exchange
import CriticalFK.K13Users

/-! P1855: the law of cast, coins, base and ends for one surface with its exploration (`trial`), and the reading g of the input from marked sphere and
exploration. `trial_draw`: given the cast the input is drawn by `inputK`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open I01 K13 P1832 S10

theorem GoodSet.mono {S S' : Set Tour} (h : GoodSet S) (hs : S' ⊆ S) : GoodSet S' :=
  ⟨fun r hr => h.typical r (hs hr),fun r hr r' hr' => h.sized r (hs hr) r' (hs hr'),fun r hr r' hr' => h.branch r (hs hr) r' (hs hr'),
    fun r hr => h.regular r (hs hr)⟩

/-- Marked sphere and exploration determine the input. -/
theorem input_unique {v w : Input} {D : Data} (h : Typical (v,D)) (h' : Typical (w,D)) (hu : v.2.1 = w.2.1) : v = w := by
  have e := realizes_unique h.shows h'.shows
  have c1 : ∀ {v : Input} (_ : Typical (v,D)) a, IsClosed (frame v.2.1.1.1 '' placed v a) := fun {v} h a => by
    obtain ⟨-,-,-,V,-,hs⟩ := h.shows
    rw [(hs a).2.2]; exact isClosed_closure
  refine Prod.ext (congrArg (fun t => t.1) e) (Prod.ext hu (funext fun a => funext fun i => ?_))
  have h1 : frame v.2.1.1.1 '' placed v a = frame w.2.1.1.1 '' placed w a :=
    code_inj (c1 h a) (c1 h' a) (funext fun i => congrFun (congrFun (congrArg (fun t => t.2) e) a) i)
  rw [← hu] at h1
  have h2 := h.coded a i
  have h3 := h'.coded a i
  rw [(frame v.2.1.1.1).injective.image_injective h1] at h2
  exact h2.trans h3.symm

/-- **The reading of the input.** -/
theorem exists_reader {μ : Measure Tour} {S : Set Tour} (hS : GoodSet S) (h : ∀ᵐ r ∂μ, r ∈ S) :
    ∃ (S' : Set Tour) (g : Sphered × Data → Input), MeasurableSet S' ∧ GoodSet S' ∧ (∀ᵐ r ∂μ, r ∈ S') ∧ Measurable g ∧
      ∀ r ∈ S', g (r.1.2.1,r.2) = r.1 := by
  obtain ⟨S',h1,h2,h3⟩ := borel_inside (μ := fun _ => μ) (P := fun r => r ∈ S) fun _ => h
  have hS' := hS.mono h2
  let L : Set (Input × (Sphered × Data)) := {p | (p.1,p.2.2) ∈ S' ∧ p.1.2.1 = p.2.1}
  have hL : MeasurableSet L := ((measurable_fst.prodMk measurable_snd.snd) h1).inter (measurableSet_eq_fun measurable_fst.snd.fst measurable_snd.fst)
  have : Nonempty Input := ⟨((fun _ => .inl ()),(Classical.arbitrary Sphered,fun _ _ => false))⟩
  obtain ⟨g,hg,hg'⟩ := borel_reading hL measurable_id fun v w b a a' => by
    obtain ⟨a1,a2⟩ := a
    obtain ⟨b1,b2⟩ := a'
    exact input_unique (hS'.typical _ a1) (hS'.typical _ b1) (a2.trans b2.symm)
  exact ⟨S',g,h1,hS',h3 0,hg,fun r hr => (hg' r.1 (r.1.2.1,r.2) ⟨hr,rfl⟩).symm⟩

/-! ### The trial -/

/-- Input, added field and exploration. -/
def trial (Λ : Measure Input) (q : Kernel Input Data) : Measure (FieldInput × Data) := P1761.painted Λ ⊗ₘ q.comap Prod.fst measurable_fst
def castOf (r : FieldInput × Data) : Cast := (r.1.1.2.1,r.1.2)
def baseOf (r : FieldInput × Data) : Base := r.2.1.1
theorem castOf_measurable : Measurable castOf := by unfold castOf; fun_prop
theorem baseOf_measurable : Measurable baseOf := by unfold baseOf; fun_prop

/-- Directions of J' against J as bits; empty slots get fresh coins. -/
def bitsOf (p : (FieldInput × Data) × Coins) : Coins := P1759.bits (K13.frameOf p.1,p.2)

section Trial
variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data} [IsMarkovKernel (P705.paintedKernel .marks)]

instance : IsProbabilityMeasure (P1761.painted Λ) := by unfold P1761.painted; infer_instance

theorem trial_prob (hq : IsMarkovKernel q) : IsProbabilityMeasure (trial Λ q) := by unfold trial; infer_instance

/-- The added field is drawn after the exploration. -/
theorem trial_lintegral (hq : IsMarkovKernel q) {F : Cast × Data → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F (castOf r,r.2) ∂trial Λ q = ∫⁻ r, ∫⁻ w, F ((r.1.2.1,w),r.2) ∂P705.paintedKernel .marks r.1.2.1.1 ∂(Λ ⊗ₘ q) := by
  have m1 : Measurable fun r : FieldInput × Data => F (castOf r,r.2) := hF.comp (castOf_measurable.prodMk measurable_snd)
  have m2 : Measurable fun p : (Input × Data) × S10.WallSample => F ((p.1.1.2.1,p.2),p.1.2) := hF.comp (by fun_prop)
  let K : Kernel Input S10.WallSample := (P705.paintedKernel .marks).comap (fun v : Input => v.2.1.1) (by fun_prop)
  have m3 : Measurable fun r : Input × Data => ∫⁻ w, F ((r.1.2.1,w),r.2) ∂K r.1 :=
    m2.lintegral_kernel_prod_right' (κ := K.comap (Prod.fst : Input × Data → Input) measurable_fst)
  have m4 : Measurable fun s : FieldInput => ∫⁻ D, F ((s.1.2.1,s.2),D) ∂q s.1 :=
    (m1.lintegral_kernel_prod_right' (κ := q.comap (Prod.fst : FieldInput → Input) measurable_fst))
  rw [trial, Measure.lintegral_compProd m1]
  refine (Measure.lintegral_compProd (μ := Λ) (κ := K) m4).trans ?_
  refine Eq.trans ?_ (Measure.lintegral_compProd (μ := Λ) (κ := q) m3).symm
  refine lintegral_congr fun v => ?_
  have h5 : Measurable fun p : S10.WallSample × Data => F ((v.2.1,p.1),p.2) := hF.comp (by fun_prop)
  exact lintegral_lintegral_swap (μ := P705.paintedKernel .marks v.2.1.1) (ν := q v) (f := fun w D => F ((v.2.1,w),D)) h5.aemeasurable

omit [IsMarkovKernel (P705.paintedKernel .marks)] in
/-- The root number is a random variable; N is a Borel version. -/
theorem exists_root (hE : IsExploration q Λ) : ∃ N : Base → ℕ, Measurable N ∧ ∀ᵐ r ∂(Λ ⊗ₘ q), N r.2.1.1 = rootCaller (withBase r.2.1.1) true := by
  have hq := hE.markov
  have h3 := hE.root
  rw [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
  exact ⟨h3.mk _,h3.measurable_mk,(ae_of_ae_map (measurable_snd.fst.fst).aemeasurable h3.ae_eq_mk).mono fun r hr => hr.symm⟩

/-- **Ends are fresh given cast and base.** -/
theorem trial_fresh (hE : IsExploration q Λ) {N : Base → ℕ} (hN : Measurable N) (hN' : ∀ᵐ r ∂(Λ ⊗ₘ q), N r.2.1.1 = rootCaller (withBase r.2.1.1) true)
    {F : Cast × Data → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F (castOf r,r.2) ∂trial Λ q = ∫⁻ r, ∫⁻ s, F (castOf r,((baseOf r,s.1),s.2)) ∂freshK hN (baseOf r) ∂trial Λ q := by
  have hq := hE.markov
  let H : Cast × Data → ℝ≥0∞ := fun p => ∫⁻ s, F (p.1,((p.2.1.1,s.1),s.2)) ∂freshK hN p.2.1.1
  have mF : Measurable fun x : (Cast × Data) × Fresh => F (x.1.1,((x.1.2.1.1,x.2.1),x.2.2)) := hF.comp (by fun_prop)
  have hH : Measurable H := mF.lintegral_kernel_prod_right' (κ := (freshK hN).comap (fun p : Cast × Data => p.2.1.1) (by fun_prop))
  refine (trial_lintegral hq hF).trans (Eq.trans ?_ (trial_lintegral hq hH).symm)
  let K : Kernel Sphered S10.WallSample := (P705.paintedKernel .marks).comap (fun u : Sphered => u.1) (by fun_prop)
  let G : Sphered × Data → ℝ≥0∞ := fun p => ∫⁻ w, F ((p.1,w),p.2) ∂K p.1
  have mG' : Measurable fun x : (Sphered × Data) × S10.WallSample => F ((x.1.1,x.2),x.1.2) := hF.comp (by fun_prop)
  have hG : Measurable G := mG'.lintegral_kernel_prod_right' (κ := K.comap (Prod.fst : Sphered × Data → Sphered) measurable_fst)
  have hr : Measurable fun r : Input × Data => ((r.1.2.1,r.2) : Sphered × Data) := by fun_prop
  have hb : Measurable fun r : Input × Data => ((r.1.2.1,r.2.1.1) : Sphered × Base) := by fun_prop
  have hroot : AEMeasurable (fun e : Sphered × Base => rootCaller (withBase e.2) true) ((Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2.1.1)) := by
    refine AEMeasurable.comp_measurable (g := fun d : Base => rootCaller (withBase d) true) ?_ measurable_snd
    have h3 := hE.root
    rw [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
    rwa [Measure.map_map measurable_snd hb]
  have e1 : ∫⁻ r, G (r.1.2.1,r.2) ∂(Λ ⊗ₘ q) = ∫⁻ r, ∫⁻ s, G (r.1.2.1,((r.2.1.1,s.1),s.2)) ∂freshLaw r.2.1.1 ∂(Λ ⊗ₘ q) := by
    rw [← lintegral_map hG hr, hE.fresh]
    refine (Measure.lintegral_bind (freshPair_ae hroot) hG.aemeasurable).trans ?_
    have mP : AEMeasurable (fun e : Sphered × Base => ∫⁻ p, G p ∂freshPair e) ((Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2.1.1)) :=
      (Measure.measurable_lintegral hG).comp_aemeasurable (freshPair_ae hroot)
    refine (lintegral_map' mP hb.aemeasurable).trans (lintegral_congr fun r => ?_)
    have : Measurable fun s : Fresh => ((r.1.2.1,((r.2.1.1,s.1),s.2)) : Sphered × Data) := by fun_prop
    exact lintegral_map hG this
  refine e1.trans (lintegral_congr_ae (hN'.mono fun r hr => ?_))
  dsimp only
  have e2 : freshLaw r.2.1.1 = freshK hN r.2.1.1 := by
    change _ = freshAt (r.2.1.1,N r.2.1.1)
    rw [hr, fresh_eq]
  rw [e2]
  have h5 : Measurable fun p : Fresh × S10.WallSample => F ((r.1.2.1,p.2),((r.2.1.1,p.1.1),p.1.2)) := hF.comp (by fun_prop)
  exact lintegral_lintegral_swap (μ := freshK hN r.2.1.1) (ν := P705.paintedKernel .marks r.1.2.1.1) (f := fun (s : Fresh) w => F ((r.1.2.1,w),((r.2.1.1,s.1),s.2))) h5.aemeasurable

end Trial
end CriticalFK.P1855
#print axioms CriticalFK.P1855.trial_fresh
#print axioms CriticalFK.P1855.exists_reader
