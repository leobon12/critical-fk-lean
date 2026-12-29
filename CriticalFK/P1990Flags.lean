import CriticalFK.P1990Read

/-! P1990, part 12: **Borel versions** of "k' is the mate of k" and "k lies in O" (`mate_flags`, `inner_flags`), the readings as Borel functions, and `P1622.covers_lift` for couplings
which reach only the samples in B (`reaches_lift`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1990
open I01 P701 P1622 P598 P1998 K13

/-- 0 stands for "no mate". -/
def dec : ℕ → Option ℕ | 0 => none | k + 1 => some k
theorem dec_iff {g b : ℕ} : dec g = some b ↔ g = b + 1 := by cases g <;> simp [dec]

section Flags
variable {A : Type} [MeasurableSpace A] {Θ : Measure A}

theorem mate_flags {M : ℕ → ℕ → A → Prop} (hM : ∀ k b, NullMeasurableSet {u | M k b u} Θ) (hu : ∀ k b c u, M k b u → M k c u → b = c) :
    ∃ g : ℕ → A → ℕ, (∀ k, Measurable (g k)) ∧ ∀ᵐ u ∂Θ, ∀ k b, M k b u ↔ dec (g k u) = some b := by
  let f : ℕ → A → ℕ := fun k u => if h : ∃ b, M k b u then h.choose + 1 else 0
  have hf : ∀ k b u, M k b u ↔ f k u = b + 1 := fun k b u => by
    by_cases h : ∃ b, M k b u
    · simp only [f, dite_eq_left h, Nat.add_right_cancel_iff]
      exact ⟨fun h1 => hu k _ _ u h.choose_spec h1,fun h1 => h1 ▸ h.choose_spec⟩
    · simp only [f, dite_eq_right h]
      exact ⟨fun h1 => absurd ⟨b,h1⟩ h,fun h1 => by omega⟩
  have h1 : ∀ k b, NullMeasurableSet (f k ⁻¹' {b}) Θ := fun k b => by
    cases b with
    | zero =>
      have : f k ⁻¹' {0} = ⋂ b, {u | M k b u}ᶜ := by
        ext u
        simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, hf]
        exact ⟨fun h b => by omega,fun h => by_contra fun h0 => h (f k u - 1) (by omega)⟩
      rw [this]; exact NullMeasurableSet.iInter fun b => (hM k b).compl
    | succ b =>
      have : f k ⁻¹' {b + 1} = {u | M k b u} := by ext u; exact (hf k b u).symm
      rw [this]; exact hM k b
  have h2 : ∀ k, NullMeasurable (f k) Θ := fun k s _ => by
    have : f k ⁻¹' s = ⋃ b ∈ s, f k ⁻¹' {b} := by ext u; simp
    rw [this]; exact NullMeasurableSet.biUnion s.to_countable fun b _ => h1 k b
  have h3 : ∀ k, AEMeasurable (f k) Θ := fun k => (h2 k).aemeasurable
  refine ⟨fun k => (h3 k).mk,fun k => (h3 k).measurable_mk,?_⟩
  filter_upwards [ae_all_iff.2 fun k => (h3 k).ae_eq_mk] with u hu k b
  rw [dec_iff, ← hu k]; exact hf k b u

theorem inner_flags {M : ℕ → A → Prop} (hM : ∀ k, NullMeasurableSet {u | M k u} Θ) : ∃ β : ℕ → A → Bool, (∀ k, Measurable (β k)) ∧ ∀ᵐ u ∂Θ, ∀ k, M k u ↔ β k u = true := by
  choose C hC mC eC using fun k => (hM k).exists_measurable_subset_ae_eq
  refine ⟨fun k u => decide (u ∈ C k),fun k => measurable_to_bool ?_,?_⟩
  · have : (fun u => decide (u ∈ C k)) ⁻¹' {true} = C k := by ext u; simp
    rw [this]; exact mC k
  · filter_upwards [ae_all_iff.2 fun k => (eC k).mem_iff] with u hu k
    rw [decide_eq_true_iff]; exact (hu k).symm

end Flags

section Readings
variable {g : ℕ → Stand × Stand → ℕ} {β : ℕ → Stand × Stand → Bool} (hg : ∀ k, Measurable (g k)) (hβ : ∀ k, Measurable (β k)) {V : Set Sph} (hV : MeasurableSet V) (n : ℕ)
include hg hβ hV

theorem readX_measurable : Measurable fun p : (Stand × Stand) × Ends => readX V n (fun k => dec (g k p.1)) (fun k => β k p.1) p.1.1.2 p.2 := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun k => ?_) measurable_snd.snd
  have h : Measurable fun q : (ℕ × Bool) × ((Stand × Stand) × Ends) => (dec q.1.1).elim blank fun _ => read pole V q.1.2 (if k < n then n else 0) (put q.2.1.1.2 k (q.2.2.1 k)) := by
    refine measurable_from_prod_countable_right fun i => ?_
    obtain ⟨i,c⟩ := i
    cases h : dec i with
    | none => simp only [h, Option.elim_none]; exact measurable_const
    | some b =>
      simp only [h, Option.elim_some]
      exact (read_measurable pole hV _ _).comp ((put_measurable k).comp (measurable_fst.fst.snd.prodMk ((measurable_pi_apply k).comp measurable_snd.fst)))
  exact h.comp ((((hg k).comp measurable_fst).prodMk ((hβ k).comp measurable_fst)).prodMk measurable_id)

theorem readY_measurable {z a : ℂ} (ha : a ≠ 0) : Measurable fun p : (Stand × Stand) × Ends => readY z a V n (fun k => dec (g k p.1)) (fun k => β k p.1) p.1.2.2 p.2 := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun k => ?_) ((aff_measurable ha).comp measurable_snd.snd)
  have h : Measurable fun q : (ℕ × Bool) × ((Stand × Stand) × Ends) => (dec q.1.1).elim blank fun b => read pole V q.1.2 (if k < n then n else 0) (carry z a (put q.2.1.2.2 b (q.2.2.1 b))) := by
    refine measurable_from_prod_countable_right fun i => ?_
    obtain ⟨i,c⟩ := i
    cases h : dec i with
    | none => simp only [h, Option.elim_none]; exact measurable_const
    | some b =>
      simp only [h, Option.elim_some]
      exact (read_measurable pole hV _ _).comp ((carry_measurable ha).comp ((put_measurable b).comp (measurable_fst.snd.snd.prodMk ((measurable_pi_apply b).comp measurable_snd.fst))))
  exact h.comp ((((hg k).comp measurable_fst).prodMk ((hβ k).comp measurable_fst)).prodMk measurable_id)

end Readings

theorem firstOff_measurable {G : Set Sph} (hG : MeasurableSet G) (n : ℕ) : MeasurableSet {p : Stand × Ends | p.2 ∈ FirstOff G n p.1.2} := by
  have mC : MeasurableSet (Clear G n) := by rw [clear_eq]; exact ((MeasurableSet.const _).imp hG).prod (first_measurable hG n)
  have : {p : Stand × Ends | p.2 ∈ FirstOff G n p.1.2} = (⋂ k ∈ Finset.range n, {p : Stand × Ends | put p.1.2 k (p.2.1 k) ∈ Clear G n}) ∩ {p | p.2.2 ∈ G} := by
    ext p; simp only [FirstOff, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range]
  rw [this]
  refine ((Finset.range n).measurableSet_biInter fun k _ => ?_).inter (measurable_snd.snd hG)
  exact ((put_measurable k).comp (measurable_fst.snd.prodMk ((measurable_pi_apply k).comp measurable_snd.fst))) mC

section Lift
variable {F X Y X' Y' : Type} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y] {P : Measure (F × F)} [IsFiniteMeasure P] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {T : X → X'} {S : Y → Y'}

/-- `P1622.covers_lift`, on B only. -/
theorem reaches_lift [MeasurableEq Y'] (hT : Measurable T) (hS : Measurable S) {φ' : X' → F} {ψ' : Y' → F} (hφ : Measurable φ') (hψ : Measurable ψ') {B : Set X'} (hB : MeasurableSet B)
    {Γ : Measure (X' × Y')} [IsFiniteMeasure Γ] (h2 : Γ.map Prod.snd ≪ ν.map S) (h : Reaches P (μ.map T) φ' ψ' B Γ) : Reaches P μ (φ' ∘ T) (ψ' ∘ S) (T ⁻¹' B) (lift μ ν T S Γ) := by
  intro N hN h'
  have hm : Measurable fun z : (X' × F) × X => ((z.2,z.1.2) : X × F) := measurable_snd.prodMk measurable_fst.snd
  let κ' : Kernel (X' × F) X := (condDistrib id T μ).comap Prod.fst measurable_fst
  have hN' : MeasurableSet {z : X' × F | κ' z {x | (x,z.2) ∈ N} ≠ 0} :=
    ((Kernel.measurable_kernel_prodMk_left (κ := κ') (hm hN)) (measurableSet_singleton 0)).compl
  have hs := h _ hN' (by
    have hA : MeasurableSet {q : X × Y | (q.1,ψ' (S q.2)) ∉ N} :=
      ((measurable_fst.prodMk ((hψ.comp hS).comp measurable_snd)) hN).compl
    have a1 := (Measure.ae_comp_iff hA).1 h'
    have g2 := ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le (fibre_ae (μ := ν) hS (A := {z | S z.2 = z.1})
      (measurableSet_eq_fun (hS.comp measurable_snd) measurable_fst) (ae_of_all _ fun x => rfl)))
    filter_upwards [a1,g2] with r e1 e2
    rw [Kernel.parallelComp_apply] at e1
    have e3 := (Measure.ae_prod_iff_ae_ae hA).1 e1
    change ¬(κ' _ _ ≠ 0)
    rw [not_not]
    refine measure_eq_zero_iff_ae_notMem.2 (e3.mono fun x hx => ?_)
    obtain ⟨y,hy1,hy2⟩ := (hx.and e2).exists
    change (x,ψ' r.2) ∉ N
    rw [← hy2]; exact hy1)
  have e : (μ.map T).map φ' = μ.map (φ' ∘ T) := Measure.map_map hφ hT
  have hA : MeasurableSet {z : X' × X | z.1 ∈ B → P.fst.rnDeriv (μ.map (φ' ∘ T)) (φ' z.1) ≠ 0 → P.condKernel (φ' z.1) {f | (z.2,f) ∈ N} = 0} := by
    have m1 : Measurable fun z : X' × X => P.fst.rnDeriv (μ.map (φ' ∘ T)) (φ' z.1) :=
      (Measure.measurable_rnDeriv _ _).comp (hφ.comp measurable_fst)
    have m2 := Kernel.measurable_kernel_prodMk_left (κ := P.condKernel.comap (fun z : X' × X => φ' z.1) (hφ.comp measurable_fst))
      (t := {w | (w.1.2,w.2) ∈ N}) ((measurable_fst.snd.prodMk measurable_snd) hN)
    exact MeasurableSet.imp (measurable_fst hB) (MeasurableSet.imp (m1 (measurableSet_singleton 0)).compl (m2 (measurableSet_singleton 0)))
  refine fibre_ae' hT hA ?_
  rw [← e]
  filter_upwards [hs] with x' hx'
  by_cases hb : x' ∈ B
  swap
  · exact ae_of_all _ fun x h => absurd h hb
  by_cases hg : P.fst.rnDeriv ((μ.map T).map φ') (φ' x') = 0
  · exact ae_of_all _ fun x _ h => absurd hg h
  have h3 : ∀ᵐ f ∂P.condKernel (φ' x'), ∀ᵐ x ∂condDistrib id T μ x', (x,f) ∉ N := by
    refine (measure_eq_zero_iff_ae_notMem.1 (hx' hb hg)).mono fun f hf => ?_
    exact measure_eq_zero_iff_ae_notMem.1 (not_not.1 hf)
  have h4 : MeasurableSet {z : F × X | (z.2,z.1) ∉ N} := (measurable_swap hN).compl
  have h5 := (Measure.ae_ae_comm h4).1 h3
  exact h5.mono fun x hx _ _ => measure_eq_zero_iff_ae_notMem.2 hx

end Lift
end CriticalFK.P1990
