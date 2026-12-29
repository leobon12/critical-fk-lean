import CriticalFK.P467Num
import MoT.S04J1
import MoT.POIA
import MoT.S08LA
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! P467, part 5: a Poisson chain whose objects are independent given their sizes. The objects are the marks `φ p t`, `t` uniform, of a Poisson chain of
sizes (`marks`); so in the canonical list the objects are independent given all sizes and labels (`chain_marks`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467

abbrev I := unitInterval
/-- Independent uniform variables. -/
def unif : Measure (ℕ → I) := Measure.infinitePi fun _ => volume
instance : IsProbabilityMeasure unif := by unfold unif; infer_instance

theorem ae_unif {p : I → Prop} (h : ∀ᵐ t, p t) (n : ℕ) : ∀ᵐ u ∂unif, p (u n) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) n).quasiMeasurePreserving.ae h

theorem int_unif {K : Type} (S : Finset K) (σ : K → ℕ) (hσ : ∀ a ∈ S, ∀ b ∈ S, σ a = σ b → a = b) (g : K → I → ℝ≥0∞) (hg : ∀ k ∈ S, Measurable (g k)) :
    ∫⁻ u, ∏ k ∈ S, g k (u (σ k)) ∂unif = ∏ k ∈ S, ∫⁻ t, g k t := by
  have h0 : iIndepFun (fun (n : ℕ) (u : ℕ → I) => u n) unif := iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I)) (X := fun _ => id) fun _ => measurable_id
  have h1 : iIndepFun (fun (k : S) (u : ℕ → I) => u (σ k.1)) unif :=
    h0.precomp (g := fun k : S => σ k.1) fun a b h => Subtype.ext (hσ a a.2 b b.2 h)
  have h2 : iIndepFun (fun (k : S) (u : ℕ → I) => g k.1 (u (σ k.1))) unif := h1.comp (fun k => g k.1) fun k => hg k.1 k.2
  have h3 := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ h2 fun k => (hg k.1 k.2).comp (measurable_pi_apply _)
  have e : ∀ (f : K → ℝ≥0∞), ∏ k : S, f k.1 = ∏ k ∈ S, f k := fun f => Finset.prod_coe_sort S f
  rw [show ∫⁻ u, ∏ k ∈ S, g k (u (σ k)) ∂unif = _ from (lintegral_congr fun u : ℕ → I => (e fun k => g k (u (σ k))).symm).trans h3, ← e]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h4 := lintegral_map (μ := unif) (hg k.1 k.2) (measurable_pi_apply (σ k.1))
  rw [show unif.map (fun u => u (σ k.1)) = volume from (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) (σ k.1)).map_eq] at h4
  exact h4.symm

/-! ## Marks -/

section
variable {S X : Type} [MeasurableSpace S] [StandardBorelSpace S] [Inhabited S] [MeasurableSpace X] [StandardBorelSpace X] [Inhabited X]

/-- The points with their marks. -/
def att (φ : S × I → X) (q : (ℕ → Option S) × (ℕ → I)) : ℕ → Option X := fun n => (q.1 n).map fun s => φ (s, q.2 n)

omit [StandardBorelSpace S] [Inhabited S] [StandardBorelSpace X] [Inhabited X] in
theorem measurable_att {φ : S × I → X} (hφ : Measurable φ) : Measurable (att φ) := measurable_pi_iff.2 fun n => by
  have h : Measurable fun q : (ℕ → Option S) × (ℕ → I) => (q.1 n).elim (none : Option X) fun s => some (φ (s, q.2 n)) :=
    meas_elim (f := fun x : S × ((ℕ → Option S) × (ℕ → I)) => some (φ (x.1, x.2.2 n))) ((measurable_pi_apply n).comp measurable_fst) measurable_const
      (measurable_some.comp (hφ.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd.snd))))
  convert h using 2 with q
  cases h1 : q.1 n <;> simp [att, h1]

/-- The information of the points. -/
abbrev ptSig (S : Type) [MeasurableSpace S] : MeasurableSpace ((ℕ → Option S) × (ℕ → I)) := MeasurableSpace.comap Prod.fst inferInstance

theorem isPoisson_att (ρ : Measure S) [SigmaFinite ρ] {φ : S × I → X} (hφ : Measurable φ) :
    Lev.IsPoisson (fun q => pointMeasure (att φ q)) ((ρ.prod volume).map φ) ((poissonSeq ρ).prod unif) := by
  have hpm := S04J0.measurable_pointMeasure (X := S)
  let E : ℕ → Set ((ℕ → Option S) × (ℕ → I)) := fun i => {q | (q.1 i).isSome}
  have hle : ptSig S ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  have ms : ∀ i, MeasurableSet {T : ℕ → Option S | (T i).isSome} := fun i => by
    have h2 : Measurable fun o : Option S => o.elim False fun _ => True := S04J0.measurable_elim False measurable_const
    have h3 : {T : ℕ → Option S | (T i).isSome} = {T | (T i).elim False fun _ => True} := by ext T; cases h : T i <;> simp [h]
    rw [h3]; exact measurableSet_setOfPred.2 (h2.comp (measurable_pi_apply i))
  have hE : ∀ i, MeasurableSet[ptSig S] (E i) := fun i => ⟨{T | (T i).isSome}, ms i, rfl⟩
  have hx : ∀ i, Measurable[ptSig S] fun q : (ℕ → Option S) × (ℕ → I) => (q.1 i).elim default id := fun i =>
    Measurable.comp (g := fun T : ℕ → Option S => (T i).elim default id) ((S04J0.measurable_elim (default : S) measurable_id).comp (measurable_pi_apply i))
      (comap_measurable Prod.fst)
  have hP : Lev.IsPoisson (fun q : (ℕ → Option S) × (ℕ → I) => pointMeasure q.1) ρ ((poissonSeq ρ).prod unif) := by
    refine POIA.isPoisson_of_identDistrib (S04J0.isPoisson_poissonSeq ρ) ⟨hpm.aemeasurable, (hpm.comp measurable_fst).aemeasurable, ?_⟩
    have := Measure.map_map (μ := (poissonSeq ρ).prod unif) hpm measurable_fst
    rw [Measure.map_fst_prod, measure_univ, one_smul] at this
    exact this
  have hP' : Lev.IsPoisson (fun q => Measure.sum fun i => (E i).indicator (fun q => Measure.dirac ((q.1 i).elim default id)) q) ρ
      ((poissonSeq ρ).prod unif) := by
    convert hP using 2 with q
    unfold pointMeasure
    congr 1; funext i
    cases h : q.1 i <;> simp [E, indicator, h]
  have hc := POIA.isPoisson_marked (P := (poissonSeq ρ).prod unif) hle (K := Kernel.const S (volume : Measure I)) hE hx (y := fun i q => q.2 i)
    (fun i => (measurable_pi_apply i).comp measurable_snd) hP' ?_
  · rw [Measure.compProd_const] at hc
    have h2 := POIA.isPoisson_map hc hφ
    convert h2 using 2 with q
    rw [Measure.map_sum hφ.aemeasurable]
    unfold pointMeasure
    congr 1; funext i
    cases h : q.1 i with
    | none => simp [E, indicator, h, att]
    | some s => simp [E, indicator, h, att, Measure.map_dirac' hφ]
  · rintro F B hB _ ⟨G, hG, rfl⟩ -
    simp only [Kernel.const_apply]
    have e : (Prod.fst ⁻¹' G ∩ {q : (ℕ → Option S) × (ℕ → I) | ∀ i ∈ F, q.2 i ∈ B i}) = G ×ˢ (F : Set ℕ).pi B := by
      ext q; simp [Set.mem_pi]
    rw [e, setLIntegral_const, Measure.prod_prod, unif, Measure.infinitePi_pi _ fun i _ => hB i]
    have e2 : (Prod.fst ⁻¹' G : Set ((ℕ → Option S) × (ℕ → I))) = G ×ˢ univ := by ext; simp
    rw [e2, Measure.prod_prod, measure_univ, mul_one, mul_comm]

/-- **The points of a Poisson process of marked points.** -/
theorem marks (ρ : Measure S) [SigmaFinite ρ] {φ : S × I → X} (hφ : Measurable φ) {M : Measure X} [SigmaFinite M] (hM : (ρ.prod volume).map φ = M)
    {Q : (ℕ → Option X) → ℝ≥0∞} (hQ : Measurable Q) (hinv : ∀ r s, Sk04.SamePoints r s → Q r = Q s) :
    ∫⁻ r, Q r ∂poissonSeq M = ∫⁻ r, ∫⁻ u, Q (att φ (r, u)) ∂unif ∂poissonSeq ρ := by
  have h1 := (S04J1.law_of_samePoints (measurable_att hφ).aemeasurable (hM ▸ isPoisson_att ρ hφ) hQ hinv).2
  have h2 := congrArg (fun m : Measure ℝ≥0∞ => ∫⁻ x, x ∂m) h1
  have mc : Measurable fun q => Q (att φ q) := hQ.comp (measurable_att hφ)
  rw [lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id mc, lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hQ] at h2
  rw [← h2]
  exact lintegral_prod _ mc.aemeasurable
end

/-! ## Chains -/

theorem same_of_points {X : Type} {r s : RawChain X} (h : Sk04.SamePoints r s) : SameChain r s := by
  obtain ⟨e, h1⟩ := h
  exact ⟨e, fun n => by rw [h1 n], fun m n => by rw [h1 m, h1 n]⟩

theorem points_upTo {X : Type} (u : ℝ) {r s : RawChain X} (h : Sk04.SamePoints r s) : Sk04.SamePoints (S41.upTo u r) (S41.upTo u s) := by
  have e : ∀ t : RawChain X, S41.upTo u t = fun n => (t n).elim none fun p => if p.1 ≤ u then some p else none := fun t => by
    funext n
    unfold S41.upTo lab
    cases h : t n <;> simp [h]
  rw [e, e]
  obtain ⟨e, h1⟩ := h
  have g : ∀ {t : RawChain X} {n : ℕ} (hn : (t n).isSome), t n = some ((t n).get hn) := fun hn => (Option.some_get hn).symm
  have key : ∀ n : {n // (r n).isSome}, (r n) = s (e n) := fun n => by rw [g n.2, h1 n, ← g (e n).2]
  have sub : ∀ {t : RawChain X} {n : ℕ}, ((t n).elim none fun p => if p.1 ≤ u then some p else none).isSome → (t n).isSome := fun {t n} h => by
    cases h' : t n with
    | none => rw [h'] at h; exact h
    | some p => rfl
  refine ⟨⟨fun n => ⟨(e ⟨n.1, sub n.2⟩).1, by show ((s _).elim none _).isSome; rw [← key]; exact n.2⟩, fun n => ⟨(e.symm ⟨n.1, sub n.2⟩).1, by show ((r _).elim none _).isSome; rw [key, Equiv.apply_symm_apply]; exact n.2⟩,
    fun n => Subtype.ext (by simp), fun n => Subtype.ext (by simp)⟩, fun n => ?_⟩
  have := key ⟨n.1, sub n.2⟩
  simp only [Equiv.coe_fn_mk]
  congr 1
  simp only [this]

section
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Inhabited X] {ρ : Measure (ℝ × ℝ)} [SigmaFinite ρ] {φ : (ℝ × ℝ) × I → X}
  {ℓ : X → ℝ≥0∞} {sl : X → ℝ × ℝ} {lam : ℝ × ℝ → ℝ≥0∞}

omit [StandardBorelSpace X] [Inhabited X] [SigmaFinite ρ] in
/-- The canonical list for fixed sizes: the objects are the marks of different points. -/
theorem fixed_sizes (hφ : Measurable φ) {r₀ : RawChain (ℝ × ℝ)}
    (h0 : ∀ n q, r₀ n = some q → ∀ᵐ t, sl (φ (q.2, t)) = q.2 ∧ ℓ (φ (q.2, t)) = lam q.2) (H : (ℕ → Option (ℝ × (ℝ × ℝ))) → ℝ≥0∞) (S : Finset ℕ)
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    ∫⁻ u, H ((cl ℓ fun n => (r₀ n).map fun q => (q.1, φ (q.2, u n))).map sl) *
        ∏ k ∈ S, ((cl ℓ fun n => (r₀ n).map fun q => (q.1, φ (q.2, u n))) k).elim 1 (fun q => f k q.2) ∂unif =
      ∫⁻ u, H ((cl ℓ fun n => (r₀ n).map fun q => (q.1, φ (q.2, u n))).map sl) *
        ∏ k ∈ S, ((cl ℓ fun n => (r₀ n).map fun q => (q.1, φ (q.2, u n))) k).elim 1 (fun q => ∫⁻ t, f k (φ (sl q.2, t))) ∂unif := by
  let r₁ : RawChain ((ℝ × ℝ) × ℕ) := fun n => (r₀ n).map fun q => (q.1, (q.2, n))
  let ℓ₁ : (ℝ × ℝ) × ℕ → ℝ≥0∞ := fun q => lam q.1
  let c := cl ℓ₁ r₁
  have h1 : ∀ᵐ u ∂unif, ∀ n q, r₀ n = some q → sl (φ (q.2, u n)) = q.2 ∧ ℓ (φ (q.2, u n)) = lam q.2 := by
    refine ae_all_iff.2 fun n => ?_
    cases h : r₀ n with
    | none => simp
    | some q => exact (ae_unif (h0 n q h) n).mono fun u hu q' hq' => by cases hq'; exact hu
  have r1 : ∀ {n q}, r₁ n = some q → ∃ p, r₀ n = some (q.1, p) ∧ q.2 = (p, n) := fun {n q} h => by
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.1 (show (r₀ n).map (fun q => (q.1, (q.2, n))) = some q from h)
    exact ⟨q'.2, hq', rfl⟩
  have h2 : ∀ᵐ u ∂unif, cl ℓ (fun n => (r₀ n).map fun q => (q.1, φ (q.2, u n))) = c.map fun q => φ (q.1, u q.2) := by
    filter_upwards [h1] with u hu
    rw [show (fun n => (r₀ n).map fun q => (q.1, φ (q.2, u n))) = r₁.map fun q => φ (q.1, u q.2) from by
      funext n; cases h : r₀ n <;> simp [r₁, RawChain.map, h]]
    refine cl_map fun n q hq => ?_
    obtain ⟨p, hp, e⟩ := r1 hq
    rw [e]; exact (hu n _ hp).2
  have ci : ∀ {k q}, c k = some q → ∃ n p u, r₀ n = some (u, p) ∧ q.2 = (p, n) ∧ At ℓ₁ r₁ k n := fun {k q} h => by
    obtain ⟨n, q', hq', ha, -, rfl⟩ := cl_some h
    obtain ⟨p, hp, e⟩ := r1 hq'
    exact ⟨n, p, _, hp, e, ha⟩
  have h3 : ∀ᵐ u ∂unif, ∀ k q, c k = some q → sl (φ (q.2.1, u q.2.2)) = q.2.1 := by
    filter_upwards [h1] with u hu k q hq
    obtain ⟨n, p, v, hp, e, -⟩ := ci hq
    rw [e]; exact (hu n _ hp).1
  let L : ℕ → Option (ℝ × (ℝ × ℝ)) := fun k => (c k).map fun q => (q.1, q.2.1)
  have h4 : ∀ᵐ u ∂unif, (cl ℓ fun n => (r₀ n).map fun q => (q.1, φ (q.2, u n))).map sl = L := by
    filter_upwards [h2, h3] with u e hu
    rw [e]; funext k
    show ((c k).map fun q => (q.1, φ (q.2.1, u q.2.2))).map (fun q => (q.1, sl q.2)) = (c k).map _
    cases h : c k with
    | none => rfl
    | some q => simp only [Option.map_some, hu k q h]
  have elim_c : ∀ (u : ℕ → I) k (g : ℝ × X → ℝ≥0∞), (c.map (fun q => φ (q.1, u q.2)) k).elim 1 g = (c k).elim 1 fun q => g (q.1, φ (q.2.1, u q.2.2)) :=
    fun u k g => elim_map _ _
  -- the integral over the marks
  have key : ∫⁻ u, ∏ k ∈ S, (c k).elim 1 (fun q => f k (φ (q.2.1, u q.2.2))) ∂unif = ∏ k ∈ S, (c k).elim 1 fun q => ∫⁻ t, f k (φ (q.2.1, t)) := by
    let S' := S.filter fun k => (c k).isSome
    let σ : ℕ → ℕ := fun k => (c k).elim 0 fun q => q.2.2
    let g : ℕ → I → ℝ≥0∞ := fun k t => (c k).elim 1 fun q => f k (φ (q.2.1, t))
    have cut : ∀ a : ℕ → ℝ≥0∞, (∀ k, c k = none → a k = 1) → ∏ k ∈ S, a k = ∏ k ∈ S', a k := fun a ha => by
      refine (Finset.prod_filter_of_ne fun k _ hk => ?_).symm
      by_contra h
      exact hk (ha k (by simpa using h))
    rw [cut _ fun k hk => by rw [hk]; rfl]
    have hσ : ∀ a ∈ S', ∀ b ∈ S', σ a = σ b → a = b := fun a ha b hb hab => by
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 ha).2
      obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hb).2
      obtain ⟨n, p, v, hp, e, h5⟩ := ci hq
      obtain ⟨n', p', v', hp', e', h5'⟩ := ci hq'
      have : n = n' := by simpa [σ, hq, hq', e, e'] using hab
      subst this
      obtain ⟨x, hx, h6⟩ := h5.ex
      obtain ⟨x', hx', h6'⟩ := h5'.ex
      rw [hx] at hx'; cases hx'
      rw [h6] at h6'; exact_mod_cast h6'
    have hg : ∀ k ∈ S', Measurable (g k) := fun k _ => by
      show Measurable fun t => (c k).elim 1 fun q => f k (φ (q.2.1, t))
      cases c k with
      | none => exact measurable_const
      | some q => exact (hf k).comp (hφ.comp (measurable_const.prodMk measurable_id))
    have h5 := int_unif S' σ hσ g hg
    rw [show ∫⁻ u, ∏ k ∈ S, (c k).elim 1 (fun q => f k (φ (q.2.1, u q.2.2))) ∂unif = ∫⁻ u, ∏ k ∈ S', g k (u (σ k)) ∂unif from
      lintegral_congr fun u => by
        rw [cut _ fun k hk => by rw [hk]; rfl]
        refine Finset.prod_congr rfl fun k _ => ?_
        show _ = (c k).elim 1 fun q => f k (φ (q.2.1, u ((c k).elim 0 fun q => q.2.2)))
        cases c k <;> rfl, h5]
    refine Finset.prod_congr rfl fun k _ => ?_
    show ∫⁻ t, (c k).elim 1 (fun q => f k (φ (q.2.1, t))) = _
    cases c k with
    | none => simp
    | some q => rfl
  have mL : Measurable fun u : ℕ → I => ∏ k ∈ S, (c k).elim 1 (fun q => f k (φ (q.2.1, u q.2.2))) := Finset.measurable_fun_prod _ fun k _ => by
    cases c k with
    | none => exact measurable_const
    | some q => exact (hf k).comp (hφ.comp (measurable_const.prodMk (measurable_pi_apply _)))
  calc _ = ∫⁻ u, H L * ∏ k ∈ S, (c k).elim 1 (fun q => f k (φ (q.2.1, u q.2.2))) ∂unif := by
        refine lintegral_congr_ae ?_
        filter_upwards [h2, h4] with u e e'
        rw [e', e]; simp only [elim_c]
    _ = ∫⁻ u, H L * ∏ k ∈ S, (c k).elim 1 (fun q => ∫⁻ t, f k (φ (q.2.1, t))) ∂unif := by
        rw [lintegral_const_mul _ mL, key, lintegral_const, measure_univ, mul_one]
    _ = _ := by
        refine (lintegral_congr_ae ?_).symm
        filter_upwards [h2, h3, h4] with u e e3 e'
        rw [e', e]; simp only [elim_c]
        refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
        exact elim_congr fun q hq => by rw [e3 k q hq]

/-- **In the canonical list of a Poisson chain the objects are independent given all sizes.** -/
theorem chain_marks (hφ : Measurable φ) {M : Measure X} [SigmaFinite M] (hM : (ρ.prod volume).map φ = M) (hℓ : Measurable ℓ) (hsl : Measurable sl)
    (hs : ∀ᵐ p ∂ρ, ∀ᵐ t, sl (φ (p, t)) = p ∧ ℓ (φ (p, t)) = lam p) (u : ℝ) {H : (ℕ → Option (ℝ × (ℝ × ℝ))) → ℝ≥0∞} (hH : Measurable H) (S : Finset ℕ)
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    ∫⁻ r, H ((cl ℓ (S41.upTo u r)).map sl) * ∏ k ∈ S, (cl ℓ (S41.upTo u r) k).elim 1 (fun q => f k q.2) ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod M) =
      ∫⁻ r, H ((cl ℓ (S41.upTo u r)).map sl) * ∏ k ∈ S, (cl ℓ (S41.upTo u r) k).elim 1 (fun q => ∫⁻ t, f k (φ (sl q.2, t)))
        ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod M) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let Φ : (ℝ × (ℝ × ℝ)) × I → ℝ × X := fun q => (q.1.1, φ (q.1.2, q.2))
  have hΦ : Measurable Φ := measurable_fst.fst.prodMk (hφ.comp (measurable_fst.snd.prodMk measurable_snd))
  have hM' : ((ν.prod ρ).prod volume).map Φ = ν.prod M := by
    have e : Φ = (Prod.map id φ) ∘ MeasurableEquiv.prodAssoc := rfl
    rw [e, ← Measure.map_map (measurable_id.prodMap hφ) MeasurableEquiv.prodAssoc.measurable, (measurePreserving_prodAssoc ν ρ volume).map_eq,
      ← Measure.map_prod_map _ _ measurable_id hφ, Measure.map_id, hM]
  have mu : Measurable fun r : RawChain X => S41.upTo u r := measurable_pi_iff.2 fun n => by
    have h : Measurable fun r : RawChain X => (r n).elim (none : Option (ℝ × X)) fun p => if p.1 ≤ u then some p else none :=
      (S04J0.measurable_elim (none : Option (ℝ × X)) (Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_some measurable_const)).comp
        (measurable_pi_apply n)
    convert h using 2 with r
    unfold S41.upTo lab
    cases h1 : r n <;> simp [h1]
  have mc : Measurable fun r : RawChain X => cl ℓ (S41.upTo u r) := (measurable_cl hℓ).comp mu
  have mH : Measurable fun r : RawChain X => H ((cl ℓ (S41.upTo u r)).map sl) := hH.comp ((RawChain.measurable_map hsl).comp mc)
  have mh : ∀ k, Measurable fun p : X => ∫⁻ t, f k (φ (sl p, t)) := fun k =>
    ((hf k).comp (hφ.comp ((hsl.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  have mt : ∀ g : ℕ → X → ℝ≥0∞, (∀ k, Measurable (g k)) →
      Measurable fun r : RawChain X => H ((cl ℓ (S41.upTo u r)).map sl) * ∏ k ∈ S, (cl ℓ (S41.upTo u r) k).elim 1 fun q => g k q.2 := fun g hg =>
    mH.mul (Finset.measurable_fun_prod _ fun k _ => (S04J0.measurable_elim (1 : ℝ≥0∞) ((hg k).comp measurable_snd)).comp ((measurable_pi_apply k).comp mc))
  have inv : ∀ g : ℕ → X → ℝ≥0∞, ∀ r s : RawChain X, Sk04.SamePoints r s → H ((cl ℓ (S41.upTo u r)).map sl) * ∏ k ∈ S, (cl ℓ (S41.upTo u r) k).elim 1 (fun q => g k q.2) =
      H ((cl ℓ (S41.upTo u s)).map sl) * ∏ k ∈ S, (cl ℓ (S41.upTo u s) k).elim 1 fun q => g k q.2 := fun g r s h => by
    rw [cl_same (same_of_points (points_upTo u h))]
  rw [marks (ν.prod ρ) hΦ hM' (mt f hf) (inv f), marks (ν.prod ρ) hΦ hM' (mt _ mh) (inv fun k p => ∫⁻ t, f k (φ (sl p, t)))]
  refine lintegral_congr_ae ?_
  have h0 : ∀ᵐ r ∂poissonSeq (ν.prod ρ), ∀ n q, r n = some q → ∀ᵐ t, sl (φ (q.2, t)) = q.2 ∧ ℓ (φ (q.2, t)) = lam q.2 :=
    S08L.ae_poissonSeq (Measure.quasiMeasurePreserving_snd.ae hs)
  filter_upwards [h0] with r hr
  have e : ∀ v : ℕ → I, S41.upTo u (att Φ (r, v)) = fun n => (S41.upTo u r n).map fun q => (q.1, φ (q.2, v n)) := fun v => by
    funext n
    unfold S41.upTo lab att
    cases h : r n with
    | none => simp [h]
    | some q => simp only [Option.map_some, Option.getD_some, h, Φ]; split_ifs <;> rfl
  simp only [e]
  refine fixed_sizes hφ (r₀ := S41.upTo u r) (fun n q hq => hr n q ?_) H S hf
  unfold S41.upTo at hq
  split_ifs at hq
  exact hq
end

end CriticalFK.P467
