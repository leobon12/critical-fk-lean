import CriticalFK.P1815Split
import CriticalFK.P1759Law
import Mathlib.Probability.Kernel.Representation

/-! P1815, part 3: **one uniform seed for one level.** `uniform_kernel`: a random element c with a given conditional law is a function of its conditions and of a uniform seed s which is independent of the
conditions; H is the law of s given c. `TBlock A`: the list in a window from the list in its part A. `SBlock A`: a point of a window, if it is not in the part A. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815

abbrev lam : Measure ℝ := I01.seedLaw

instance : IsProbabilityMeasure lam := P1759.seedLaw_prob

/-- A real seed as a point of the unit interval. -/
def toI (s : ℝ) : unitInterval := projIcc 0 1 zero_le_one s
theorem toI_meas : Measurable toI := (continuous_projIcc (h := zero_le_one)).measurable
theorem toI_law : lam.map toI = (volume : Measure unitInterval) := by
  have h1 : lam = (volume : Measure unitInterval).map ((↑) : unitInterval → ℝ) := by
    rw [show (volume : Measure unitInterval) = Measure.comap (↑) (volume : Measure ℝ) from rfl, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap, Subtype.range_coe]
    exact Measure.restrict_congr_set Ico_ae_eq_Icc
  rw [h1, Measure.map_map toI_meas measurable_subtype_coe]
  have : toI ∘ ((↑) : unitInterval → ℝ) = id := funext fun x => projIcc_val zero_le_one x
  rw [this, Measure.map_id]

section Uniform
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace.CountablyGenerated Y]

theorem uniform_kernel (η : Kernel X (Y × Z)) [IsMarkovKernel η] :
    ∃ (H : Kernel ((X × Y) × Z) ℝ) (F : (X × Y) × ℝ → Z), IsMarkovKernel H ∧ Measurable F ∧
      (∀ (a : X) (g : Y → ℝ≥0∞), Measurable g → ∀ C, MeasurableSet C → ∫⁻ r, g r.1 * H ((a,r.1),r.2) C ∂η a = lam C * ∫⁻ r, g r.1 ∂η a) ∧
      ∀ a, ∀ᵐ r ∂η a, ∀ᵐ s ∂H ((a,r.1),r.2), F ((a,r.1),s) = r.2 := by
  let κ := η.condKernel
  obtain ⟨f,hf,hfκ⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  let F : (X × Y) × ℝ → Z := fun t => f t.1 (toI t.2)
  have mF : Measurable F := hf.comp (measurable_fst.prodMk (toI_meas.comp measurable_snd))
  let J : Kernel (X × Y) (Z × ℝ) := (Kernel.id ×ₖ Kernel.const (X × Y) lam).map fun t => (F t,t.2)
  have mFp : Measurable fun t : (X × Y) × ℝ => (F t,t.2) := mF.prodMk measurable_snd
  have iJ : IsMarkovKernel J := Kernel.IsMarkovKernel.map _ mFp
  have eJ : ∀ t, J t = lam.map fun s => (F (t,s),s) := fun t => by
    change ((Kernel.id ×ₖ Kernel.const (X × Y) lam).map _) t = _
    rw [Kernel.map_apply _ mFp, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod, Measure.map_map mFp measurable_prodMk_left]
    rfl
  have mFt : ∀ t, Measurable fun s : ℝ => F (t,s) := fun t => mF.comp measurable_prodMk_left
  have mP : ∀ t, Measurable fun s : ℝ => (F (t,s),s) := fun t => (mFt t).prodMk measurable_id
  have eκ : ∀ t, J.fst t = κ t := fun t => by
    rw [Kernel.fst_apply, eJ, Measure.map_map measurable_fst (mP t), ← hfκ t, ← toI_law, Measure.map_map (hf.of_uncurry_left (x := t)) toI_meas]
    rfl
  let H := J.condKernel
  have hJ : ∀ t (φ : Z × ℝ → ℝ≥0∞), Measurable φ → ∫⁻ z, ∫⁻ s, φ (z,s) ∂H (t,z) ∂κ t = ∫⁻ s, φ (F (t,s),s) ∂lam := fun t φ hφ => by
    have h1 : ∫⁻ w, φ w ∂J t = ∫⁻ s, φ (F (t,s),s) ∂lam := by rw [eJ, lintegral_map hφ (mP t)]
    rw [← h1]
    have h2 := J.disintegrate J.condKernel
    conv_rhs => rw [← h2]
    rw [Kernel.lintegral_compProd _ _ _ hφ, eκ]
  refine ⟨H,F,inferInstance,mF,fun a g hg C hC => ?_,fun a => ?_⟩
  · have mH : Measurable fun r : Y × Z => H ((a,r.1),r.2) C := (H.measurable_coe hC).comp (by fun_prop)
    have h1 := η.disintegrate η.condKernel
    have key : ∀ ψ : Y × Z → ℝ≥0∞, Measurable ψ → ∫⁻ r, ψ r ∂η a = ∫⁻ y, ∫⁻ z, ψ (y,z) ∂κ (a,y) ∂η.fst a := fun ψ hψ => by
      conv_lhs => rw [← h1]
      exact Kernel.lintegral_compProd _ _ _ hψ
    have mg : Measurable fun r : Y × Z => g r.1 := hg.comp measurable_fst
    have mgH : Measurable fun r : Y × Z => g r.1 * H ((a,r.1),r.2) C := mg.mul mH
    rw [key _ mgH, key _ mg, ← lintegral_const_mul]
    · refine lintegral_congr fun y => ?_
      have m1 : Measurable fun z : Z => H ((a,y),z) C := mH.comp measurable_prodMk_left
      change ∫⁻ z, g y * H ((a,y),z) C ∂κ (a,y) = lam C * ∫⁻ _, g y ∂κ (a,y)
      rw [lintegral_const_mul _ m1, lintegral_const, measure_univ, mul_one, mul_comm]
      congr 1
      have h3 := hJ (a,y) (fun w => C.indicator 1 w.2) ((measurable_one.indicator hC).comp measurable_snd)
      simpa [lintegral_indicator_one hC] using h3
    · exact Measurable.lintegral_kernel_prod_right' (κ := κ.comap (Prod.mk a) measurable_prodMk_left) mg
  · have mE : MeasurableSet {r : ((X × Y) × Z) × ℝ | F (r.1.1,r.2) = r.1.2}ᶜ := (measurableSet_eq_fun (mF.comp (by fun_prop)) measurable_fst.snd).compl
    let φ : ((X × Y) × Z) × ℝ → ℝ≥0∞ := {r : ((X × Y) × Z) × ℝ | F (r.1.1,r.2) = r.1.2}ᶜ.indicator 1
    have mφ : Measurable φ := measurable_one.indicator mE
    have h1 := η.disintegrate η.condKernel
    have mψ : Measurable fun w : (X × Y) × Z => ∫⁻ s, φ (w,s) ∂H w := mφ.lintegral_kernel_prod_right'
    have h2 : ∫⁻ r : Y × Z, ∫⁻ s, φ (((a,r.1),r.2),s) ∂H ((a,r.1),r.2) ∂η a = 0 := by
      have m2 : Measurable fun r : Y × Z => ∫⁻ s, φ (((a,r.1),r.2),s) ∂H ((a,r.1),r.2) := mψ.comp (by fun_prop : Measurable fun r : Y × Z => ((a,r.1),r.2))
      conv_lhs => rw [← h1]
      rw [Kernel.lintegral_compProd _ _ _ m2]
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      have h3 := hJ (a,y) (fun w => φ (((a,y),w.1),w.2)) (mφ.comp (by fun_prop))
      refine h3.trans ((lintegral_congr fun s => ?_).trans lintegral_zero)
      exact indicator_of_notMem (fun h => (show ¬_ from h) rfl) _
    have m2 : Measurable fun r : Y × Z => ∫⁻ s, φ (((a,r.1),r.2),s) ∂H ((a,r.1),r.2) := mψ.comp (by fun_prop : Measurable fun r : Y × Z => ((a,r.1),r.2))
    filter_upwards [(lintegral_eq_zero_iff m2).1 h2] with r hr
    have m3 : Measurable fun s : ℝ => φ (((a,r.1),r.2),s) := mφ.comp measurable_prodMk_left
    filter_upwards [(lintegral_eq_zero_iff m3).1 hr] with s hs
    by_contra hn
    have : φ (((a,r.1),r.2),s) = 1 := indicator_of_mem (show _ ∈ _ from hn) _
    simp [this] at hs

end Uniform

/-! ### Blocks -/

variable {S : Type} [MeasurableSpace S] [StandardBorelSpace S] (e₀ : S)

/-- Normalized. -/
abbrev nrm (π : Measure S) : Measure S := S11.seedLaw e₀ π
/-- Independent points by π, as a list. -/
def lists (π : Measure S) : Measure (Lst S) := (Measure.infinitePi fun _ : ℕ => nrm e₀ π).map code

omit [StandardBorelSpace S] in
theorem nrm_meas : Measurable (nrm e₀) := P227.measurable_seedLaw e₀ measurable_id

instance (π : Measure S) : IsProbabilityMeasure (nrm e₀ π) := P227.seed_prob e₀ π
instance (π : Measure S) : IsProbabilityMeasure (lists e₀ π) := (Measure.isProbabilityMeasure_map_iff code_meas.aemeasurable).2 inferInstance

omit [StandardBorelSpace S] in
theorem lists_meas : Measurable (lists e₀) :=
  (Measure.measurable_map _ code_meas).comp (P227.measurable_infinitePi (ν := fun (_ : ℕ) π => nrm e₀ π) (fun _ => nrm_meas e₀) fun _ _ => inferInstance)

omit [StandardBorelSpace S] in
theorem nrm_cond {ν : Measure S} [IsFiniteMeasure ν] {B : Set S} (h0 : ν B ≠ 0) : (nrm e₀ ν)[|B] = nrm e₀ (ν.restrict B) ∧ nrm e₀ ν B ≠ 0 := by
  have h1 : ν univ ≠ 0 := fun h => h0 (measure_mono_null (subset_univ _) h)
  have h2 := measure_ne_top ν univ
  have e1 : nrm e₀ ν = (ν univ)⁻¹ • ν := ite_eq_left ⟨pos_iff_ne_zero.2 h1,h2.lt_top⟩
  have h3 := measure_ne_top ν B
  have e2 : nrm e₀ (ν.restrict B) = (ν B)⁻¹ • ν.restrict B := by
    have : nrm e₀ (ν.restrict B) = S11.lengthSampling (ν.restrict B) := ite_eq_left (by rw [Measure.restrict_apply_univ]; exact ⟨pos_iff_ne_zero.2 h0,h3.lt_top⟩)
    rw [this, S11.lengthSampling, Measure.restrict_apply_univ]
  have h4 : (ν univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 h2
  have h5 : (ν univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h1
  refine ⟨?_,by rw [e1, Measure.smul_apply, smul_eq_mul]; exact mul_ne_zero h4 h0⟩
  rw [e2, e1]
  unfold ProbabilityTheory.cond
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_smul, smul_smul, ENNReal.mul_inv (Or.inl h4) (Or.inl h5), mul_right_comm, inv_inv, ENNReal.mul_inv_cancel h1 h2, one_mul]

/-- The seed for the list in a window with length π, given the list in the part A. -/
structure TBlock (A : Set S) where
  H : Kernel ((Measure S × Lst S) × Lst S) ℝ
  F : (Measure S × Lst S) × ℝ → Lst S
  markov : IsMarkovKernel H
  meas : Measurable F
  free : ∀ (π : Measure S) (g : Lst S → ℝ≥0∞), Measurable g → ∀ C, MeasurableSet C →
    ∫⁻ l, g (sub e₀ A l) * H ((π,sub e₀ A l),l) C ∂lists e₀ π = lam C * ∫⁻ l, g (sub e₀ A l) ∂lists e₀ π
  read : ∀ π, ∀ᵐ l ∂lists e₀ π, ∀ᵐ s ∂H ((π,sub e₀ A l),l), F ((π,sub e₀ A l),s) = l

/-- The window without its part A. -/
def shell (A : Set S) (x : S) : Bool × S := if x ∈ A then (false,e₀) else (true,x)

/-- The seed for a point in a window with length π, which says nothing more than "in A" if it lies there. -/
structure SBlock (A : Set S) where
  H : Kernel (Measure S × S) ℝ
  F : Measure S × ℝ → Bool × S
  markov : IsMarkovKernel H
  meas : Measurable F
  free : ∀ (π : Measure S) (C : Set ℝ), MeasurableSet C → ∫⁻ x, H (π,x) C ∂nrm e₀ π = lam C
  read : ∀ π, ∀ᵐ x ∂nrm e₀ π, ∀ᵐ s ∂H (π,x), F (π,s) = shell e₀ A x
  flat : ∀ π, ∀ x ∈ A, ∀ y ∈ A, H (π,x) = H (π,y)

theorem tblock_exists {A : Set S} (hA : MeasurableSet A) : Nonempty (TBlock e₀ A) := by
  have ne : Nonempty (Lst S) := ⟨fun _ => (false,e₀)⟩
  have m : Measurable fun l : Lst S => (sub e₀ A l,l) := (sub_meas e₀ hA).prodMk measurable_id
  let η₀ : Kernel (Measure S) (Lst S) := ⟨lists e₀,lists_meas e₀⟩
  have i0 : IsMarkovKernel η₀ := ⟨fun π => by change IsProbabilityMeasure (lists e₀ π); infer_instance⟩
  have i1 : IsMarkovKernel (η₀.map fun l => (sub e₀ A l,l)) := Kernel.IsMarkovKernel.map _ m
  obtain ⟨H,F,h1,mF,h3,h4⟩ := uniform_kernel (η₀.map fun l => (sub e₀ A l,l))
  have e : ∀ π, (η₀.map fun l => (sub e₀ A l,l)) π = (lists e₀ π).map fun l => (sub e₀ A l,l) := fun π => Kernel.map_apply _ m _
  refine ⟨⟨H,F,h1,mF,fun π g hg C hC => ?_,fun π => ?_⟩⟩
  · have h := h3 π g hg C hC
    have mH : Measurable fun r : Lst S × Lst S => H ((π,r.1),r.2) C := (H.measurable_coe hC).comp (by fun_prop)
    have mg : Measurable fun r : Lst S × Lst S => g r.1 := hg.comp measurable_fst
    have mgH : Measurable fun r : Lst S × Lst S => g r.1 * H ((π,r.1),r.2) C := mg.mul mH
    rw [e, lintegral_map mgH m, lintegral_map mg m] at h
    exact h
  · have h := h4 π
    rw [e] at h
    exact ae_of_ae_map m.aemeasurable h

omit [StandardBorelSpace S] in
theorem shell_meas {A : Set S} (hA : MeasurableSet A) : Measurable (shell e₀ A) := Measurable.ite hA measurable_const (measurable_const.prodMk measurable_id)

theorem sblock_exists {A : Set S} (hA : MeasurableSet A) : Nonempty (SBlock e₀ A) := by
  have ne : Nonempty (Bool × S) := ⟨(false,e₀)⟩
  have m : Measurable fun x : S => ((),shell e₀ A x) := measurable_const.prodMk (shell_meas e₀ hA)
  let η₀ : Kernel (Measure S) S := ⟨nrm e₀,nrm_meas e₀⟩
  have i0 : IsMarkovKernel η₀ := ⟨fun π => by change IsProbabilityMeasure (nrm e₀ π); infer_instance⟩
  have i1 : IsMarkovKernel (η₀.map fun x => ((),shell e₀ A x)) := Kernel.IsMarkovKernel.map _ m
  obtain ⟨H,F,h1,mF,h3,h4⟩ := uniform_kernel (η₀.map fun x => ((),shell e₀ A x))
  have e : ∀ π, (η₀.map fun x => ((),shell e₀ A x)) π = (nrm e₀ π).map fun x => ((),shell e₀ A x) := fun π => Kernel.map_apply _ m _
  have mk : Measurable fun r : Measure S × S => ((r.1,()),shell e₀ A r.2) := by have := shell_meas e₀ hA; fun_prop
  refine ⟨⟨H.comap (fun r => ((r.1,()),shell e₀ A r.2)) mk,fun r => F ((r.1,()),r.2),inferInstance,mF.comp (by fun_prop),fun π C hC => ?_,fun π => ?_,fun π x hx y hy => ?_⟩⟩
  · have h := h3 π (fun _ => 1) measurable_const C hC
    have mH : Measurable fun r : Unit × (Bool × S) => H ((π,r.1),r.2) C := (H.measurable_coe hC).comp (by fun_prop)
    simp only [one_mul] at h
    rw [e, lintegral_map mH m, lintegral_const, measure_univ, mul_one, mul_one] at h
    simpa only [Kernel.comap_apply] using h
  · have h := h4 π
    rw [e] at h
    simpa [Kernel.comap_apply] using ae_of_ae_map m.aemeasurable h
  · rw [Kernel.comap_apply, Kernel.comap_apply]; simp [shell, hx, hy]

end CriticalFK.P1815
#print axioms CriticalFK.P1815.tblock_exists
#print axioms CriticalFK.P1815.sblock_exists
