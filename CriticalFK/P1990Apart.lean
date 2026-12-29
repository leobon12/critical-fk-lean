import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.CondDistrib

/-! P1990, part 8: two abstract facts on conditional laws. (1) If (h,(J,m)) is, up to null sets, a pair of independent samples h and (J,m), then the law of m given (h,J) and
the law of m given J have the same null sets (`apart_left`, `apart_right`). (2) A map ζ which moves J by an invertible map g moves the conditional law of m given J
(`moved_kernels`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P1990
variable {H A C : Type} [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]

def assoc (e : H × (A × C)) : (H × A) × C := ((e.1,e.2.1),e.2.2)
omit [StandardBorelSpace C] [Nonempty C] in
theorem assoc_measurable : Measurable (assoc (H := H) (A := A) (C := C)) := by unfold assoc; fun_prop

theorem assoc_prod (M : Measure H) [IsFiniteMeasure M] (Q : Measure (A × C)) [IsFiniteMeasure Q] :
    (M.prod Q).map assoc = (M.prod Q.fst) ⊗ₘ (Q.condKernel.comap Prod.snd measurable_snd : Kernel (H × A) C) := by
  ext N hN
  have h1 : M.prod Q = M.prod (Q.fst ⊗ₘ Q.condKernel) := by rw [Q.disintegrate Q.condKernel]
  let κ' : Kernel (H × A) C := Q.condKernel.comap Prod.snd measurable_snd
  have m1 : Measurable fun f : H × A => κ' f (Prod.mk f ⁻¹' N) := Kernel.measurable_kernel_prodMk_left hN
  rw [Measure.map_apply assoc_measurable hN, h1, Measure.prod_apply (assoc_measurable hN), Measure.compProd_apply hN, lintegral_prod _ m1.aemeasurable]
  refine lintegral_congr fun h => ?_
  rw [Measure.compProd_apply (measurable_prodMk_left (assoc_measurable hN))]
  rfl

variable [MeasurableSpace.CountablyGenerated C] {L : Measure (H × (A × C))} [IsFiniteMeasure L] {F : Measure (H × A)} [IsFiniteMeasure F] {K : Kernel (H × A) C} [IsMarkovKernel K]
  {M : Measure H} [IsFiniteMeasure M] {Q : Measure (A × C)} [IsFiniteMeasure Q]

theorem apart_left (hL : L.map assoc = F ⊗ₘ K) (h : L ≪ M.prod Q) : ∀ᵐ f ∂F, K f ≪ Q.condKernel f.2 := by
  have h1 := h.map (assoc_measurable (H := H) (A := A) (C := C))
  rw [hL, assoc_prod] at h1
  exact h1.kernel_of_compProd

theorem apart_right (hL : L.map assoc = F ⊗ₘ K) (h : L ≪ M.prod Q) (h' : M.prod Q ≪ L) : ∀ᵐ f ∂F, Q.condKernel f.2 ≪ K f := by
  have h1 := h'.map (assoc_measurable (H := H) (A := A) (C := C))
  have h2 := h.map (assoc_measurable (H := H) (A := A) (C := C))
  rw [hL, assoc_prod] at h1 h2
  have h3 := h1.kernel_of_compProd
  have h4 : F ≪ M.prod Q.fst := by
    have := h2.map (measurable_fst (α := H × A) (β := C))
    rwa [show (F ⊗ₘ K).map Prod.fst = F from Measure.fst_compProd _ _, show ((M.prod Q.fst) ⊗ₘ (Q.condKernel.comap Prod.snd measurable_snd : Kernel (H × A) C)).map Prod.fst = _ from
      Measure.fst_compProd _ _] at this
  exact h4.ae_le h3

theorem moved_kernels {Q Q' : Measure (A × C)} [IsFiniteMeasure Q] [IsFiniteMeasure Q'] {g g' : A → A} (hg : Measurable g) (hg' : Measurable g') (h1 : ∀ a, g' (g a) = a)
    (h2 : ∀ a, g (g' a) = a) {ζ : A × C → A × C} (hζ : Measurable ζ) (he : ∀ᵐ m ∂Q, (ζ m).1 = g m.1) (h : Q.map ζ ≪ Q') :
    ∀ᵐ a ∂Q.fst, (Q.condKernel a).map (fun c => (ζ (a,c)).2) ≪ Q'.condKernel (g a) := by
  let ξ : A × C → C := fun m => (ζ m).2
  have mξ : Measurable ξ := hζ.snd
  let k : Kernel A C := (Kernel.id ×ₖ Q.condKernel).map ξ
  have ek : ∀ a, k a = (Q.condKernel a).map fun c => (ζ (a,c)).2 := fun a => by
    simp only [k]
    rw [Kernel.map_apply _ mξ, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map mξ measurable_prodMk_left]
    rfl
  have ik : IsMarkovKernel k := Kernel.IsMarkovKernel.map _ mξ
  let G : A × C → A × C := fun m => (g' m.1,m.2)
  have mG : Measurable G := (hg'.comp measurable_fst).prodMk measurable_snd
  have e1 : (Q.map ζ).map G = Q.fst ⊗ₘ k := by
    have e0 : Q.map (G ∘ ζ) = Q.map fun m : A × C => (m.1,ξ m) := Measure.map_congr (he.mono fun m hm => Prod.ext (by
      change g' (ζ m).1 = m.1
      rw [hm, h1]) rfl)
    rw [Measure.map_map mG hζ, e0]
    ext N hN
    have mN : Measurable fun m : A × C => (m.1,ξ m) := measurable_fst.prodMk mξ
    conv_lhs => rw [← Q.disintegrate Q.condKernel]
    rw [Measure.map_apply mN hN, Measure.compProd_apply (mN hN), Measure.compProd_apply hN]
    refine lintegral_congr fun a => ?_
    rw [ek]
    exact (Measure.map_apply (f := fun c => (ζ (a,c)).2) (mξ.comp measurable_prodMk_left) (measurable_prodMk_left hN)).symm
  have e2 : Q'.map G = Q'.fst.map g' ⊗ₘ Q'.condKernel.comap g hg := by
    ext N hN
    conv_lhs => rw [← Q'.disintegrate Q'.condKernel]
    have mN : Measurable fun a : A => (Q'.condKernel.comap g hg) a (Prod.mk a ⁻¹' N) := Kernel.measurable_kernel_prodMk_left hN
    rw [Measure.map_apply mG hN, Measure.compProd_apply (mG hN), Measure.compProd_apply hN, lintegral_map mN hg']
    refine lintegral_congr fun a => ?_
    rw [Kernel.comap_apply, h2]
    rfl
  have h3 := h.map mG
  rw [e1, e2] at h3
  exact h3.kernel_of_compProd.mono fun a ha => by rw [ek a] at ha; exact ha

end CriticalFK.P1990
#print axioms CriticalFK.P1990.apart_right
#print axioms CriticalFK.P1990.moved_kernels
