import CriticalFK.P841Sample
import CriticalFK.P841Recurrence

/-! P841: extraction along fixed recurrent tags is an injective coordinate readout. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P841

variable {n r : ℕ} (μ : Measure (Fin (n+1))) (tag : Fin (n+1) → Fin (r+1))
    [IsProbabilityMeasure μ] (hp : ∀ b, μ {a | tag a = b} ≠ 0)

include hp

theorem extract_law (t : Tags r) (ht : recurrent t) :
    (arrayLaw μ tag).map (extract t) = listLaw μ tag := by
  letI : ∀ b, IsProbabilityMeasure (classLaw μ tag b) := classLaw_probability μ tag hp
  let f : Fin (r+1) × ℕ → ℕ × Fin (r+1) :=
    fun p => (Nat.nth (fun j => t j = p.1) p.2,p.1)
  have hf : Function.Injective f := by
    rintro ⟨b,m⟩ ⟨c,k⟩ h
    have hb : b = c := congrArg Prod.snd h
    subst c
    have hk : m = k := Nat.nth_injective (ht b) (congrArg Prod.fst h)
    subst k
    rfl
  have hflat : (arrayLaw μ tag).map
      (fun v (p : ℕ × Fin (r+1)) => v p.1 p.2) =
      Measure.infinitePi (fun p : ℕ × Fin (r+1) => classLaw μ tag p.2) :=
    Measure.infinitePi_map_curry_symm (fun (_ : ℕ) b => classLaw μ tag b)
  calc
    _ = ((arrayLaw μ tag).map (fun v (p : ℕ × Fin (r+1)) => v p.1 p.2)).map
        (fun v b m => v (f (b,m))) := (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = (Measure.infinitePi (fun p : ℕ × Fin (r+1) => classLaw μ tag p.2)).map
        (fun v b m => v (f (b,m))) := by rw [hflat]
    _ = ((Measure.infinitePi (fun p : ℕ × Fin (r+1) => classLaw μ tag p.2)).map
        (fun v p => v (f p))).map (fun v b m => v (b,m)) :=
      by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
    _ = (Measure.infinitePi (fun p : Fin (r+1) × ℕ => classLaw μ tag p.1)).map
        (fun v b m => v (b,m)) := by rw [Measure.map_infinitePi_infinitePi_of_inj hf]
    _ = listLaw μ tag := Measure.infinitePi_map_curry (fun b (_ : ℕ) => classLaw μ tag b)

theorem joint_extract_law :
    ((tagLaw μ tag).prod (arrayLaw μ tag)).map (fun p => (p.1,extract p.1 p.2)) =
      (tagLaw μ tag).prod (listLaw μ tag) := by
  letI : ∀ b, IsProbabilityMeasure (classLaw μ tag b) := classLaw_probability μ tag hp
  haveI : IsProbabilityMeasure (arrayLaw μ tag) := by unfold arrayLaw; infer_instance
  haveI : IsProbabilityMeasure (listLaw μ tag) := by unfold listLaw; infer_instance
  have hm := measurable_fst.prodMk (@extract_measurable n r)
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), Measure.prod_apply hS]
  apply lintegral_congr_ae
  filter_upwards [tags_recurrent μ tag hp] with t ht
  have hB : MeasurableSet ((Prod.mk t) ⁻¹' S) :=
    (measurable_const.prodMk measurable_id) hS
  have hme : Measurable (extract (n := n) t) :=
    extract_measurable.comp (measurable_const.prodMk measurable_id)
  have h := congrArg (fun ν : Measure (Lists n r) => ν ((Prod.mk t) ⁻¹' S))
    (extract_law μ tag hp t ht)
  rw [Measure.map_apply hme hB] at h
  exact h

theorem sample_extract_ae :
    ∀ᵐ p ∂(tagLaw μ tag).prod (arrayLaw μ tag),
      (tags tag (sample p),P657.thin tag (sample p)) = (p.1,extract p.1 p.2) := by
  letI : ∀ b, IsProbabilityMeasure (classLaw μ tag b) := classLaw_probability μ tag hp
  haveI : IsProbabilityMeasure (arrayLaw μ tag) := by unfold arrayLaw; infer_instance
  haveI : IsProbabilityMeasure (tagLaw μ tag) := by unfold tagLaw; infer_instance
  have hr : ∀ᵐ p ∂(tagLaw μ tag).prod (arrayLaw μ tag), recurrent p.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae (tags_recurrent μ tag hp)
  have hv : ∀ᵐ p ∂(tagLaw μ tag).prod (arrayLaw μ tag), ∀ j b, tag (p.2 j b) = b :=
    measurePreserving_snd.quasiMeasurePreserving.ae (array_support μ tag hp)
  filter_upwards [hr,hv] with p hr hv
  have ht : tags tag (sample p) = p.1 := funext fun j => hv j (p.1 j)
  refine Prod.ext ht ?_
  funext b m
  have he : (fun j => tag (sample p j) = b) = (fun j => p.1 j = b) :=
    funext fun j => congrArg (fun c => c = b) (congrFun ht j)
  change sample p (Nat.nth (fun j => tag (sample p j) = b) m) = _
  rw [he]
  change p.2 (Nat.nth (fun j => p.1 j = b) m)
    (p.1 (Nat.nth (fun j => p.1 j = b) m)) = _
  rw [Nat.nth_mem_of_infinite (hr b) m]
  rfl

end CriticalFK.P841

#print axioms CriticalFK.P841.extract_law
#print axioms CriticalFK.P841.joint_extract_law
#print axioms CriticalFK.P841.sample_extract_ae
