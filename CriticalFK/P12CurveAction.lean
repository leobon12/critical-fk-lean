import CriticalFK.P12FrechetComplete
import CriticalFK.P12ConfigPolish
import CriticalFK.P12ConfigPush

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace CriticalFK.P12
variable {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace Y] [MetricSpace Z]

lemma frechet_comp_modulus (F : C(Y, Z)) (hF : UniformContinuous F) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ f g : C(X, Y), frechet f g < δ → frechet (F.comp f) (F.comp g) < ε := by
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuous_iff.mp hF (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun f g h => ?_⟩
  obtain ⟨e, he⟩ := frechet_exists_lt h
  have hd : dist (F.comp f) (reparam (F.comp g) e) ≤ ε / 2 := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro x
    exact (hδF ((ContinuousMap.dist_apply_le_dist (f := f) (g := reparam g e) x).trans_lt he)).le
  exact ((frechet_le _ _ e).trans hd).trans_lt (by linarith)

lemma frechet_comp_zero (F : C(Y, Z)) (hF : UniformContinuous F) {f g : C(X, Y)}
    (h : frechet f g = 0) : frechet (F.comp f) (F.comp g) = 0 := by
  apply le_antisymm _ (frechet_nonneg _ _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := frechet_comp_modulus (X := X) F hF ε hε
  simpa only [zero_add] using (hd f g (by simpa only [h] using hδ)).le

def Curve (X Y : Type*) [TopologicalSpace X] [CompactSpace X] [MetricSpace Y] :=
  Quot (fun f g : C(X, Y) => frechet f g = 0)

namespace Curve
variable (X Y)
instance : MetricSpace (Curve X Y) where
  dist a b := frechet (Quot.out a) (Quot.out b)
  dist_self a := frechet_self _
  dist_comm a b := frechet_comm _ _
  dist_triangle a b c := frechet_triangle _ _ _
  eq_of_dist_eq_zero {a b} h := (Quot.out_eq a).symm.trans
    ((Quot.sound (r := fun f g : C(X, Y) => frechet f g = 0) h).trans (Quot.out_eq b))
variable {X Y}

def of (f : C(X, Y)) : Curve X Y := Quot.mk _ f

lemma dist_of (f g : C(X, Y)) : dist (of f) (of g) = frechet f g :=
  frechet_congr (frechet_out f) (frechet_out g)

lemma of_out (a : Curve X Y) : of (Quot.out a) = a := Quot.out_eq a

def map (F : Y ≃ₜ Y) (a : Curve X Y) : Curve X Y :=
  of ((⟨F, F.continuous⟩ : C(Y, Y)).comp (Quot.out a))

lemma map_of [CompactSpace Y] (F : Y ≃ₜ Y) (f : C(X, Y)) :
    map F (of f) = of ((⟨F, F.continuous⟩ : C(Y, Y)).comp f) := by
  apply Quot.sound
  exact frechet_comp_zero ⟨F, F.continuous⟩ (CompactSpace.uniformContinuous_of_continuous F.continuous) (frechet_out f)

lemma map_uniformContinuous [CompactSpace Y] (F : Y ≃ₜ Y) : UniformContinuous (map (X := X) F) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := frechet_comp_modulus (X := X) ⟨F, F.continuous⟩
    (CompactSpace.uniformContinuous_of_continuous F.continuous) ε hε
  refine ⟨δ, hδ, fun {a b} hab => ?_⟩
  change dist (of _) (of _) < ε
  rw [dist_of]
  exact hd (Quot.out a) (Quot.out b) hab

lemma map_inverse [CompactSpace Y] (F : Y ≃ₜ Y) (a : Curve X Y) : map F.symm (map F a) = a := by
  obtain ⟨f, rfl⟩ := Quot.exists_rep a
  change map F.symm (map F (of f)) = of f
  rw [map_of, map_of]
  congr 1
  ext x
  exact F.symm_apply_apply (f x)

def homeomorph [CompactSpace Y] (F : Y ≃ₜ Y) : Curve X Y ≃ₜ Curve X Y where
  toFun := map F
  invFun := map F.symm
  left_inv := map_inverse F
  right_inv := map_inverse F.symm
  continuous_toFun := (map_uniformContinuous F).continuous
  continuous_invFun := (map_uniformContinuous F.symm).continuous

def diameter (a : Curve X Y) : ℝ := Metric.diam (Set.range (Quot.out a : C(X, Y)))

lemma diameter_of (f : C(X, Y)) : diameter (of f) = Metric.diam (Set.range f) := by
  exact congrArg Metric.diam (frechet_zero_range (frechet_out f))

lemma diameter_lip (a b : Curve X Y) : |diameter a - diameter b| ≤ 2 * dist a b :=
  frechet_diameter _ _

lemma diam_pos_iff_nontrivial (s : Set Y) (hs : Bornology.IsBounded s) :
    0 < Metric.diam s ↔ s.Nontrivial := by
  refine ⟨fun h => ?_, fun h => Metric.diam_pos h hs⟩
  by_contra hn
  have hsub : s.Subsingleton := Set.not_nontrivial_iff.mp hn
  rw [Metric.diam_subsingleton hsub] at h
  exact lt_irrefl _ h

lemma diameter_map_pos [CompactSpace Y] (F : Y ≃ₜ Y) (a : Curve X Y) :
    0 < diameter (map F a) ↔ 0 < diameter a := by
  obtain ⟨f, rfl⟩ := Quot.exists_rep a
  change 0 < diameter (map F (of f)) ↔ 0 < diameter (of f)
  rw [map_of, diameter_of, diameter_of]
  change 0 < Metric.diam (Set.range (F ∘ f)) ↔ 0 < Metric.diam (Set.range f)
  rw [diam_pos_iff_nontrivial _ (isCompact_range (F.continuous.comp f.continuous)).isBounded,
    diam_pos_iff_nontrivial _ (isCompact_range f.continuous).isBounded]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩
    exact ⟨f x, ⟨x, rfl⟩, f y, ⟨y, rfl⟩, fun h => hxy (congrArg F h)⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩
    exact ⟨F (f x), ⟨x, rfl⟩, F (f y), ⟨y, rfl⟩, fun h => hxy (F.injective h)⟩

def weight [CompactSpace Y] : Weight (Curve X Y) where
  w := diameter
  nonneg _ := Metric.diam_nonneg
  lip := diameter_lip
  bound := Metric.diam (Set.univ : Set Y)
  bound_nonneg := Metric.diam_nonneg
  le_bound a := Metric.diam_mono (Set.subset_univ _) isCompact_univ.isBounded

def posEquiv [CompactSpace Y] (F : Y ≃ₜ Y) :
    {a : Curve X Y // 0 < diameter a} ≃ {a : Curve X Y // 0 < diameter a} where
  toFun a := ⟨map F a.val, (diameter_map_pos F a.val).mpr a.property⟩
  invFun a := ⟨map F.symm a.val, (diameter_map_pos F.symm a.val).mpr a.property⟩
  left_inv a := Subtype.ext (map_inverse F a.val)
  right_inv a := Subtype.ext (map_inverse F.symm a.val)

lemma posEquiv_uniform [CompactSpace Y] (F : Y ≃ₜ Y) :
    UniformContinuous (posEquiv (X := X) F) :=
  ((map_uniformContinuous F).comp uniformContinuous_subtype_val).subtype_mk _

lemma map_diameter_small [CompactSpace Y] (F : Y ≃ₜ Y) :
    ∀ ε > 0, ∃ δ > 0, ∀ a : Curve X Y, diameter a ≤ δ → diameter (map F a) ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) ε hε
  refine ⟨δ / 2, by positivity, fun a ha => ?_⟩
  change diameter (map F a) ≤ ε
  change diameter (of ((⟨F, F.continuous⟩ : C(Y, Y)).comp (Quot.out a))) ≤ ε
  rw [diameter_of]
  apply Metric.diam_le_of_forall_dist_le hε.le
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  apply (hd ?_).le
  have hh := Metric.dist_le_diam_of_mem
    (isCompact_range (Quot.out a : C(X, Y)).continuous).isBounded
    (Set.mem_range_self x) (Set.mem_range_self y)
  change Metric.diam (Set.range (Quot.out a : C(X, Y))) ≤ δ / 2 at ha
  linarith

end Curve
end CriticalFK.P12
