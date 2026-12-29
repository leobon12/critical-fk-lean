import CriticalFK.ST3Sphere
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace CriticalFK.P12

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace Y]

abbrev reparam (f : C(X, Y)) (h : X ≃ₜ X) : C(X, Y) :=
  f.comp ⟨h, h.continuous⟩

def frechet (f g : C(X, Y)) : ℝ :=
  sInf (Set.range fun h : X ≃ₜ X => dist f (reparam g h))

lemma costs_nonempty (f g : C(X, Y)) :
    (Set.range fun h : X ≃ₜ X => dist f (reparam g h)).Nonempty :=
  ⟨_, ⟨Homeomorph.refl X, rfl⟩⟩

lemma costs_bdd (f g : C(X, Y)) :
    BddBelow (Set.range fun h : X ≃ₜ X => dist f (reparam g h)) :=
  ⟨0, by rintro _ ⟨h, rfl⟩; exact dist_nonneg⟩

lemma frechet_nonneg (f g : C(X, Y)) : 0 ≤ frechet f g :=
  le_csInf (costs_nonempty f g) (by rintro _ ⟨h, rfl⟩; exact dist_nonneg)

lemma frechet_le (f g : C(X, Y)) (h : X ≃ₜ X) :
    frechet f g ≤ dist f (reparam g h) := csInf_le (costs_bdd f g) ⟨h, rfl⟩

lemma frechet_le_dist (f g : C(X, Y)) : frechet f g ≤ dist f g := by
  have h : reparam g (Homeomorph.refl X) = g := by ext; rfl
  simpa only [h] using frechet_le f g (Homeomorph.refl X)

lemma frechet_self (f : C(X, Y)) : frechet f f = 0 :=
  le_antisymm (by simpa using frechet_le_dist f f) (frechet_nonneg f f)

lemma frechet_comm (f g : C(X, Y)) : frechet f g = frechet g f := by
  have key (f g : C(X, Y)) : frechet g f ≤ frechet f g := by
    apply le_csInf (costs_nonempty f g)
    rintro _ ⟨h, rfl⟩
    apply (frechet_le g f h.symm).trans
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    have hh := ContinuousMap.dist_apply_le_dist (f := f) (g := reparam g h) (h.symm x)
    simpa only [reparam, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Homeomorph.apply_symm_apply, dist_comm] using hh
  exact le_antisymm (key g f) (key f g)

lemma frechet_exists_lt {f g : C(X, Y)} {r : ℝ} (hr : frechet f g < r) :
    ∃ h : X ≃ₜ X, dist f (reparam g h) < r := by
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := exists_lt_of_csInf_lt (costs_nonempty f g) hr
  exact ⟨h, hh⟩

lemma frechet_triangle (f g k : C(X, Y)) :
    frechet f k ≤ frechet f g + frechet g k := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨h, hh⟩ := frechet_exists_lt (show frechet f g < frechet f g + ε / 2 by linarith)
  obtain ⟨j, hj⟩ := frechet_exists_lt (show frechet g k < frechet g k + ε / 2 by linarith)
  have hcost : dist f (reparam k (h.trans j)) ≤
      dist f (reparam g h) + dist g (reparam k j) := by
    apply (ContinuousMap.dist_le (add_nonneg dist_nonneg dist_nonneg)).mpr
    intro x
    exact (dist_triangle (f x) (g (h x)) (k (j (h x)))).trans
      (add_le_add (ContinuousMap.dist_apply_le_dist (f := f) (g := reparam g h) x)
        (ContinuousMap.dist_apply_le_dist (f := g) (g := reparam k j) (h x)))
  linarith [frechet_le f k (h.trans j)]

lemma frechet_eq_zero_of_eqvGen {f g : C(X, Y)}
    (h : Relation.EqvGen (fun f g : C(X, Y) => frechet f g = 0) f g) :
    frechet f g = 0 := by
  induction h with
  | rel _ _ h => exact h
  | refl f => exact frechet_self f
  | symm _ _ _ ih => rw [frechet_comm]; exact ih
  | trans a b c _ _ ih₁ ih₂ =>
    exact le_antisymm (by linarith [frechet_triangle a b c]) (frechet_nonneg a c)

lemma frechet_congr {f f' g g' : C(X, Y)} (hf : frechet f' f = 0)
    (hg : frechet g' g = 0) : frechet f' g' = frechet f g := by
  have hf' : frechet f f' = 0 := by rw [frechet_comm]; exact hf
  have hg' : frechet g g' = 0 := by rw [frechet_comm]; exact hg
  apply le_antisymm
  · linarith [frechet_triangle f' f g', frechet_triangle f g g']
  · linarith [frechet_triangle f f' g, frechet_triangle f' g' g]

lemma frechet_out (f : C(X, Y)) :
    frechet (Quot.out (Quot.mk (fun f g : C(X, Y) => frechet f g = 0) f)) f = 0 :=
  frechet_eq_zero_of_eqvGen (Quot.eqvGen_exact (Quot.out_eq _))

lemma frechet_zero_range {f g : C(X, Y)} (h : frechet f g = 0) :
    Set.range f = Set.range g := by
  have key (f g : C(X, Y)) (h : frechet f g = 0) : Set.range f ⊆ Set.range g := by
    rintro _ ⟨x, rfl⟩
    rw [← (isCompact_range g.continuous).isClosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨e, he⟩ := frechet_exists_lt (show frechet f g < ε by simpa only [h] using hε)
    exact ⟨g (e x), ⟨e x, rfl⟩,
      (ContinuousMap.dist_apply_le_dist (f := f) (g := reparam g e) x).trans_lt he⟩
  exact Set.Subset.antisymm (key f g h) (key g f (by rw [frechet_comm]; exact h))

lemma frechet_diameter (f g : C(X, Y)) :
    |Metric.diam (Set.range f) - Metric.diam (Set.range g)| ≤ 2 * frechet f g := by
  have key (f g : C(X, Y)) :
      (Metric.diam (Set.range f) - Metric.diam (Set.range g)) / 2 ≤ frechet f g := by
    apply le_csInf (costs_nonempty f g)
    rintro _ ⟨h, rfl⟩
    have hd : Metric.diam (Set.range f) ≤
        Metric.diam (Set.range g) + 2 * dist f (reparam g h) := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      have h₁ := ContinuousMap.dist_apply_le_dist (f := f) (g := reparam g h) x
      have h₂ := ContinuousMap.dist_apply_le_dist (f := f) (g := reparam g h) y
      have h₃ := Metric.dist_le_diam_of_mem (isCompact_range g.continuous).isBounded
        (Set.mem_range_self (h x)) (Set.mem_range_self (h y))
      have h₄ := dist_triangle (f x) (g (h x)) (f y)
      have h₅ := dist_triangle (g (h x)) (g (h y)) (f y)
      change dist (f x) (g (h x)) ≤ _ at h₁
      change dist (f y) (g (h y)) ≤ _ at h₂
      rw [dist_comm (g (h y)) (f y)] at h₅
      linarith
    linarith
  rw [abs_le]
  have h₁ := key f g
  have h₂ := key g f
  rw [frechet_comm g f] at h₂
  constructor <;> linarith

end CriticalFK.P12
