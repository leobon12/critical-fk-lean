import CriticalFK.P70Faces
import CriticalFK.ST1MarkWitness
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
open scoped Classical
open Set Topology
namespace CriticalFK.P70
open ST1 S03

def sideGraph {n : ℕ+} (σ : Rotation n) (I : Finset (Fin 3)) : SimpleGraph (ST1.Flag n) :=
  relationGraph (fun t u => ∃ i ∈ I, across σ i t = u)

theorem sideGraph_step {n : ℕ+} (σ : Rotation n) (I : Finset (Fin 3))
    (i : Fin 3) (hi : i ∈ I) (t : ST1.Flag n) :
    (sideGraph σ I).connectedComponentMk (across σ i t) =
      (sideGraph σ I).connectedComponentMk t := by
  apply SimpleGraph.ConnectedComponent.eq.mpr
  by_cases h : t = across σ i t
  · rw [← h]
  · exact (SimpleGraph.Adj.reachable (G := sideGraph σ I) ⟨h, Or.inl ⟨i, hi, rfl⟩⟩).symm

def sideProduct (I : Finset (Fin 3)) (p : Triangle) : ℝ :=
  ∏ i ∈ Iᶜ, barycentric p i

def flagFeature {n : ℕ+} (σ : Rotation n) (I : Finset (Fin 3))
    (c : (sideGraph σ I).ConnectedComponent) (x : ST1.Flag n × Triangle) : ℝ :=
  (if (sideGraph σ I).connectedComponentMk x.1 = c then 1 else 0) * sideProduct I x.2

theorem flagFeature_gluing {n : ℕ+} (σ : Rotation n) (I : Finset (Fin 3))
    (c : (sideGraph σ I).ConnectedComponent) {x y : ST1.Flag n × Triangle}
    (h : FlagGluing σ x y) : flagFeature σ I c x = flagFeature σ I c y := by
  obtain ⟨i, hi, rfl⟩ := h
  by_cases hI : i ∈ I
  · simp only [flagFeature, sideGraph_step σ I i hI]
  · have hp : sideProduct I x.2 = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_compl.mpr hI) hi
    simp only [flagFeature, hp, mul_zero]

theorem flagFeature_rel {n : ℕ+} (σ : Rotation n) (I : Finset (Fin 3))
    (c : (sideGraph σ I).ConnectedComponent) {x y : ST1.Flag n × Triangle}
    (h : Relation.EqvGen (FlagGluing σ) x y) : flagFeature σ I c x = flagFeature σ I c y := by
  induction h with
  | rel _ _ h => exact flagFeature_gluing σ I c h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

def sphereFeature {n : ℕ+} (σ : Rotation n) (I : Finset (Fin 3))
    (c : (sideGraph σ I).ConnectedComponent) : FlagSphere σ → ℝ :=
  Quotient.lift (flagFeature σ I c) (fun _ _ h => flagFeature_rel σ I c h)

theorem continuous_barycentric (i : Fin 3) : Continuous (fun p : Triangle => barycentric p i) := by
  fin_cases i <;> simp only [barycentric, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] <;> fun_prop

theorem continuous_sideProduct (I : Finset (Fin 3)) : Continuous (sideProduct I) := by
  exact continuous_finset_prod _ (fun i _ => continuous_barycentric i)

theorem continuous_sphereFeature {n : ℕ+} (σ : Rotation n) (I : Finset (Fin 3))
    (c : (sideGraph σ I).ConnectedComponent) : Continuous (sphereFeature σ I c) := by
  apply Continuous.quotient_lift
  exact ((continuous_of_discreteTopology : Continuous (fun t : ST1.Flag n =>
    if (sideGraph σ I).connectedComponentMk t = c then (1 : ℝ) else 0)).comp continuous_fst).mul
    ((continuous_sideProduct I).comp continuous_snd)

def zeroSides (p : Triangle) : Finset (Fin 3) := Finset.univ.filter (fun i => barycentric p i = 0)

theorem sideProduct_zeroSides (p : Triangle) : sideProduct (zeroSides p) p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  simpa only [zeroSides, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] using hi

theorem same_side_component {n : ℕ+} (σ : Rotation n) (p : Triangle) {t u : ST1.Flag n}
    (h : (sideGraph σ (zeroSides p)).connectedComponentMk t =
      (sideGraph σ (zeroSides p)).connectedComponentMk u) :
    flagInclusion σ t p = flagInclusion σ u p := by
  apply reachable_invariant (sideGraph σ (zeroSides p)) (fun t => flagInclusion σ t p) _
    (SimpleGraph.ConnectedComponent.eq.mp h)
  intro a b hab
  rcases hab.2 with ⟨i, hi, hab⟩ | ⟨i, hi, hba⟩
  · subst b
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
  · subst a
    exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)).symm

def sphereSeparatingMap {n : ℕ+} (σ : Rotation n) (x : FlagSphere σ) :
    Triangle × ((I : Finset (Fin 3)) → (sideGraph σ I).ConnectedComponent → ℝ) :=
  (barycentricProjection σ x, fun I c => sphereFeature σ I c x)

theorem sphereSeparatingMap_injective {n : ℕ+} (σ : Rotation n) :
    Function.Injective (sphereSeparatingMap σ) := by
  intro x y h
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  rcases x with ⟨t, p⟩
  rcases y with ⟨u, q⟩
  have hp : p = q := congrArg Prod.fst h
  subst q
  apply same_side_component σ p
  by_contra hc
  have hf := congrArg (fun z => z.2 (zeroSides p)
    ((sideGraph σ (zeroSides p)).connectedComponentMk t)) h
  change flagFeature σ (zeroSides p) _ (t, p) = flagFeature σ (zeroSides p) _ (u, p) at hf
  simp only [flagFeature, eq_self, ite_true, if_neg (Ne.symm hc), one_mul, zero_mul] at hf
  exact sideProduct_zeroSides p hf

theorem flagSphere_t2 {n : ℕ+} (σ : Rotation n) : T2Space (FlagSphere σ) := by
  apply T2Space.of_injective_continuous (sphereSeparatingMap_injective σ)
  apply Continuous.prodMk
  · exact continuous_snd.quotient_lift _
  · exact continuous_pi (fun I => continuous_pi (fun c => continuous_sphereFeature σ I c))

#print axioms flagSphere_t2
end CriticalFK.P70
