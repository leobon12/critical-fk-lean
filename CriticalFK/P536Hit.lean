import CriticalFK.P418Finite
import CriticalFK.P502Readout
import CriticalFK.P191MarkedBundle
import CriticalFK.I01DefsSurface

/-! P536: a placed compact set of the finite map meets a fixed compact set on a Borel event. -/
noncomputable section
open Set MeasureTheory Topology
open scoped Classical
namespace CriticalFK.P536
open I01

local instance mapsMS : MeasurableSpace C(ST1.Sphere,ST1.Sphere) := borel _
local instance mapsBS : BorelSpace C(ST1.Sphere,ST1.Sphere) := ⟨rfl⟩

/-- The area marks of a sample whose map is M; a fixed value at all other samples. -/
def marksOf (k : ℕ) (M : ST1.F (ST4.size k)) (x : PalmSample) :
    ST1.MarkTriple (ST1.representative M).1.val :=
  if h : ∃ a u t, x = ⟨k,((⟨M,a⟩,u),t)⟩ then h.choose else ST1.cornerMarks _

theorem marksOf_eq (k : ℕ) (M : ST1.F (ST4.size k)) (a u t) :
    marksOf k M ⟨k,((⟨M,a⟩,u),t)⟩ = a := by
  have h : ∃ a' u' t', (⟨k,((⟨M,a⟩,u),t)⟩ : PalmSample) = ⟨k,((⟨M,a'⟩,u'),t')⟩ := ⟨a,u,t,rfl⟩
  rw [marksOf, dite_eq_left h]
  obtain ⟨u',t',he⟩ := h.choose_spec
  generalize h.choose = b at he ⊢
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at he
  exact he.1.1.symm

theorem marksOf_self (x : PalmSample) : marksOf x.1 x.2.1.1.1 x = x.2.1.1.2 :=
  marksOf_eq x.1 x.2.1.1.1 x.2.1.1.2 x.2.1.2 x.2.2

theorem marksOf_measurable (k : ℕ) (M : ST1.F (ST4.size k)) : Measurable (marksOf k M) := by
  apply P191.measurable_sigma_out
  intro k'
  by_cases hk : k' = k
  · subst hk
    have : Measurable fun s : ST1.Sample (ST4.size k') =>
        marksOf k' M ⟨k',((s,fun _ => 0),default)⟩ := by
      apply P191.measurable_sigma_out
      intro M'
      by_cases hM : M' = M
      · subst hM
        simp only [marksOf_eq]
        exact measurable_id
      · convert measurable_const (a := (ST1.cornerMarks (ST1.representative M).1.val)) using 1
        funext a
        rw [marksOf, dite_eq_right]
        rintro ⟨a',u',t',he⟩
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at he
        exact hM he.1.1.1
    convert this.comp (measurable_fst.comp measurable_fst) using 1
    funext ⟨⟨⟨M',a⟩,u⟩,t⟩
    by_cases hM : M' = M
    · subst hM
      simp only [Function.comp_apply, marksOf_eq]
    · simp only [Function.comp_apply]
      rw [marksOf, dite_eq_right, marksOf, dite_eq_right] <;>
      · rintro ⟨a',u',t',he⟩
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at he
        exact hM he.1.1.1
  · convert measurable_const (a := (ST1.cornerMarks (ST1.representative M).1.val)) using 1
    funext a
    rw [marksOf, dite_eq_right]
    rintro ⟨a',u',t',he⟩
    exact hk (congrArg Sigma.fst he)

/-- Meeting is a closed relation between the marks and the comparison chart. -/
theorem meet_closed {n : ℕ+} (M : ST1.PlanarMap n) {K : Set (ST1.FlagSphere M.val)}
    (hK : IsCompact K) {C : Set ST1.Sphere} (hC : IsCompact C) :
    IsClosed {q : ST1.MarkTriple M.val × C(ST1.Sphere,ST1.Sphere) |
      ∃ a ∈ K, ∃ c ∈ C, ST4.uniformization M q.1 a = q.2 c} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hc : IsClosed {q : (ST1.MarkTriple M.val × C(ST1.Sphere,ST1.Sphere)) × (K × C) |
      ST4.uniformization M q.1.1 q.2.1 = q.1.2 q.2.2} := by
    refine isClosed_eq ?_ ?_
    · exact (P266.uniformization_jointly_continuous M).comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
    · exact ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext q
  simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right,
    Subtype.exists]
  constructor
  · rintro ⟨a,ha,c,hc,h⟩
    exact ⟨a,ha,c,hc,h⟩
  · rintro ⟨a,ha,c,hc,h⟩
    exact ⟨a,ha,c,hc,h⟩

variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)

/-- The comparison chart exists always, and it moves the placement to the uniformization. -/
theorem coordinate_placement (ω : Ω) (j : ℕ)
    (a : ST1.FlagSphere (ST1.representative (p.finite j ω).2.1.1.1).1.val) :
    primaryCoordinate p ω j (p.placement ω j a) =
      ST4.uniformization (ST1.representative (p.finite j ω).2.1.1.1).1
        (p.finite j ω).2.1.1.2 a := by
  obtain ⟨e,he⟩ := P502.uniformization_homeomorph
    (ST1.representative (p.finite j ω).2.1.1.1).1 (p.finite j ω).2.1.1.2
  unfold primaryCoordinate
  split
  · rename_i h
    have hs := h.choose_spec (p.placement ω j a)
    rw [Homeomorph.symm_apply_apply] at hs
    first
    | exact hs
    | exact hs.trans (congrFun (P418.uniformization_eq _ _) _)
  · rename_i h
    refine (h ⟨(p.placement ω j).symm.trans e, fun z => ?_⟩).elim
    first
    | exact (he _).symm
    | exact ((congrFun (P418.uniformization_eq _ _) _).trans (he _)).symm

/-- **The hit lemma.** A compact set of the finite map, chosen through a countable Borel code. -/
theorem hit_measurable {D Y : Type*} [Countable D] [MeasurableSpace D] [DiscreteMeasurableSpace D]
    [MeasurableSpace Y] (j : ℕ) (hf : Measurable (p.finite j))
    (hc : Measurable fun ω => (⟨primaryCoordinate p ω j,(primaryCoordinate p ω j).continuous⟩ :
      C(ST1.Sphere,ST1.Sphere)))
    (size : D → ℕ) (map : ∀ d, ST1.F (ST4.size (size d)))
    (K : ∀ d, Set (ST1.FlagSphere (ST1.representative (map d)).1.val)) (hK : ∀ d, IsCompact (K d))
    (place : Y → Ω) (hp : Measurable place) (g : Y → D) (hg : Measurable g)
    (L : ∀ y, Set (ST1.FlagSphere
      (ST1.representative (p.finite j (place y)).2.1.1.1).1.val))
    (hL : ∀ y, (⟨(p.finite j (place y)).1,(p.finite j (place y)).2.1.1.1,L y⟩ :
        Σ k, Σ M : ST1.F (ST4.size k), Set (ST1.FlagSphere (ST1.representative M).1.val)) =
      ⟨size (g y),map (g y),K (g y)⟩)
    {C : Set ST1.Sphere} (hC : IsCompact C) :
    MeasurableSet {y | (p.placement (place y) j '' L y ∩ C).Nonempty} := by
  have he : {y | (p.placement (place y) j '' L y ∩ C).Nonempty} =
      ⋃ d, g ⁻¹' {d} ∩ (fun y => (marksOf (size d) (map d) (p.finite j (place y)),
        (⟨primaryCoordinate p (place y) j,(primaryCoordinate p (place y) j).continuous⟩ :
          C(ST1.Sphere,ST1.Sphere)))) ⁻¹'
        {q | ∃ a ∈ K d, ∃ c ∈ C, ST4.uniformization (ST1.representative (map d)).1 q.1 a = q.2 c} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff,
      exists_eq_left', ContinuousMap.coe_mk]
    have hy : ∀ (k : ℕ) (M : ST1.F (ST4.size k))
        (K : Set (ST1.FlagSphere (ST1.representative M).1.val)),
        (⟨(p.finite j (place y)).1,(p.finite j (place y)).2.1.1.1,L y⟩ :
          Σ k, Σ M : ST1.F (ST4.size k), Set (ST1.FlagSphere (ST1.representative M).1.val)) =
          ⟨k,M,K⟩ →
        ((p.placement (place y) j '' L y ∩ C).Nonempty ↔ ∃ a ∈ K, ∃ c ∈ C,
          ST4.uniformization (ST1.representative M).1 (marksOf k M (p.finite j (place y))) a =
            primaryCoordinate p (place y) j c) := by
      intro k M K h
      cases h
      rw [marksOf_self]
      constructor
      · rintro ⟨_,⟨a,ha,rfl⟩,hc⟩
        exact ⟨a,ha,_,hc,(coordinate_placement p _ _ a).symm⟩
      · rintro ⟨a,ha,c,hc,h⟩
        rw [← coordinate_placement p (place y) j a] at h
        exact ⟨c,⟨a,ha,(primaryCoordinate p (place y) j).injective h⟩,hc⟩
    exact hy _ _ _ (hL y)
  rw [he]
  refine MeasurableSet.iUnion fun d => (hg (measurableSet_singleton d)).inter ?_
  exact (((marksOf_measurable _ _).comp (hf.comp hp)).prodMk (hc.comp hp))
    (meet_closed _ (hK d) hC).measurableSet

end CriticalFK.P536
