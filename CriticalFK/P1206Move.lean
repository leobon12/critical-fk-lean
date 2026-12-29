import CriticalFK.P1206Read
import CriticalFK.P1206Walls
import CriticalFK.P1013Base

/-! P1206, 10: the moved marked samples, and a measurable almost sure left inverse
of the motion. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1206
open S10 P1018 P1183 P1065 LQGMetric

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨reduceField commonPeriod 0⟩
local instance : MeasurableEq S10.Wall := P204.wall_measurableEq

section
variable (f : ST3.Sphere ≃ₜ ST3.Sphere)

theorem wall_back (W : S10.Wall) : mapWall f.symm (mapWall f W) = W := by
  have h : (W.loop.map f).map f.symm = W.loop := by
    rw [← P38.loop_map_trans, Homeomorph.self_trans_symm, P38.loop_map_refl]
  show (⟨(W.loop.map f).map f.symm, f.symm (f W.leftPoint), W.level⟩ : S10.Wall) = W
  rw [h, f.symm_apply_apply]

theorem wall_fwd (W : S10.Wall) : mapWall f (mapWall f.symm W) = W := wall_back f.symm W

theorem system_back (S : WallSystem) : mapSystem f.symm (mapSystem f S) = S := by
  funext n
  show ((S n).map (mapWall f)).map (mapWall f.symm) = S n
  rw [Option.map_map, show mapWall f.symm ∘ mapWall f = id from funext (wall_back f),
    Option.map_id, id]
end

/-- The motion of marked samples. -/
def Mv (g : Generator) (x : PalmSample) : PalmSample := (moveSample g x.1, mapWall g.homeo x.2)

theorem measurable_Mv (g : Generator) : Measurable (Mv g) :=
  ((measurable_moveSample g).comp measurable_fst).prodMk
    ((P1063.measurable_mapWall g.homeo).comp measurable_snd)

def Ef (g : Generator) : AuxiliaryField → AuxiliaryField := Classical.choose (exists_back g)

theorem measurable_Ef (g : Generator) : Measurable (Ef g) :=
  (Classical.choose_spec (exists_back g)).1

theorem Ef_spec (g : Generator) : ∀ᵐ J ∂auxiliaryLaw, Ef g (full (chartTransport g J)) = J :=
  (Classical.choose_spec (exists_back g)).2

/-- The left inverse. -/
def Nv (g : Generator) (y : PalmSample) : PalmSample :=
  ((Ef g y.1.1, mapSystem g.homeo.symm y.1.2), mapWall g.homeo.symm y.2)

theorem measurable_Nv (g : Generator) : Measurable (Nv g) :=
  (((measurable_Ef g).comp measurable_fst.fst).prodMk
    ((P1063.measurable_mapSystem g.homeo.symm).comp measurable_fst.snd)).prodMk
    ((P1063.measurable_mapWall g.homeo.symm).comp measurable_snd)

theorem selected_map (f : ST3.Sphere ≃ₜ ST3.Sphere) {S : WallSystem} {n : ℕ} (h : (S n).isSome) :
    selectedWall (mapSystem f S) n = mapWall f (selectedWall S n) := by
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 h
  simp [mapSystem, selectedWall, hV]

/-- The counting measure of the moved law. -/
theorem campbell_move (ρ : Measure WallSample) (g : Generator) :
    wallCampbell (movedLaw ρ g) = (wallCampbell ρ).map (Mv g) := by
  have hm := measurable_moveSample g
  have hs : ∀ n, MeasurableSet {x : WallSample | (x.2 n).isSome} := fun n =>
    measurable_snd (P203.measurableSet_wallSlot n)
  have hq : ∀ n, Measurable fun x : WallSample => ((x, selectedWall x.2 n) : PalmSample) :=
    fun n => measurable_id.prodMk ((P203.measurable_selectedWall n).comp measurable_snd)
  unfold wallCampbell movedLaw
  rw [Measure.map_sum (measurable_Mv g).aemeasurable]
  congr 1
  funext n
  rw [Measure.restrict_map hm (hs n), Measure.map_map (hq n) hm,
    Measure.map_map (measurable_Mv g) (hq n)]
  have e : moveSample g ⁻¹' {x : WallSample | (x.2 n).isSome} =
      {x : WallSample | (x.2 n).isSome} := by
    ext x
    show ((x.2 n).map (mapWall g.homeo)).isSome ↔ (x.2 n).isSome
    rw [Option.isSome_map]
  rw [e]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (hs n)] with x hx
  exact Prod.ext rfl (selected_map g.homeo hx)

theorem ae_map_sample {ρ : Measure WallSample} [IsProbabilityMeasure ρ] (g : Generator)
    {P : WallSample → Prop} (h : ∀ᵐ x ∂ρ, P (moveSample g x)) :
    ∀ᵐ y ∂ρ.map (moveSample g), P y := by
  have : Nonempty WallSample := ⟨(reduceField commonPeriod 0, fun _ => none)⟩
  have hs : StandardBorelSpace WallSample := inferInstance
  exact P202.ae_map_of (measurable_moveSample g) h

theorem side_mapWall' (g : Generator) {W : S10.Wall} (hW : W.Valid) (s : Side) :
    (mapWall g.homeo W).side s = g.homeo '' W.side s := P1064.side_mapWall g.homeo hW s

/-- Null sets of the moved marked samples, for arbitrary predicates. -/
theorem ae_moved {ρ : Measure WallSample} [IsProbabilityMeasure ρ] (g : Generator)
    {P : PalmSample → Prop} (h : ∀ᵐ x ∂wallCampbell ρ, P (Mv g x)) :
    ∀ᵐ y ∂wallCampbell (movedLaw ρ g), P y := by
  refine P1013.ae_wallCampbell_iff.2 (ae_map_sample g ?_)
  filter_upwards [P1013.ae_wallCampbell_iff.1 h] with x hx W hW
  obtain ⟨V, hV, rfl⟩ := (occurs_map g.homeo).1 hW
  exact hx V hV

/-- What is known of almost every marked sample. -/
theorem ae_facts {ρ : Measure WallSample} (h : RootLaw pole ρ) (g : Generator) :
    ∀ᵐ x ∂wallCampbell ρ, ValidSystem false x.1.2 ∧ Occurs x.1.2 x.2 ∧
      pole ∉ x.2.loop.trace ∧ Nv g (Mv g x) = x ∧
      P1065.Regular (moveSample g x.1).1 ∧
      chartPart (moveSample g x.1).1 = chartTransport g x.1.1 := by
  have hJ : ∀ᵐ J ∂ρ.map Prod.fst, Ef g (full (chartTransport g J)) = J ∧
      P1065.Regular (full (chartTransport g J)) ∧
      chartPart (full (chartTransport g J)) = chartTransport g J := by
    rw [h.field]
    exact (Ef_spec g).and ((ae_reg g).and (ae_part g))
  refine P1013.ae_wallCampbell_iff.2 ?_
  filter_upwards [h.valid, h.avoids, ae_of_ae_map measurable_fst.aemeasurable hJ]
    with x h1 h2 h3 W hW
  refine ⟨h1, hW, h2 W hW, ?_, h3.2.1, h3.2.2⟩
  exact Prod.ext (Prod.ext h3.1 (system_back g.homeo x.2)) (wall_back g.homeo W)

/-! ### Sides -/

theorem side_disk {W : S10.Wall} (hW : W.Valid) {s : Side} (hs : pole ∉ W.side s)
    (ht : pole ∉ W.loop.trace) : S43.BoundedDisk (sideWindow W s) := by
  refine ⟨⟨_, (sphere_side hs).symm ▸ (P205.sideChart_spec hW s).1.1⟩, ?_⟩
  have h2 := P209.sides hW s
  have h3 : pole ∈ W.side s.opp := by
    have h4 : pole ∈ W.side s ∪ W.side s.opp := h2.union ▸ ht
    exact h4.resolve_left hs
  have h5 : pole ∉ closure (W.side s) := fun h =>
    (h2.disj.closure_left (P209.side_open hW s.opp)).le_bot ⟨h, h3⟩
  have h6 : IsCompact (pt ⁻¹' closure (W.side s)) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage'
      isClosed_closure.isCompact fun x hx => ?_
    rcases x with _ | z
    · exact (h5 hx).elim
    · exact ⟨z, rfl⟩
  refine h6.isBounded.subset fun z hz => ?_
  exact subset_closure ((P206.points_side W s).subset hz)

theorem child_le {S : WallSystem} (hS : ValidSystem false S) (W : S10.Wall) (s : Side) :
    points (childWindow S W s) ⊆ points (sideWindow W s) := by
  intro z hz
  obtain ⟨n, X, u, h, hx⟩ := (points_child hS W s).subset hz
  exact (P206.points_side W s).superset (h.2.2 hx)

/-! ### Means -/

theorem psh_in {g : Generator} {O : Window} {φ : PlaneTest}
    (hφ : tsupport φ ⊆ points (mvW g O)) (n : ℕ) : tsupport (psh g (cut n φ)) ⊆ points O := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := psh_tsupp g _ hw
  have h0 := mem_PP.1 ((cut n φ).tsupport_subset hz)
  exact (mem_mvW_ne h0).1 (hφ (cut_supp n φ hz))

/-- A mean with a density is read as the density at the old point. -/
theorem mean_read {g : Generator} {m k : PlaneField} (hk : Ext g m k) {O : Window} {a a' : ℂ → ℝ}
    (hm : ∀ φ : PlaneTest, tsupport φ ⊆ points O → m φ = ∫ z, a z * φ z)
    (ha : ∀ z, z ≠ 0 → a' z = a (g.backCoord z)) {φ : PlaneTest}
    (hi : IntegrableOn a' (tsupport φ)) (hφ : tsupport φ ⊆ points (mvW g O)) :
    k φ = ∫ z, a' z * φ z := by
  refine tendsto_nhds_unique (hk.2 φ) ((lim_of_dom φ hi).congr fun n => ?_)
  rw [hk.1, hm _ (psh_in hφ n), psh_int]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ))] with z hz
  show a' z * _ = a (g.backCoord z) * _
  rw [ha z hz]

end CriticalFK.P1206
