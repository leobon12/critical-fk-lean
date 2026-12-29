import CriticalFK.P1206Move
import CriticalFK.P1206Record
import CriticalFK.P1206Count
import CriticalFK.P1065Plan

/-! P1206: freshness with one root is transported by a generator (P1065.Gap2). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1206
open S10 P1018 P1183 P1065 LQGMetric

/-- Freshness of one side, with the two records given by a function. -/
theorem fresh_of {ρ : Measure WallSample} [IsProbabilityMeasure ρ] (h : RootLaw pole ρ)
    (g : Generator) (s : Side) (𝔖 : Bool → MeasurableSpace PalmSample)
    {R : Set PalmSample} {L gB gC : PalmSample → PlaneField} {OB OC : PalmSample → Window}
    {outer : PalmSample → Measure S10.Wall} {κ : PalmSample → ℕ → ℝ}
    (hle : 𝔖 true ≤ 𝔖 false) (hW : Measurable[𝔖 true] (Prod.snd : PalmSample → S10.Wall))
    (ho : Measurable[𝔖 true] outer) (hκ : Measurable κ)
    (rB : PalmRecord (𝔖 true) (wallCampbell ρ) R L gB OB)
    (rC : PalmRecord (𝔖 false) (wallCampbell ρ) R L gC OC)
    (hae : ∀ᵐ x ∂wallCampbell ρ, (x ∈ R ↔ pole ∉ x.2.side s) ∧ (x ∈ R →
      outer x = (P203.wallCounting x.1.2).restrict {V | ¬ V.loop.trace ⊆ x.2.side s} ∧
      IsRealLift x.1.1 (L x) ∧
      (∀ c : ℝ, AngularTrace (L x) (sideChart x.2 s) c → c = x.2.datum s) ∧
      OB x = sideWindow x.2 s ∧ OC x = childWindow x.1.2 x.2 s ∧
      volume (points (sideWindow x.2 s) \ points (childWindow x.1.2 x.2 s)) = 0 ∧
      (∀ n X, x.1.2 n = some X → DirectChild x.1.2 x.2 s X →
        κ x n = x.2.datum s + 2 * heightGap ∨ κ x n = x.2.datum s - 2 * heightGap) ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow x.2 s) →
        gB x φ = x.2.datum s * mass φ ∧
        gC x φ = ∫ z, childValue x.1.2 x.2 s (κ x) (x.2.datum s) z * φ z)) :
    SideFresh (g.homeo pole) (movedLaw ρ g) s := by
  have hf := ae_facts h g
  have hR : ∀ᵐ x ∂wallCampbell ρ, (x ∈ R ↔ pole ∉ x.2.side s) ∧ (x ∈ R →
      outer x = (P203.wallCounting x.1.2).restrict {V | ¬ V.loop.trace ⊆ x.2.side s}) :=
    hae.mono fun x hx => ⟨hx.1, fun h => (hx.2 h).1⟩
  have hWC : Measurable[𝔖 false] (Prod.snd : PalmSample → S10.Wall) := hW.mono hle le_rfl
  -- windows
  have hdisk : ∀ᵐ x ∂wallCampbell ρ, x ∈ R → S43.BoundedDisk (OB x) := by
    filter_upwards [hae, hf] with x hx hf hxR
    rw [(hx.2 hxR).2.2.2.1]
    exact side_disk (P202.valid_of hf.1 hf.2.1) (hx.1.1 hxR) hf.2.2.1
  have hbB : ∀ᵐ x ∂wallCampbell ρ, x ∈ R → Bornology.IsBounded (points (OB x)) :=
    hdisk.mono fun x hx hxR => (hx hxR).2
  have hbC : ∀ᵐ x ∂wallCampbell ρ, x ∈ R → Bornology.IsBounded (points (OC x)) := by
    filter_upwards [hae, hf, hbB] with x hx hf hb hxR
    have h1 := hb hxR
    rw [(hx.2 hxR).2.2.2.1] at h1
    rw [(hx.2 hxR).2.2.2.2.1]
    exact h1.subset (child_le hf.1 _ s)
  -- the lift is read by a lift
  have hlift : ∀ᵐ x ∂wallCampbell ρ, x ∈ R →
      ∃ k, Ext g (L x) k ∧ IsRealLift (moveSample g x.1).1 k := by
    filter_upwards [hae, hf] with x hx hf hxR
    exact lift_read (hx.2 hxR).2.1 hf.2.2.2.2.1 hf.2.2.2.2.2
  have hext : ∀ᵐ x ∂wallCampbell ρ, x ∈ R → ∃ k, Ext g (L x) k :=
    hlift.mono fun x hx hxR => (hx hxR).imp fun k hk => hk.1
  -- the means are read
  have hmB : ∀ᵐ x ∂wallCampbell ρ, x ∈ R → ∃ k, Ext g (gB x) k :=
    ae_region h.valid hR rB.le rB.region hW ho fun E hE hER hME =>
      ae_mean (𝔖 := fun _ => 𝔖 true) g rB hW hbB hext hE hER hME
  have hmC : ∀ᵐ x ∂wallCampbell ρ, x ∈ R → ∃ k, Ext g (gC x) k :=
    ae_region h.valid hR rC.le rC.region hWC (ho.mono hle le_rfl) fun E hE hER hME =>
      ae_mean (𝔖 := fun _ => 𝔖 false) g rC hWC hbC hext hE hER hME
  -- the trace holds in all charts
  have hcell : ∀ᵐ x ∂wallCampbell ρ, x ∈ R →
      P1194.CellEvent (OB x) (x.2.datum s) (restrictField (OB x) (L x)) :=
    ae_region h.valid hR rB.le rB.region hW ho fun E hE hER hME =>
      ae_cell (𝔖 := fun _ => 𝔖 true) rB hW hdisk (by
        filter_upwards [hae] with x hx hxR φ hφ
        rw [(hx.2 hxR).2.2.2.1] at hφ
        exact ((hx.2 hxR).2.2.2.2.2.2.2 φ hφ).1) hE hER hME
  have hinv : ∀ᵐ x ∂wallCampbell ρ, Nv g (Mv g x) = x := hf.mono fun x hx => hx.2.2.2.1
  have hsnd : ∀ y : PalmSample, y.2 = mapWall g.homeo (Nv g y).2 := fun y =>
    (wall_fwd g.homeo y.2).symm
  have qB := record_move (𝔖 := fun _ => 𝔖 true) g (measurable_Mv g) (measurable_Nv g) hinv rB hW
    hbB hext
  have qC := record_move (𝔖 := fun _ => 𝔖 false) g (measurable_Mv g) (measurable_Nv g) hinv rC hWC
    hbC hext
  rw [← campbell_move] at qB qC
  refine ⟨(𝔖 true).comap (Nv g), (𝔖 false).comap (Nv g), Nv g ⁻¹' R, _, _, _, _, _,
    fun y => (outer (Nv g y)).map (mapWall g.homeo), fun y => κ (Nv g y),
    MeasurableSpace.comap_mono hle, ?_, ?_, hκ.comp (measurable_Nv g), qB, qC, ?_⟩
  · rw [show (Prod.snd : PalmSample → S10.Wall) =
      fun y => mapWall g.homeo (Nv g y).2 from funext hsnd]
    exact (P1063.measurable_mapWall g.homeo).comp (hW.comp (comap_measurable (Nv g)))
  · exact (Measure.measurable_map _ (P1063.measurable_mapWall g.homeo)).comp
      (ho.comp (comap_measurable (Nv g)))
  refine ae_moved g ?_
  filter_upwards [hae, hf, hlift, hmB, hmC, hcell] with x hx hf hlift hmB hmC hcell
  obtain ⟨hS, hocc, htr, hNx, -, -⟩ := hf
  have hWv := P202.valid_of hS hocc
  have hside := side_mapWall' g hWv s
  rw [mem_preimage]
  simp only [hNx]
  show (x ∈ R ↔ g.homeo pole ∉ (mapWall g.homeo x.2).side s) ∧ (x ∈ R →
    (outer x).map (mapWall g.homeo) = (P203.wallCounting (mapSystem g.homeo x.1.2)).restrict
      {V | ¬ V.loop.trace ⊆ (mapWall g.homeo x.2).side s} ∧
    IsRealLift (moveSample g x.1).1 (mvF g (L x)) ∧
    (∀ c : ℝ, AngularTrace (mvF g (L x)) (sideChart (mapWall g.homeo x.2) s) c → c = x.2.datum s) ∧
    mvW g (OB x) = sideWindow (mapWall g.homeo x.2) s ∧
    mvW g (OC x) = childWindow (mapSystem g.homeo x.1.2) (mapWall g.homeo x.2) s ∧
    volume (points (sideWindow (mapWall g.homeo x.2) s) \
      points (childWindow (mapSystem g.homeo x.1.2) (mapWall g.homeo x.2) s)) = 0 ∧
    (∀ n X, mapSystem g.homeo x.1.2 n = some X →
      DirectChild (mapSystem g.homeo x.1.2) (mapWall g.homeo x.2) s X →
      κ x n = x.2.datum s + 2 * heightGap ∨ κ x n = x.2.datum s - 2 * heightGap) ∧
    ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow (mapWall g.homeo x.2) s) →
      mvF g (gB x) φ = x.2.datum s * mass φ ∧
      mvF g (gC x) φ = ∫ z, childValue (mapSystem g.homeo x.1.2) (mapWall g.homeo x.2) s (κ x)
        (x.2.datum s) z * φ z)
  refine ⟨by rw [hx.1, hside, g.homeo.injective.mem_set_image], fun hxR => ?_⟩
  have hp := hx.1.1 hxR
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hx.2 hxR
  obtain ⟨k, hk, hkl⟩ := hlift hxR
  obtain ⟨kB, hkB⟩ := hmB hxR
  obtain ⟨kC, hkC⟩ := hmC hxR
  have hd := side_disk hWv hp htr
  have hcell := hcell hxR
  rw [h4] at hcell
  refine ⟨by rw [h1, outer_map g.homeo hWv], by rwa [hk.eq], fun c hc => ?_,
    by rw [h4, sideWindow_map g hWv hp], by rw [h5, childWindow_map g hS hWv hp], ?_,
    fun n X hX hXc => ?_, fun φ hφ => ?_⟩
  · rw [hk.eq] at hc
    have hch := (P205.sideChart_spec (P204.wallImage_valid g.homeo hWv) s).1
    change Extended (sideChart (mapWall g.homeo x.2) s) disc ((mapWall g.homeo x.2).side s) at hch
    rw [hside] at hch
    have hF := P1198.ext_back g hch
    rw [← sphere_side hp] at hF
    exact P205.trace_unique hc (trace_push g hk hch (cell_trace hd hcell hF))
  · have h9 := P1198.null_push g
      (x.2.side s \ {z | ∃ n X u, ChildAt x.1.2 x.2 s n X u ∧ z ∈ X.side u}) (by
        rwa [preimage_sdiff, ← P206.points_side, ← points_child hS])
    refine measure_mono_null (fun z hz => ?_) h9
    refine ⟨?_, fun hc => hz.2 ?_⟩
    · have h10 := (P206.points_side _ s).subset hz.1
      rw [mem_preimage, hside, g.homeo.image_eq_preimage_symm] at h10
      exact h10
    · obtain ⟨n, X, u, h11⟩ := hc
      exact (points_child (P1063.mapSystem_valid g.homeo hS) _ s).superset
        ⟨n, (cell_map g.homeo hS hWv s n (pt z)).2 ⟨X, u, h11⟩⟩
  · obtain ⟨V, hV, rfl⟩ := (P1063.mapSystem_eq_some g.homeo).1 hX
    exact h7 n V hV ((child_map g.homeo hS hWv ⟨n, hV⟩ s).1 hXc)
  · rw [sideWindow_map g hWv hp] at hφ
    have hcpt : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
    constructor
    · rw [hkB.eq, mean_read hkB (a := fun _ => x.2.datum s) (a' := fun _ => x.2.datum s)
        (fun ψ hψ => by rw [(h8 ψ hψ).1, integral_const_mul]; rfl) (fun _ _ => rfl)
        (integrableOn_const hcpt.measure_lt_top.ne) hφ, integral_const_mul]
      rfl
    · rw [hkC.eq]
      refine mean_read hkC (fun ψ hψ => (h8 ψ hψ).2)
        (fun z hz => childValue_map g hS hWv (κ x) (x.2.datum s) hz) ?_ hφ
      have hS' := P1063.mapSystem_valid g.homeo hS
      refine Measure.integrableOn_of_bounded (M := |x.2.datum s| + 2 * heightGap)
        hcpt.measure_lt_top.ne (measurable_childValue hS' _ _).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs]
      refine childValue_bound (fun n X hX hXc => ?_) z
      obtain ⟨V, hV, rfl⟩ := (P1063.mapSystem_eq_some g.homeo).1 hX
      exact h7 n V hV ((child_map g.homeo hS hWv ⟨n, hV⟩ s).1 hXc)

/-- **Freshness with one root is transported by a generator.** -/
theorem Gap2_of : CriticalFK.P1065.Gap2 := by
  intro ρ h g
  have := h.probability
  have hm := measurable_moveSample g
  have hv : ∀ᵐ x ∂ρ.map (moveSample g), ValidSystem false x.2 := ae_map_sample g
    (h.valid.mono fun x hx => P1063.mapSystem_valid g.homeo hx)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance,
    movedLaw_fst ρ h.field g, hv, ae_map_sample g (h.avoids.mono fun x hx W hW => ?_),
    fun s => ?_⟩
  · obtain ⟨V, hV, rfl⟩ := (occurs_map g.homeo).1 hW
    rw [trace_map, g.homeo.injective.mem_set_image]
    exact hx V hV
  · obtain ⟨𝓑, 𝓒, R, L, gB, gC, OB, OC, outer, κ, hle, hW, ho, hκ, rB, rC, hae⟩ := h.fresh s
    exact fresh_of h g s (fun j => if j then 𝓑 else 𝓒) hle hW ho hκ rB rC hae

#print axioms Gap2_of

end CriticalFK.P1206
