import CriticalFK.P1990Rel
import CriticalFK.P1990Over
import CriticalFK.P1990Apart
import CriticalFK.P1914Place

/-! P1990, part 9: **the bases of two surfaces are coupled over the fields**, with one signed field and one central wall (`bases_of`), from `SignsApart` and `SignsMove`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1990
open I01 P701 P1622 P598 P1998 K13

/-- The added field seen through the similarity. -/
def zoomSign (z a : ℂ) (J : S10.AuxiliaryField) : S10.AuxiliaryField := S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ J)

theorem zoomSign_measurable (h6 : S10.P6_1) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : Measurable (zoomSign z a) := ((P705.WallsLocal_of h6).1 z a ha).1

theorem zoomSign_back {z a : ℂ} (ha : a ≠ 0) (J : S10.AuxiliaryField) : zoomSign z a (zoomSign (-z / a) a⁻¹ J) = J :=
  congrArg Prod.snd (P1914.zoom_back (z := z) ha (Classical.arbitrary PlaneField,J))

theorem zoomSign_forth {z a : ℂ} (ha : a ≠ 0) (J : S10.AuxiliaryField) : zoomSign (-z / a) a⁻¹ (zoomSign z a J) = J := by
  have h := zoomSign_back (z := -z / a) (inv_ne_zero ha) J
  have e1 : -(-z / a) / a⁻¹ = z := by field_simp
  rwa [e1, inv_inv] at h

theorem fields_law {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (q : Kernel Input Data) [IsMarkovKernel q] [SFinite (fieldInputLaw .marks x)] :
    (standLaw x q).map Prod.fst = fieldsLaw x := by
  rw [standLaw, Measure.map_map measurable_fst stand_measurable]
  have e1 : (K13.jointInput x q).map Prod.fst = fieldInputLaw .marks x := Measure.fst_compProd _ _
  rw [fieldsLaw, ← e1, Measure.map_map readFields_measurable measurable_fst]
  rfl

theorem fieldInput_sfinite (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    SFinite (fieldInputLaw .marks x) := by
  rw [painted_every hC h6 hx]; unfold P1761.painted
  have := kernel_markov hC h6
  have := K13.surface_finite hx
  infer_instance

theorem stand_prob (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) {q : Kernel Input Data}
    [IsMarkovKernel q] : IsProbabilityMeasure (standLaw x q) := by
  have := joint_prob (q := q) hC h6 hx
  exact (Measure.isProbabilityMeasure_map_iff stand_measurable.aemeasurable).2 this

/-- What is shared of a base. -/
def signOf (b : Base) : S10.AuxiliaryField × ℕ := (b.1,b.2.2.1)
theorem signOf_measurable : Measurable signOf := by unfold signOf; fun_prop

instance signs_standard : StandardBorelSpace (S10.AuxiliaryField × ℕ) := by
  have := P206.auxiliary_standardBorel
  infer_instance

/-- **Coupling of the bases.** -/
theorem bases_of (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (g1 : SignsApart) (g2 : SignsMove) : ForPairs fun x y _ _ _ => ∀ q q', IsExploration q (inputLaw x) →
    IsExploration q' (inputLaw y) → ∀ z a : ℂ, a ≠ 0 → ∀ (P : Measure (Fields × Fields)) [IsProbabilityMeasure P], P.map Prod.fst ≪ fieldsLaw x → P.map Prod.snd ≪ fieldsLaw y →
    (∀ᵐ p ∂P, p.2.2 = (zoomFields z a 0 p.1).2) →
    ∃ Θ : Measure (Stand × Stand), Couples (standLaw x q) (standLaw y q') Θ ∧ Θ.map (Prod.map Prod.fst Prod.fst) ≪ P ∧ (∀ᵐ u ∂Θ, Paired z a u.1.2 u.2.2) ∧
      Covers P (standLaw x q) Prod.fst Prod.fst fun _ : Unit => Θ := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha P _ p1 p2 hP
  have im := hq.markov
  have im' := hq'.markov
  have hsx : IsSurface κ x := hx.1
  have hsy : IsSurface κ' y := hy.1
  have ix := stand_prob (q := q) hC h6 hsx
  have iy := stand_prob (q := q') hC h6 hsy
  have sx := fieldInput_sfinite hC h6 hsx
  have sy := fieldInput_sfinite hC h6 hsy
  obtain ⟨a1,a2⟩ := g1 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q hq
  -- the same piece for y
  obtain ⟨V,v1,v2,v3⟩ := id hv
  obtain ⟨b1,b2⟩ := g1 κ' κ Ω' Ω y x T' T F' F N L t⁻¹ hy hx ey ex ⟨V,v1,v3,v2⟩ (inv_pos.2 ht)
    ((hr.inv₀ ht.ne').congr fun j => by rw [inv_div]) q' hq'
  obtain ⟨ζ,mζ,z1,z2⟩ := g2 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha
  let X := standLaw x q
  let Y := standLaw y q'
  let Kx : Kernel Fields Base := X.condKernel
  let Ky : Kernel Fields Base := Y.condKernel
  let Qx := X.map marks
  let Qy := Y.map marks
  have iQx : IsProbabilityMeasure Qx := (Measure.isProbabilityMeasure_map_iff marks_measurable.aemeasurable).2 ix
  have iQy : IsProbabilityMeasure Qy := (Measure.isProbabilityMeasure_map_iff marks_measurable.aemeasurable).2 iy
  have mh : Measurable fun e : Stand => e.1.1 := by fun_prop
  have iHx : IsFiniteMeasure (X.map fun e => e.1.1) := inferInstance
  have iHy : IsFiniteMeasure (Y.map fun e => e.1.1) := inferInstance
  have mL : Measurable fun e : Stand => (e.1.1,marks e) := mh.prodMk marks_measurable
  -- the conditional law of the marks
  have split : ∀ (W : Measure Stand) [IsFiniteMeasure W], (W.map fun e => (e.1.1,marks e)).map assoc = W.fst ⊗ₘ (W.condKernel.map signOf) := fun W _ => by
    rw [Measure.map_map assoc_measurable mL]
    have h := Measure.compProd_map (μ := W.fst) (κ := W.condKernel) signOf_measurable
    rw [h, W.disintegrate W.condKernel]
    rfl
  have i1 : IsMarkovKernel (Kx.map signOf) := Kernel.IsMarkovKernel.map _ signOf_measurable
  have i2 : IsMarkovKernel (Ky.map signOf) := Kernel.IsMarkovKernel.map _ signOf_measurable
  have c1 := apart_left (split X) a1
  have c2 := apart_right (split Y) b1 b2
  have c3 := moved_kernels (Q := Qx) (Q' := Qy) (zoomSign_measurable h6 z ha) (zoomSign_measurable h6 (-z / a) (inv_ne_zero ha)) (zoomSign_forth ha) (zoomSign_back ha) mζ
    (z1.mono fun m hm => hm.1) z2
  have ex1 : X.fst = fieldsLaw x := fields_law x q
  have ey1 : Y.fst = fieldsLaw y := fields_law y q'
  have p1' : P.map Prod.fst ≪ X.fst := ex1 ▸ p1
  have p2' : P.map Prod.snd ≪ Y.fst := ey1 ▸ p2
  have d1 := ae_of_ae_map measurable_fst.aemeasurable (p1'.ae_le c1)
  have d2 := ae_of_ae_map measurable_snd.aemeasurable (p2'.ae_le c2)
  have d3 : ∀ᵐ p ∂P, (Qx.condKernel p.1.2).map (fun c => (ζ (p.1.2,c)).2) ≪ Qy.condKernel (zoomSign z a p.1.2) := by
    have e1 : X.fst.map Prod.snd = Qx.fst := by
      change (X.map Prod.fst).map Prod.snd = (X.map marks).map Prod.fst
      rw [Measure.map_map measurable_snd measurable_fst, Measure.map_map measurable_fst marks_measurable]; rfl
    rw [← e1] at c3
    exact ae_of_ae_map measurable_fst.aemeasurable (p1'.ae_le (ae_of_ae_map measurable_snd.aemeasurable c3))
  let c : (Fields × Fields) × Base → S10.AuxiliaryField × ℕ := fun q => (ζ (q.1.1.2,signOf q.2)).2
  let d : (Fields × Fields) × Base → S10.AuxiliaryField × ℕ := fun q => signOf q.2
  have mc : Measurable c := (mζ.comp (measurable_fst.fst.snd.prodMk (signOf_measurable.comp measurable_snd))).snd
  have md : Measurable d := signOf_measurable.comp measurable_snd
  have fl : IsFiniteMeasure X.fst := inferInstance
  have fl' : IsFiniteMeasure Y.fst := inferInstance
  obtain ⟨Γ,h1,h2,h3,h4⟩ := coupling_over (P := P) (μ := X.fst) (ν := Y.fst) (φ := id) (ψ := id) measurable_id measurable_id (Θ := P) ⟨inferInstance,p1',p2'⟩ (covers_self p1')
    Kx Ky (B := univ) MeasurableSet.univ mc md (by
      filter_upwards [d1,d2,d3,hP] with p f1 f2 f3 f4
      have mz : Measurable fun s : S10.AuxiliaryField × ℕ => (ζ (p.1.2,s)).2 := (mζ.comp measurable_prodMk_left).snd
      simp only [mem_univ, ofPred_true, Measure.restrict_univ]
      have g3 : (Kx p.1).map (fun s => c (p,s)) = ((Kx.map signOf) p.1).map fun s => (ζ (p.1.2,s)).2 := by
        rw [Kernel.map_apply _ signOf_measurable, Measure.map_map mz signOf_measurable]; rfl
      have g4 : (Ky p.2).map (fun s => d (p,s)) = (Ky.map signOf) p.2 := by rw [Kernel.map_apply _ signOf_measurable]
      rw [g3, g4]
      refine ((f1.map mz).trans f3).trans ?_
      have : zoomSign z a p.1.2 = p.2.2 := f4.symm
      rw [this]; exact f2)
  have eX : X.fst ⊗ₘ Kx = X := X.disintegrate X.condKernel
  have eY : Y.fst ⊗ₘ Ky = Y := Y.disintegrate Y.condKernel
  rw [eX, eY] at h1
  rw [eX] at h4
  refine ⟨Γ,h1,h2,?_,fun N' hN hn => ?_⟩
  · have hz := h1.fst_ae (ae_of_ae_map marks_measurable.aemeasurable z1)
    filter_upwards [h3,hz] with u hu hm
    have e1 : (ζ (marks u.1)).2 = signOf u.2.2 := hu
    obtain ⟨-,m2,m3⟩ := hm
    refine ⟨?_,?_⟩
    · have : u.2.2.1 = (ζ (marks u.1)).2.1 := (congrArg Prod.fst e1).symm
      rw [this, m2]; rfl
    · have e2 : u.2.2.1 = (ζ (marks u.1)).2.1 := (congrArg Prod.fst e1).symm
      have e3 : u.2.2.2.2.1 = (ζ (marks u.1)).2.2 := (congrArg Prod.snd e1).symm
      rw [e2, e3]; exact m3
  · exact (h4 N' hN (hn ())).mono fun e he h0 => he trivial h0

end CriticalFK.P1990
#print axioms CriticalFK.P1990.bases_of
