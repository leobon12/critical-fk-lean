import CriticalFK.P2027Fine
import CriticalFK.P2027Null
import CriticalFK.P2027Borel

/-! P2027: **`P1899.Gap2`, one set of ends.** A coupling Γ with `BaseAlike` is pushed to Θ on pairs of explorations without ends; over Θ the ends are drawn again with equal readings
(`P1990.coupling_over`), which reaches almost every first member since no condition on the ends is needed; then lifted to explored inputs (`P1622.lift`). -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Ends Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2027
open I01 P701 P1622 K13 P1990 P1998 P2085
open P1602 (shellShift protoWindow)
open P1899 (Off Pairs BaseAlike ExploredAlike ratio size)

/-- Idle ends. -/
abbrev idleEnds : Ends := (fun _ => (0,fun _ => 0),pole)

theorem unit_ac {m : Measure Unit} (hm : m ≠ 0) (m' : Measure Unit) : m' ≪ m := Measure.AbsolutelyContinuous.mk fun A _ hA => by
  rcases A.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
  · simp
  · have : A = univ := eq_univ_of_forall fun v => hu
    rw [this, Measure.measure_univ_eq_zero] at hA; exact absurd hA hm

/-- Over a one-point space of fields: "Θ reaches almost every first member" as a covering. -/
theorem covers_unit {X : Type} [MeasurableSpace X] {μ : Measure X} {Θ : Measure (X × X)} (h : μ ≪ Θ.map Prod.fst) :
    Covers (Measure.dirac ((),())) μ (fun _ => ()) (fun _ => ()) fun _ : Unit => Θ := by
  intro N hN hn
  have hs : MeasurableSet {x : X | (x,()) ∈ N} := (measurable_id.prodMk measurable_const) hN
  have h0 : μ {x : X | (x,()) ∈ N} = 0 := h (by
    rw [Measure.map_apply measurable_fst hs]
    exact measure_eq_zero_iff_ae_notMem.2 (hn ()))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _
  have : {f : Unit | (x,f) ∈ N} = ∅ := eq_empty_of_forall_notMem fun f hf => hx hf
  rw [this, measure_empty]

/-- **`P1899.Gap2`** from three named earlier steps. -/
theorem Gap2_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (hm : CriticalFK.S10.L6_8) : CriticalFK.P1899.Gap2 := by
  intro Ω₀ _ x₀ hx q hq ht c i hc hl S ρ hoff Γ hΓ
  have im := hq.markov
  have iΛ := joint_prob (q := q) hC h6 hx
  have iΓ := hΓ.finite
  let Λ := K13.jointInput x₀ q
  have iK : IsProbabilityMeasure (keepLaw x₀ q) := (Measure.isProbabilityMeasure_map_iff keep_measurable.aemeasurable).2 iΛ
  have mk := keep_measurable
  have ha := size_ne c
  have t0 : 0 < ratio i := by unfold ratio; positivity
  -- the coupling without ends
  let Θ : Measure (Keep × Keep) := Γ.map (Prod.map keep keep)
  have e1 : Θ.map Prod.fst = (Γ.map Prod.fst).map keep := by
    rw [Measure.map_map measurable_fst (mk.prodMap mk), Measure.map_map mk measurable_fst]; rfl
  have e2 : Θ.map Prod.snd = (Γ.map Prod.snd).map keep := by
    rw [Measure.map_map measurable_snd (mk.prodMap mk), Measure.map_map mk measurable_snd]; rfl
  have cΘ : Couples (keepLaw x₀ q) (keepLaw x₀ q) Θ := ⟨inferInstance,e1 ▸ hΓ.left.map mk,e2 ▸ hΓ.right.map mk⟩
  have iΘ := cΘ.finite
  have rΘ : keepLaw x₀ q ≪ Θ.map Prod.fst := e1 ▸ hΓ.reach.map mk
  have aΘ : ∀ᵐ u ∂Θ, BaseAlike c i S ρ (build u.1 idleEnds) (build u.2 idleEnds) :=
    P192.ae_map_push (mk.prodMap mk) (P := fun u : Keep × Keep => BaseAlike c i S ρ (build u.1 idleEnds) (build u.2 idleEnds))
      (hΓ.alike.mono fun r hr => (alike_build idleEnds idleEnds).1 hr)
  have hF := fine_ae hC h6 hm hx hq ht
  have fΘ : ∀ᵐ u ∂Θ, Fine u.1 ∧ Fine u.2 := (cΘ.fst_ae hF).and (cΘ.snd_ae hF)
  -- Borel flags
  have q1 : Measure.QuasiMeasurePreserving (Prod.fst : Keep × Keep → Keep) Θ (keepLaw x₀ q) := ⟨measurable_fst,cΘ.left⟩
  have q2 : Measure.QuasiMeasurePreserving (Prod.snd : Keep × Keep → Keep) Θ (keepLaw x₀ q) := ⟨measurable_snd,cΘ.right⟩
  have nT := twin_null (z := shellShift c) ha fΘ (fun n => (met_null hC h6 hx hq n).preimage q1) fun n => (met_null hC h6 hx hq n).preimage q2
  have hr := root_ae hC h6 hx hq
  have nR := innRoot_null (z := shellShift c) (a := size c) (S := S) (ρ := ρ) ((hr.mono_ac cΘ.left).comp_measurable measurable_fst) ((hr.mono_ac cΘ.right).comp_measurable measurable_snd)
  obtain ⟨g,mg,hg⟩ := mate_flags (M := fun k b (u : Keep × Keep) => Fine u.2 ∧ Twin (shellShift c) (size c) u.1.2 u.2.2 k b)
    (fun k b => (nT k b).congr (fΘ.mono fun u hu => propext ⟨fun h => ⟨hu.2,h⟩,fun h => h.2⟩)) fun k b l u h h' => twin_right h.1 h.2 h'.2
  obtain ⟨β,mβ,hβ⟩ := inner_flags (M := fun k (u : Keep × Keep) => Inn (shellShift c) (size c) S ρ u.1.2 u.2.2 k) (inn_null nT)
  obtain ⟨β₀,mβ₀,hβ₀⟩ := inner_flags (M := fun _ (u : Keep × Keep) => InnRoot (shellShift c) (size c) S ρ u.1.2 u.2.2) fun _ => nR
  have hg' : ∀ᵐ u ∂Θ, ∀ k b, Twin (shellShift c) (size c) u.1.2 u.2.2 k b ↔ dec (g k u) = some b := by
    filter_upwards [hg,fΘ] with u h f k b
    exact ⟨fun h1 => (h k b).1 ⟨f.2,h1⟩,fun h1 => ((h k b).2 h1).2⟩
  -- fresh ends with equal readings
  obtain ⟨η,iη,hη,eη⟩ := keep_fresh hC h6 hx hq
  have mV := meas_onSphere (seen (shellShift c) (size c) protoWindow)
  have mu : Measurable fun _ : Keep => () := measurable_const
  obtain ⟨Γ₁,c1,c2,c3,c4⟩ := coupling_over (P := Measure.dirac ((),())) mu mu cΘ (covers_unit rΘ) η η (B := univ) .univ
    (seeX_measurable mg mβ (mβ₀ 0) mV) (seeY_measurable mg mβ (mβ₀ 0) mV ha) (by
      filter_upwards [aΘ,fΘ,cΘ.fst_ae hη,cΘ.snd_ae hη,hg',hβ,hβ₀] with u a f k1 k2 k3 k4 k5
      have eu : {s : Ends | (u.1,s) ∈ (univ : Set (Keep × Ends))} = univ := rfl
      rw [k1, k2, eu, Measure.restrict_univ]
      exact ends_ac ha t0 (disk_inside hoff) ring_inside f.1 f.2 (moved_of_ball (p := (_,_)) a.fields) (moved_domain a.blue) k3 k4 (k5 0))
  have i1 := c1.finite
  have i2 : IsProbabilityMeasure (keepLaw x₀ q ⊗ₘ η) := inferInstance
  have ed : (Measure.dirac (((),()) : Unit × Unit)).fst = Measure.dirac () := by exact Measure.map_dirac _
  have mu' : Measurable fun _ : Keep × Ends => () := measurable_const
  have r1 : keepLaw x₀ q ⊗ₘ η ≪ Γ₁.map Prod.fst := by
    have hR : Reaches (Measure.dirac ((),())) (keepLaw x₀ q ⊗ₘ η) (fun _ : Keep × Ends => ()) (fun _ : Keep × Ends => ()) univ Γ₁ := c4
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply measurable_fst hA] at h0
    refine measure_eq_zero_iff_ae_notMem.2 ((hR.first mu' ?_ ?_ hA (measure_eq_zero_iff_ae_notMem.1 h0)).mono fun x h => h (mem_univ x))
    · exact unit_ac (by rw [ed]; exact Measure.dirac_ne_zero) _
    · exact unit_ac (by rw [Ne, Measure.map_eq_zero_iff mu'.aemeasurable]; exact IsProbabilityMeasure.ne_zero _) _
  -- the lift
  let R : Explored → Keep × Ends := fun r => (keep r,endsAt r)
  have mR : Measurable R := mk.prodMk endsAt_measurable
  have eR : Λ.map R = keepLaw x₀ q ⊗ₘ η := eη
  have l1 : Γ₁.map Prod.fst ≪ Λ.map R := eR ▸ c1.left
  have l2 : Γ₁.map Prod.snd ≪ Λ.map R := eR ▸ c1.right
  have eL := lift_map (μ := Λ) (ν := Λ) mR mR l1 l2
  have hne : NeZero Λ := ⟨IsProbabilityMeasure.ne_zero _⟩
  refine ⟨lift Λ Λ R R Γ₁,inferInstance,lift_fst mR l1,lift_snd mR l2,?_,?_⟩
  · have h := P1998.reach_lift (ι := Unit) (μ := Λ) (ν := Λ) mR mR (Γ := fun _ => Γ₁) (fun _ => l2) (by rw [sum_unit, eR]; exact r1)
    rwa [sum_unit] at h
  · have mb : Measurable fun r : (Keep × Ends) × (Keep × Ends) => (r.1.1,r.2.1) := measurable_fst.fst.prodMk measurable_snd.fst
    have d : ∀ {Q : Keep × Keep → Prop}, (∀ᵐ u ∂Θ, Q u) → ∀ᵐ r ∂Γ₁, Q (r.1.1,r.2.1) := fun h => ae_of_ae_map mb.aemeasurable (c2.ae_le h)
    have all := c3.and ((d aΘ).and ((d fΘ).and ((d hg').and ((d hβ).and (d hβ₀)))))
    rw [← eL] at all
    refine (ae_of_ae_map (mR.prodMap mR).aemeasurable all).mono fun r ⟨h1,h2,h3,h4,h5,h7⟩ => ?_
    exact explored_of h3.1 h3.2 ((alike_build idleEnds idleEnds).2 h2) h4 h5 (h7 0) h1

end CriticalFK.P2027
#print axioms CriticalFK.P2027.Gap2_of
