import CriticalFK.P1990Bases
import CriticalFK.P1990Flags

/-! P1990, part 13: **shared ends for two surfaces**, `P1998.Gap4`, from the five pieces of `P1990Rel`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1990
open I01 P701 P1622 P598 P1998 K13

/-- The coupling for one coupling P of the fields. -/
theorem one_coupling (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (g1 : SignsApart) (g2 : SignsMove) (g3 : TwinRims) (g4 : MatesMeasurable) (g5 : FewCross) :
    ForPairs fun x y _ _ t => ∀ q q', IsExploration q (inputLaw x) → IsExploration q' (inputLaw y) → ∀ (z a : ℂ) (S : Finset ℂ), a ≠ 0 → ∀ U O V : Window, Inside O U → Inside V O →
      ∀ (ρ : ℝ) (P : Measure (Fields × Fields)) [IsProbabilityMeasure P], 0 < ρ → (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) → P.map Prod.fst ≪ fieldsLaw x →
      P.map Prod.snd ≪ fieldsLaw y → (∀ᵐ p ∂P, MovedFields t z a U S ρ p) → ∀ (n : ℕ) (η η' : Kernel Stand Ends) [IsMarkovKernel η] [IsMarkovKernel η'],
      (∀ᵐ e ∂standLaw x q, η e = freshLaw e.2) → (∀ᵐ e ∂standLaw y q', η' e = freshLaw e.2) →
      ∃ Γ : Measure ((Stand × Ends) × (Stand × Ends)), Couples (standLaw x q ⊗ₘ η) (standLaw y q' ⊗ₘ η') Γ ∧
        Γ.map (Prod.map (fun r => r.1.1) fun r => r.1.1) ≪ P ∧
        (∀ᵐ r ∂Γ, MovedEnds z a V O n ((r.1.1.2,r.1.2.1),r.1.2.2) ((r.2.1.2,r.2.2.1),r.2.2.2)) ∧
        Reaches P (standLaw x q ⊗ₘ η) (fun r => r.1.1) (fun r => r.1.1) {p | p.2 ∈ FirstOff (offBalls z a S ρ) n p.1.2} Γ := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V hO hV ρ P _ hρ haw p1 p2 hP n η η' _ _ hη hη'
  have im := hq.markov
  have im' := hq'.markov
  have ix := stand_prob (q := q) hC h6 hx.1
  have iy := stand_prob (q := q') hC h6 hy.1
  obtain ⟨Θ,cΘ,fΘ,pΘ,covΘ⟩ := bases_of hC h6 g1 g2 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha P p1 p2 (hP.mono fun p h => h.1)
  have iΘ := cΘ.finite
  have mff : Measurable (Prod.map (Prod.fst : Stand → Fields) (Prod.fst : Stand → Fields)) := measurable_fst.prodMap measurable_fst
  have mv : ∀ᵐ u ∂Θ, MovedFields t z a U S ρ (u.1.1,u.2.1) := ae_of_ae_map mff.aemeasurable (fΘ.ae_le hP)
  have a3 := g3 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U ρ hρ haw Θ cΘ mv pΘ
  obtain ⟨a4,a4'⟩ := g4 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U ρ hρ haw Θ cΘ mv pΘ
  have a5 := g5 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q hq (seen z a V) (seen z a O) (inside_seen ha hV)
  have b5 := ae_of_ae_map measurable_fst.aemeasurable (cΘ.left.ae_le a5)
  have b6 := ae_of_ae_map measurable_fst.aemeasurable (cΘ.left.ae_le hη)
  have b7 := ae_of_ae_map measurable_snd.aemeasurable (cΘ.right.ae_le hη')
  obtain ⟨g,mg,hg⟩ := mate_flags (M := fun k b (u : Stand × Stand) => Mates z a u.1.2 u.2.2 k b) a4 fun k b c u h h' => mates_right h h'
  obtain ⟨β,mβ,hβ⟩ := inner_flags (M := fun k (u : Stand × Stand) => Met (withBase u.1.2) k ∧ S11.InternalCaller (P598.caller (withBase u.1.2) k) (points (seen z a O)))
    fun k => a4' (seen z a O) k (seen_compact ha hO.1)
  have mV := meas_onSphere (seen z a V)
  have mG := offBalls_measurable z a S ρ
  obtain ⟨Γ,c1,c2,c3,c4⟩ := coupling_over (P := P) (φ := Prod.fst) (ψ := Prod.fst) measurable_fst measurable_fst cΘ covΘ η η' (firstOff_measurable mG n)
    (readX_measurable mg mβ mV n) (readY_measurable mg mβ mV n ha) (by
      filter_upwards [a3,b5,b6,b7,hg,hβ] with u h3 h5 h6 h7 h8 h9
      rw [h6, h7]
      exact fresh_ac ha ht hO hV h8 h9 h3.1 h3.2 h5 n)
  have mu : Measurable fun r : (Stand × Ends) × (Stand × Ends) => (r.1.1,r.2.1) := measurable_fst.fst.prodMk measurable_snd.fst
  refine ⟨Γ,c1,?_,?_,c4⟩
  · have h1 := (c2.map mff).trans fΘ
    rwa [Measure.map_map mff (measurable_fst.prodMap measurable_fst)] at h1
  · have d : ∀ {Q : Stand × Stand → Prop}, (∀ᵐ u ∂Θ, Q u) → ∀ᵐ r ∂Γ, Q (r.1.1,r.2.1) := fun h => ae_of_ae_map mu.aemeasurable (c2.ae_le h)
    filter_upwards [c3,d pΘ,d hg,d hβ] with r h1 h2 h3 h4
    exact ends_of ha h2 h3 h4 h1

theorem firstOff_eventually {z a : ℂ} (ha : a ≠ 0) (S : Finset ℂ) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) (n : ℕ) (e : Base) (s : Ends) :
    ∀ᶠ j in atTop, s ∈ FirstOff (offBalls z a S (ρ j)) n e := by
  have h := offBalls_eventually (z := z) ha S hρ
  have h1 : ∀ᶠ j in atTop, ∀ k ∈ Finset.range n, (put e k (s.1 k)).1 ∈ offBalls z a S (ρ j) ∧ ∀ i ∈ Finset.range n, (put e k (s.1 k)).2 i ∈ offBalls z a S (ρ j) :=
    (Finset.eventually_all _).2 fun k _ => (h _).and ((Finset.eventually_all _).2 fun i _ => h _)
  filter_upwards [h1,h s.2] with j h1 h2
  exact ⟨fun k hk _ => ⟨(h1 k (Finset.mem_range.2 hk)).1,fun i hi => (h1 k (Finset.mem_range.2 hk)).2 i (Finset.mem_range.2 hi)⟩,h2⟩

theorem shared_moves (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (g1 : SignsApart) (g2 : SignsMove) (g3 : TwinRims) (g4 : MatesMeasurable) (g5 : FewCross) : P1998.SharedMoves := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V hO hV ρ P _ hP n
  have im := hq.markov
  have im' := hq'.markov
  have ix := joint_prob (q := q) hC h6 hx.1
  have iy := joint_prob (q := q') hC h6 hy.1
  obtain ⟨η,iη,hη,eη⟩ := stand_fresh hC h6 hx.1 hq
  obtain ⟨η',iη',hη',eη'⟩ := stand_fresh hC h6 hy.1 hq'
  let R : Explored → Stand × Ends := fun r => (stand r,endsAt r)
  have mR : Measurable R := stand_measurable.prodMk endsAt_measurable
  choose Γ c1 c2 c3 c4 using fun j => one_coupling hC h6 g1 g2 g3 g4 g5 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V hO hV (ρ j) (P j)
    (hP.positive j) (hP.away j) (hP.left j) (hP.right j) (hP.moved j) n η η' hη hη'
  have iΓ : ∀ j, IsFiniteMeasure (Γ j) := fun j => (c1 j).finite
  have l1 : ∀ j, (Γ j).map Prod.fst ≪ (K13.jointInput x q).map R := fun j => by rw [eη]; exact (c1 j).left
  have l2 : ∀ j, (Γ j).map Prod.snd ≪ (K13.jointInput y q').map R := fun j => by rw [eη']; exact (c1 j).right
  have mB : ∀ j, MeasurableSet {p : Stand × Ends | p.2 ∈ FirstOff (offBalls z a S (ρ j)) n p.1.2} := fun j => firstOff_measurable (offBalls_measurable z a S (ρ j)) n
  have eΓ : ∀ j, (lift (K13.jointInput x q) (K13.jointInput y q') R R (Γ j)).map (Prod.map R R) = Γ j := fun j => lift_map mR mR (l1 j) (l2 j)
  have mRR := mR.prodMap mR
  have m1 : Measurable fun r : Stand × Ends => r.1.1 := measurable_fst.fst
  refine ⟨fun j => R ⁻¹' {p | p.2 ∈ FirstOff (offBalls z a S (ρ j)) n p.1.2},fun j => lift (K13.jointInput x q) (K13.jointInput y q') R R (Γ j),fun j => mR (mB j),
    ae_of_all _ fun r => (firstOff_eventually ha S hP.shrinks n r.2.1.1 (endsAt r)).exists,fun j => ⟨⟨inferInstance,lift_fst mR (l1 j),lift_snd mR (l2 j)⟩,?_,?_,?_⟩⟩
  · have h1 := c2 j
    rw [← eΓ j, Measure.map_map (m1.prodMap m1) mRR] at h1
    exact h1
  · have h1 := c3 j
    rw [← eΓ j] at h1
    exact ae_of_ae_map mRR.aemeasurable h1
  · have h1 := c4 j
    rw [← eη] at h1
    exact reaches_lift mR mR m1 m1 (mB j) (l2 j) h1

end CriticalFK.P1990
#print axioms CriticalFK.P1990.shared_moves
