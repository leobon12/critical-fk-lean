import CriticalFK.P1702Pieces
import CriticalFK.P1702Limit

/-! P1702: the full comparison of the loops, from the four facts of `P1702Pieces`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1702
open I01 S48 P1637 P594 P654

section one
variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {y : Y}

theorem rim_jordan (h : Ready Φ x q e y) (s : Bool) {a : List ℕ} {i : ST3.Occurrence (T.disk (Φ.node ((q y).2.2 s) [])).2}
    (hi : P1701.Traces Φ ((q y).2.2 s) [] a i) : LQGMetric.JordanMap.IsJordanCurve (Φ.view ((q y).2.2 s) a '' sphere 0 1) := by
  have hd := h.regular s []
  have hinf : OnePoint.infty ∉ (ST3.occurrenceLoop i).trace := fun hx => by
    obtain ⟨w, -, hw⟩ := hd.2.2.2.2.2 i hx; exact OnePoint.coe_ne_infty w hw
  have hJ := P39.planeTrace_jordan (hd.2.2.2.2.1.1 i) hinf
  have hp : P39.planeTrace (ST3.occurrenceLoop i) = Φ.view ((q y).2.2 s) a '' sphere 0 1 := by
    have h1 : (ST3.occurrenceLoop i).trace = OnePoint.some '' (Φ.view ((q y).2.2 s) a '' sphere 0 1) := hi.2.2.1
    exact (congrArg (OnePoint.some ⁻¹' ·) h1).trans (OnePoint.coe_injective.preimage_image _)
  rwa [hp] at hJ

/-- Address of the loops, in both directions. -/
theorem Ready.addresses (h : Ready Φ x q e y) : ∃ adr : (Σ s, ST3.Occurrence (rootDisk Φ (q y).2 s).2) → List ℕ,
    (∀ i : (Σ s, ST3.Occurrence (rootDisk Φ (q y).2 s).2), P1701.Traces Φ ((q y).2.2 i.1) [] (adr i) i.2) ∧
    ∀ s a, a ≠ [] → Φ.positive ((q y).2.2 s) a = true → ∃ i, adr ⟨s, i⟩ = a := by
  have h1 : ∀ i : Σ s, ST3.Occurrence (rootDisk Φ (q y).2 s).2, ∃ a, P1701.Traces Φ ((q y).2.2 i.1) [] a i.2 :=
    fun i => P1701.address_exists (h.good i.1) (h.tame.mesh i.1) i.2
  choose adr hadr using h1
  refine ⟨adr, hadr, fun s a h0 hp => ?_⟩
  have hG := P1701.geo_of (h.good s)
  obtain ⟨i, hi⟩ := P1701.loop_exists hG a [] h0 hp
  refine ⟨i, ?_⟩
  have h2 := hadr ⟨s, i⟩
  have h3 : OnePoint.some '' (Φ.view ((q y).2.2 s) (adr ⟨s, i⟩) '' sphere 0 1) = OnePoint.some '' (Φ.view ((q y).2.2 s) a '' sphere 0 1) :=
    h2.2.2.1.symm.trans hi.2.2.1
  exact address_unique hG (h.regular s) h2.2.1 hp (rim_jordan h s h2) (OnePoint.coe_injective.image_injective h3)

theorem Ready.redLimit (h : Ready Φ x q e y) :
    Tendsto (fun j => (palmRed (x.primary.finite j y) : ℝ) / x.primary.scale j) atTop (𝓝 (q y).2.1) := by
  have h1 := h.len [0]
  have e1 : (q y).2.1 * Φ.size ((q y).2.2 (P661.sideOf [0]).1) (P661.sideOf [0]).2 = (q y).2.1 := mul_one _
  rw [e1] at h1
  refine h1.congr fun j => ?_
  obtain ⟨pair, hp⟩ := (h.finite j).cut
  have h2 : diskPerimeter [0] (x.primary.finite j y) = palmRed (x.primary.finite j y) := by
    have h3 : diskPerimeter [0] (x.primary.finite j y) = pair.2.filling.1 := by
      simp [diskPerimeter, finiteCaller, hp, freshCaller, descendCaller]
    rw [h3]
    unfold embeddedCut at hp
    obtain ⟨c, -, hp⟩ := Option.bind_eq_some_iff.mp hp
    split_ifs at hp
    cases Option.some.inj hp
    rfl
  rw [h2]

/-- **The loops**, from the pieces. -/
theorem Ready.loops (h : Ready Φ x q e y) (h1 : CentralNear) (h2 : ChildNear) (h3 : ChildLength) (h4 : LoopsCaptured) :
    S09.FullLoopComparison (fun j => (x.finiteMarked j y).1) (x.sphere y).1 (x.primary.placement y) := by
  obtain ⟨b, hb1, hb2⟩ := h.fits.loops
  obtain ⟨adr, hadr, hall⟩ := h.addresses
  have hsimple := h.fits.simple
  let O := (Σ s, ST3.Occurrence (rootDisk Φ (q y).2 s).2) ⊕ Unit
  let fin : ∀ j, O → P1655.Ring (x.primary.finite j y) := fun j =>
    Sum.elim (fun i => around (x.primary.finite j y) (sideAddress i.1 (adr i))) fun _ => (markedLoop (x.primary.finite j y)).loop
  let lim : O → ST3.Loop := fun u => ST3.occurrenceLoop (b u)
  have ctr : lim (.inr ()) = (x.sphere y).2.1 := hb1
  have near : ∀ u, Tendsto (fun j => ST3.dLoop (placedLoop x y j (fin j u)) (lim u)) atTop (𝓝 0) := by
    rintro (i | ⟨⟩)
    · have a1 := hadr i
      refine h2 Ω Z Y T Φ x q e y h i.1 (adr i) a1.1 a1.2.1 (lim (.inl i)) (hsimple.1 _) ?_
      refine (hb2 i).1.trans (congrArg _ ?_)
      have a2 : (ST3.occurrenceLoop i.2).trace = OnePoint.some '' (Φ.view ((q y).2.2 i.1) (adr i) '' sphere 0 1) := a1.2.2.1
      change OnePoint.some ⁻¹' (ST3.occurrenceLoop i.2).trace = _
      rw [a2]; exact OnePoint.coe_injective.preimage_image _
    · rw [ctr]; exact h1 Ω Z Y T Φ x q e y h
  have hE : Real.exp (x.height y) ≠ 0 := (Real.exp_pos _).ne'
  have lens : ∀ u, Tendsto (fun j => (S03.bluePerimeter (ST1.representative (x.primary.finite j y).2.1.1.1) (fin j u) : ℝ) /
        S03.B (ST4.size (x.primary.finite j y).1)) atTop (𝓝 (S09.intrinsicLength (x.sphere y).1.1.1 (lim u))) ∧
      Tendsto (fun j => (S03.redPerimeter (ST1.representative (x.primary.finite j y).2.1.1.1) (fin j u) : ℝ) /
        S03.B (ST4.size (x.primary.finite j y).1)) atTop (𝓝 (S09.intrinsicLength (x.sphere y).1.1.1 (lim u))) := by
    rintro (i | ⟨⟩)
    · have a1 := hadr i
      have a2 : S09.intrinsicLength (x.sphere y).1.1.1 (lim (.inl i)) * Real.exp (x.height y) =
          (q y).2.1 * Φ.size ((q y).2.2 i.1) (adr i) := (hb2 i).2.trans (congrArg _ a1.2.2.2)
      obtain ⟨c1, c2⟩ := h3 Ω Z Y T Φ x q e y h i.1 (adr i) a1.1 a1.2.1
      have d1 := h.unitLength c1
      have d2 := h.unitLength c2
      rw [← a2, mul_div_cancel_right₀ _ hE] at d1 d2
      exact ⟨d1, d2⟩
    · have a2 : S09.intrinsicLength (x.sphere y).1.1.1 (lim (.inr ())) * Real.exp (x.height y) = (q y).2.1 := by
        rw [ctr]; exact h.fits.length
      have d1 := h.unitLength h.blue
      have d2 := h.unitLength h.redLimit
      rw [← a2, mul_div_cancel_right₀ _ hE] at d1 d2
      exact ⟨d1, d2⟩
  have apart : ∀ u v : O, u ≠ v → ∀ᶠ j in atTop, fin j u ≠ fin j v := fun u v huv => by
    have hne : lim u ≠ lim v := fun he => by
      have h5 := hsimple.2 (b u) (b v) (fun h => huv (b.injective h))
      have h6 : (ST3.occurrenceLoop (b u)).trace.Nonempty := range_nonempty _
      have he' : ST3.occurrenceLoop (b u) = ST3.occurrenceLoop (b v) := he
      rw [he', disjoint_self] at h5
      rw [he'] at h6
      exact h6.ne_empty h5
    have hpos : 0 < dist (lim u) (lim v) := dist_pos.2 hne
    filter_upwards [(near u).eventually (gt_mem_nhds (half_pos hpos)), (near v).eventually (gt_mem_nhds (half_pos hpos))] with j a1 a2 he
    rw [he] at a1
    have a3 : dist (placedLoop x y j (fin j v)) (lim u) < dist (lim u) (lim v) / 2 := a1
    have a4 : dist (placedLoop x y j (fin j v)) (lim v) < dist (lim u) (lim v) / 2 := a2
    have := dist_triangle_left (lim u) (lim v) (placedLoop x y j (fin j v))
    linarith
  refine ⟨fun j i => P1656.loopH (x.primary.finite j y) (x.primary.placement y j) i,
    fun j i => ⟨P1656.loopH_injective _ _ _, P1656.loopH_range _ _ _⟩, fun ε hε => ?_⟩
  obtain ⟨F, hF, hcap⟩ := h4 Ω Z Y T Φ x q e y h ε hε
  have hlarge : {u : O | ε < (lim u).diameter}.Finite :=
    Set.Finite.preimage (f := b) (s := {i | ε < (ST3.occurrenceLoop i).diameter}) b.injective.injOn (ST3.finite_large_occurrences _ ε hε)
  have hsel : ∀ i : Bool × List ℕ, ∃ u : O, i ∈ F → ∀ j, fin j u = around (x.primary.finite j y) (sideAddress i.1 i.2) := fun i => by
    by_cases hi : i ∈ F
    · obtain ⟨k, hk⟩ := hall i.1 i.2 (hF i hi).1 (hF i hi).2
      refine ⟨.inl ⟨i.1, k⟩, fun _ j => ?_⟩
      change around _ (sideAddress i.1 (adr ⟨i.1, k⟩)) = _
      rw [hk]
    · exact ⟨.inr (), fun h => absurd h hi⟩
  choose sel hsel using hsel
  let U : Finset O := insert (.inr ()) (F.image sel ∪ hlarge.toFinset)
  have e1 : ∀ᶠ j in atTop, ∀ u ∈ U, ST3.dLoop (placedLoop x y j (fin j u)) (lim u) < ε ∧
      |(S03.bluePerimeter (ST1.representative (x.primary.finite j y).2.1.1.1) (fin j u) : ℝ) /
        S03.B (ST4.size (x.primary.finite j y).1) - S09.intrinsicLength (x.sphere y).1.1.1 (lim u)| < ε ∧
      |(S03.redPerimeter (ST1.representative (x.primary.finite j y).2.1.1.1) (fin j u) : ℝ) /
        S03.B (ST4.size (x.primary.finite j y).1) - S09.intrinsicLength (x.sphere y).1.1.1 (lim u)| < ε :=
    (Filter.eventually_all_finset U).2 fun u _ => ((near u).eventually (gt_mem_nhds hε)).and
      ((Metric.tendsto_nhds.1 (lens u).1 ε hε).and (Metric.tendsto_nhds.1 (lens u).2 ε hε))
  have e2 : ∀ᶠ j in atTop, ∀ u ∈ U, ∀ v ∈ U, u ≠ v → fin j u ≠ fin j v :=
    (Filter.eventually_all_finset U).2 fun u _ => (Filter.eventually_all_finset U).2 fun v _ => by
      by_cases huv : u = v
      · exact Eventually.of_forall fun _ hn => absurd huv hn
      · exact (apart u v huv).mono fun _ hj _ => hj
  filter_upwards [e1, e2, hcap] with j a1 a2 a3
  have hinj : InjOn (fin j) (U : Set O) := fun u hu v hv he => by
    by_contra hn; exact a2 u hu v hv hn he
  let g := Equiv.Set.imageOfInjOn (fin j) (U : Set O) hinj
  refine ⟨fin j '' U, b '' U, g.symm.trans (Equiv.Set.image b U b.injective), fun i => ?_, fun i hi => ?_, fun k hk => ?_⟩
  · obtain ⟨u, rfl⟩ := g.surjective i
    have e3 : ((g.symm.trans (Equiv.Set.image b U b.injective)) (g u)).val = b u.val := by
      change (Equiv.Set.image b U b.injective (g.symm (g u))).val = _
      rw [g.symm_apply_apply]; rfl
    let P : ST3.Occurrence (x.sphere y).1.1.2 → Prop := fun k => ST3.dLoop (placedLoop x y j (fin j u)) (ST3.occurrenceLoop k) < ε ∧
      |(S03.bluePerimeter (ST1.representative (x.primary.finite j y).2.1.1.1) (fin j u) : ℝ) /
        S03.B (ST4.size (x.primary.finite j y).1) - S09.intrinsicLength (x.sphere y).1.1.1 (ST3.occurrenceLoop k)| < ε ∧
      |(S03.redPerimeter (ST1.representative (x.primary.finite j y).2.1.1.1) (fin j u) : ℝ) /
        S03.B (ST4.size (x.primary.finite j y).1) - S09.intrinsicLength (x.sphere y).1.1.1 (ST3.occurrenceLoop k)| < ε
    have key : P (b u.val) := a1 u.1 u.2
    exact Eq.mpr (congrArg P e3) key
  · refine a3 i (fun he => hi ⟨.inr (), Finset.mem_insert_self _ _, he.symm⟩) fun k hk he => hi ⟨sel k, ?_, (hsel k hk j).trans he.symm⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))
  · by_contra hn
    obtain ⟨u, rfl⟩ := b.surjective k
    exact hk ⟨u, Finset.mem_insert_of_mem (Finset.mem_union_right _ (hlarge.mem_toFinset.2 (not_le.1 hn))), rfl⟩

/-- **`BareSpatial` at a good sample, from the pieces.** -/
theorem Ready.bare (h : Ready Φ x q e y) (h1 : CentralNear) (h2 : PlacedPositive) (h3 : ChildNear) (h4 : ChildLength)
    (h5 : LoopsCaptured) : BareSpatial x y where
  positive := h2 Ω Z Y T Φ x q e y h
  mesh := h.flagMesh
  area := h.area
  loops := h.loops h1 h3 h4 h5
  central := h.central (h1 Ω Z Y T Φ x q e y h)
  filling := h.filling
  degree := h.degree
  unit := h.unit

end one
end CriticalFK.P1702
#print axioms CriticalFK.P1702.Ready.bare
