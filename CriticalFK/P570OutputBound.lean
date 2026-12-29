import CriticalFK.P570Output

/-! (9.11), p.170: all outputs of one sample together. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {η₀ : ℝ}

/-- The bound for one output. -/
theorem output_bound (k : Known x ξ D η₀) {C₀ : ℝ≥0} (hC₀ : (C₀ : ℝ) = upperReal x ξ D)
    (hE : S17.Splicing (x.passage ξ.val 0)) (hpos : (x.passage ξ.val 0).PositiveUnits) {N : ℕ} (hN : 1 ≤ N)
    {ω : OrdinaryProposalSample Ω} (hreg : Regular x ξ D C₀ ω.1.1)
    (hsm : Small (visitWitness x ξ D η₀) (upperReal x ξ D) (visitChoice x ξ D η₀).1 ((visitErrors x ξ D η₀).1 N))
    (huniq : ∃ γ₀ : C(ℝ, prototypeChart.1), ∀ γ, S18.ArcGeodesic (visitMetric x ξ D ω) (visitWitness x ξ D η₀).W
      (visitWitness x ξ D η₀).p₀ (visitWitness x ξ D η₀).p₁
      ((visitWitness x ξ D η₀).length (visitMetric x ξ D ω)).toReal γ → γ = γ₀)
    (hover : S15.OverlapAtMost shellGeometry (modification x ξ D).2.multiplicity
      ((((modification x ξ D).2.codes N).filter
        (fun c => ordinaryFields x ω.1 ∈ (modification x ξ D).2.aligned c)).image actualShell))
    (hrel : ω ∈ relaxedEvent x ξ D η₀ ((visitErrors x ξ D η₀).1 N)) :
    (visitFamily x ξ D η₀).outputWeight N ω ≤ ENNReal.ofReal
      (outputFactor x ξ D * (visitChoice x ξ D η₀).1 * (visitWitness x ξ D η₀).A * N) := by
  obtain ⟨⟨hch, her, hle, hsa, -, -⟩, -⟩ := k.valid
  obtain ⟨-, -, hcodes, -⟩ := k.covers
  obtain ⟨γ₀, hγ₀⟩ := huniq
  have hA := k.safe.2.2.2.2.2.2.2.2.2.1
  have hA2 := k.safe.2.2.2.2.2.2.2.2.2.2.2.1
  have hKU := k.safe.2.2.2.2.2.1
  obtain ⟨-, -, hlenu⟩ := relaxed_length k.safe hsm hrel
  have hηC : (visitChoice x ξ D η₀).1 ≤ upperReal x ξ D := by
    have h1 := k.eta_lt.trans_le (min_le_right _ _); linarith [k.eta_pos]
  set y := (modification x ξ D).1 with hy
  set v := visitWitness x ξ D η₀ with hv
  set η := (visitChoice x ξ D η₀).1 with hη
  set ε := (visitErrors x ξ D η₀).1 N with hε
  set ℓ := (v.length (visitMetric x ξ D ω)).toReal with hℓ
  let S := ((visitFamily x ξ D η₀).entries N).filter (fun e => ω ∈ (visitFamily x ξ D η₀).eligible N e)
  let wt : ℤ → ℝ := fun i => S18.weight ξ.val i
  have hw0 : ∀ i, 0 < wt i := fun i => Real.rpow_pos_of_pos two_pos _
  have hout : (visitFamily x ξ D η₀).outputWeight N ω =
      ENNReal.ofReal (∑ e ∈ S, wt (actualShell (entryOf e).1).label) := by
    rw [outputWeight_sum _ N rfl (label_eq ..) (xi_eq ..), ENNReal.ofReal_sum_of_nonneg fun e _ => (hw0 _).le,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by rw [indicator_apply]
  have hS : ∀ e ∈ S, e ∈ (((modification x ξ D).2.codes N) ×ˢ Finset.range (y.count + 1)).image
      (Encodable.encode (α := VisitEntry)) ∧
      ordinaryFields x ω.1 ∈ (modification x ξ D).2.aligned (entryOf e).1 ∧
      S18.ArcGeodesic (visitMetric x ξ D ω) v.W v.p₀ v.p₁ ℓ γ₀ ∧ range γ₀ ⊆ v.K ∧
      ∃ s t : ℝ, S18.GainInterval (x.passage ξ.val 0) ω.1.1 v.U
        {z | z.1 ∈ S15.enlargedDisk shellGeometry (actualShell (entryOf e).1)} γ₀ ℓ C₀ y.saving
        (wt ((actualShell (entryOf e).1).label + y.offset))
        ((y.chamber + 12 * y.error) * wt ((actualShell (entryOf e).1).label + y.offset)) y.length s t := by
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    rw [entries_eq] at h1
    rw [eligible_eq] at h2
    obtain ⟨-, h3, L, γ, hγ, hγK, s, t, hg⟩ := measurableCore_subset _ _ h2.1
    have hL : ℓ = L := by
      rw [hℓ, show v.length (visitMetric x ξ D ω) = ENNReal.ofReal L from hγ.2.2.2.2.2.2.2,
        ENNReal.toReal_ofReal hγ.1]
    rw [← hL] at hγ hg
    obtain rfl := hγ₀ γ hγ
    refine ⟨h1, h3, hγ, hγK, s, t, ?_⟩
    rw [hC₀]
    exact hg
  choose! l r hlr using fun e he => (hS e he).2.2.2.2
  -- the number of entries with one label
  have hlab : ∀ i : ℤ, (((S.filter (fun e => (actualShell (entryOf e).1).label = i)).card : ℕ) : ℝ) * wt i ≤
      (2 * ((modification x ξ D).2.multiplicity * (y.count + 1) : ℕ) *
        (2 * (y.chamber + 12 * y.error) / y.length) + 1) * (3 * η * v.A) / (y.saving * wt y.offset) := by
    intro i
    have hum := P375.weight_add ξ.val i y.offset
    have hu := hw0 (i + y.offset)
    have hSi : ∀ e ∈ S.filter (fun e => (actualShell (entryOf e).1).label = i),
        e ∈ S ∧ (actualShell (entryOf e).1).label = i := fun e he => Finset.mem_filter.1 he
    have hgi : ∀ e ∈ S.filter (fun e => (actualShell (entryOf e).1).label = i),
        S18.GainInterval (x.passage ξ.val 0) ω.1.1 v.U
        {z | z.1 ∈ S15.enlargedDisk shellGeometry (actualShell (entryOf e).1)} γ₀ ℓ C₀ y.saving
        (wt (i + y.offset)) ((y.chamber + 12 * y.error) * wt (i + y.offset)) y.length (l e) (r e) := by
      intro e he
      have := hlr e (hSi e he).1
      rwa [(hSi e he).2] at this
    have hcount := label_gain (S.filter (fun e => (actualShell (entryOf e).1).label = i))
      (M := (modification x ξ D).2.multiplicity * (y.count + 1)) (B := (y.chamber + 12 * y.error) * wt (i + y.offset))
      (b := y.length * wt (i + y.offset) / 2) (gain := y.saving * wt (i + y.offset)) (tot := 3 * η * v.A) l r
      (fun e => Icc (l e) (r e) ∩ γ₀ ⁻¹' {z | z.1 ∈ S15.enlargedDisk shellGeometry (actualShell (entryOf e).1)})
      (by positivity) (by positivity)
      (fun e he => by
        obtain ⟨-, g2, -, g4, g5, -⟩ := hgi e he
        exact ⟨g2, g4, measurableSet_Icc.inter ((Metric.isOpen_ball.preimage
          (continuous_subtype_val.comp γ₀.continuous)).measurableSet), inter_subset_left, g5⟩)
      (fun t => by
        refine le_trans (Finset.card_le_card fun e he => ?_) (entry_overlap (z := (γ₀ t).1) _ hover
          (S.filter (fun e => (actualShell (entryOf e).1).label = i))
          (fun e he => ⟨(hS e (hSi e he).1).1, (hS e (hSi e he).1).2.1⟩) i (fun e he => (hSi e he).2))
        simp only [Finset.mem_filter, mem_inter_iff, mem_preimage, mem_ofPred_eq] at he ⊢
        exact ⟨he.1, he.2.2⟩)
      (fun S' hS' hdis => by
        rcases S'.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
        · have := k.eta_pos; simp; positivity
        obtain ⟨-, -, hγ, hγK, -⟩ := hS e₀ (hSi e₀ (hS' he₀)).1
        have hF : ENNReal.ofReal (C₀ - η) * ENNReal.ofReal ℓ ≤
            S17.F_U (x.passage ξ.val 0) ω.1.1 v.U v.p₀ v.p₁ + ENNReal.ofReal ((1 + C₀) * ε) := by
          have h4 := hrel.2.2.2.1
          rw [hC₀]
          have hr : v.length (visitMetric x ξ D ω) = ENNReal.ofReal ℓ := hγ.2.2.2.2.2.2.2
          rw [← hr]; exact h4
        have := disjoint_gain hE hpos hreg.circuits hreg.metric hreg.upper hγ (hγK.trans hKU) S'
          (mul_pos hle hu) (mul_pos hsa hu).le (fun e he => hgi e (hS' he)) hdis (by rw [hC₀]; exact hηC) hsm.1 hF
        refine this.trans ?_
        rw [hC₀]
        nlinarith [hsm.2.2.2, hsm.2.1, k.eta_pos])
    have hq : 2 * (((modification x ξ D).2.multiplicity * (y.count + 1) : ℕ) : ℝ) *
        ((y.chamber + 12 * y.error) * wt (i + y.offset)) / (y.length * wt (i + y.offset) / 2) =
        2 * (((modification x ξ D).2.multiplicity * (y.count + 1) : ℕ) : ℝ) *
          (2 * (y.chamber + 12 * y.error) / y.length) := by
      field_simp
    rw [hq] at hcount
    rw [le_div_iff₀ (mul_pos hsa (hw0 _))]
    refine le_trans (le_of_eq ?_) hcount
    rw [show wt (i + y.offset) = wt i * wt y.offset from hum]
    ring
  rw [hout]
  refine ENNReal.ofReal_le_ofReal ((sum_labels S (fun e => (actualShell (entryOf e).1).label) hN wt ?_
    (fun e he => ?_) hlab).trans (le_of_eq ?_))
  · have := k.eta_pos; have := hw0 y.offset; positivity
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (hS e he).1
    have := hcodes N _ (Finset.mem_product.1 hp).1
    rw [entryOf_encode]; exact ⟨this.1, this.2.1⟩
  · simp only [outputFactor, ← hy]
    ring

end CriticalFK.P570
