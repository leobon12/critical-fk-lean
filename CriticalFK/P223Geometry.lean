import CriticalFK.P223Observed
import CriticalFK.P220Conditional
import CriticalFK.S11StatementsPaths
import CriticalFK.P223Atoms

/-! U6.localVersions-geometry. P6.11 is applied to one special coupling: a
single coin decides for all copies at once whether they are drawn conditioned
on having a separating wall. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11

section coin
variable {X A : Type} [MeasurableSpace X] [MeasurableSpace A]

/-- The kernel conditioned on G; unchanged where G is null. -/
def condKernel (ρ : Kernel X A) {G : Set A} (hG : MeasurableSet G) : Kernel X A where
  toFun x := if ρ x G = 0 then ρ x else (ρ x G)⁻¹ • (ρ x).restrict G
  measurable' := by
    refine Measurable.ite ((ρ.measurable_coe hG) (measurableSet_singleton 0)) ρ.measurable ?_
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    exact (ρ.measurable_coe hG).inv.mul (ρ.measurable_coe (hs.inter hG))

theorem condKernel_apply (ρ : Kernel X A) {G : Set A} (hG : MeasurableSet G) (x : X) :
    condKernel ρ hG x = if ρ x G = 0 then ρ x else (ρ x G)⁻¹ • (ρ x).restrict G := rfl

instance (ρ : Kernel X A) [IsMarkovKernel ρ] {G : Set A} (hG : MeasurableSet G) :
    IsMarkovKernel (condKernel ρ hG) := ⟨fun x => ⟨by
  rw [condKernel_apply]
  split_ifs with h
  · exact measure_univ
  · simp only [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)⟩⟩

theorem smul_condKernel (ρ : Kernel X A) [IsMarkovKernel ρ] {G : Set A} (hG : MeasurableSet G)
    (x : X) : ρ x G • condKernel ρ hG x = (ρ x).restrict G := by
  rw [condKernel_apply]
  split_ifs with h
  · rw [h, zero_smul, Measure.restrict_eq_zero.2 h]
  · rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]

variable [StandardBorelSpace A] [Nonempty A]

theorem exists_iidKernel (ν : Kernel X A) [IsMarkovKernel ν] :
    ∃ π : Kernel X (ℕ → A), ∀ x, π x = Measure.infinitePi (fun _ : ℕ => ν x) := by
  obtain ⟨j, hj, hjlaw⟩ := ν.exists_measurable_map_eq_unitInterval
  let R : Measure (ℕ → unitInterval) := Measure.infinitePi (fun _ : ℕ => volume)
  have : IsProbabilityMeasure R := by dsimp [R]; infer_instance
  have hS : Measurable fun p : X × (ℕ → unitInterval) => fun s => j p.1 (p.2 s) :=
    measurable_pi_iff.2 fun s =>
      hj.comp (measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd))
  refine ⟨(Kernel.deterministic id measurable_id ×ₖ Kernel.const X R).map
    (fun p : X × (ℕ → unitInterval) => fun s => j p.1 (p.2 s)), fun x => ?_⟩
  have h1 : Measure.infinitePi (fun _ : ℕ => ν x) = R.map (fun u s => j x (u s)) := by
    have := Measure.infinitePi_map_pi (fun _ : ℕ => (volume : Measure unitInterval))
      (f := fun _ => j x) (fun _ => hj.of_uncurry_left)
    simpa only [hjlaw] using this.symm
  rw [h1]
  rw [Kernel.map_apply _ hS, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hS measurable_prodMk_left]
  rfl

/-- One coin for all copies: the marginals are ρ, and independent copies of
the conditioned law occur with positive weight wherever ρ charges G. -/
theorem exists_coinKernel (ρ : Kernel X A) [IsMarkovKernel ρ] {G : Set A} (hG : MeasurableSet G) :
    ∃ κ : Kernel X (ℕ → A), (∀ x s, (κ x).map (fun a => a s) = ρ x) ∧
      ∀ x, ρ x G ≠ 0 → Measure.infinitePi (fun _ : ℕ => condKernel ρ hG x) ≪ κ x := by
  obtain ⟨π, hπ⟩ := exists_iidKernel (condKernel ρ hG)
  obtain ⟨π', hπ'⟩ := exists_iidKernel (condKernel ρ hG.compl)
  refine ⟨⟨fun x => ρ x G • π x + ρ x Gᶜ • π' x, ?_⟩, fun x s => ?_, fun x hx => ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ((ρ.measurable_coe hG).mul (π.measurable_coe hs)).add
      ((ρ.measurable_coe hG.compl).mul (π'.measurable_coe hs))
  · change (ρ x G • π x + ρ x Gᶜ • π' x).map (fun a => a s) = ρ x
    have hs : Measurable fun a : ℕ → A => a s := measurable_pi_apply s
    rw [Measure.map_add _ _ hs, Measure.map_smul _ hs.aemeasurable,
      Measure.map_smul _ hs.aemeasurable, hπ, hπ',
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval, smul_condKernel, smul_condKernel,
      Measure.restrict_add_restrict_compl hG]
  · change _ ≪ ρ x G • π x + ρ x Gᶜ • π' x
    rw [← hπ x]
    exact (Measure.absolutelyContinuous_smul hx).trans
      (Measure.AbsolutelyContinuous.add_right Measure.AbsolutelyContinuous.rfl _)

end coin

theorem obsIx_countable : Countable ObsIx :=
  Function.Injective.countable (f := fun v : ObsIx => (v.win, v.charts)) fun v w h => by
    cases v; cases w; simpa using h

theorem exists_valid {K : Set ℂ} {U : Window} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∃ v : ObsIx, v.Valid K U := by
  obtain ⟨w, hKw, hw⟩ := exists_rational_cover hK (fun _ : Unit => points U)
    (fun _ => U.isOpen) (fun x hx => mem_iUnion.2 ⟨(), hKU hx⟩)
  have hb (b) (hb : b ∈ w) : bset b ⊆ points U := (hw b hb).choose_spec
  exact ⟨⟨w, w⟩, by rw [points_rwin]; exact hKw, (closure_rwin w).trans (iUnion₂_subset hb),
    fun b hbw => (closure_rball b).trans (hb b hbw), hKw⟩

/-- U6.localVersions-geometry. From P6.11 only the finite caller patterns are
used; the four statements of P6.1 and D6.6 give the measurability of walls,
lifts and half-layers. -/
theorem U6_localVersions_geometry_of (h1 : S11.P6_11) (ha : S10.U6_1a) (hb : S10.U6_1b)
    (hh : S10.U6_1h) (hf : S10.U6_1f_measurability) : S11.U6_localVersions_geometry := by
  intro d hd K U p q hB
  have hs : CallerFamilyMeasurable := ha.1.2
  obtain ⟨L, hL, hLgood⟩ := exists_liftFamily hb hh hf
  let _ : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
  let _ : Nonempty AuxiliaryField := ⟨addPhase 0 0⟩
  let _ : StandardBorelSpace CellPattern := pattern_standardBorel
  let _ : Countable ObsIx := obsIx_countable
  let _ : Nonempty {v : ObsIx // v.Valid K U} :=
    let ⟨v, hv⟩ := exists_valid hB.1 hB.2.1; ⟨⟨v, hv⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {v : ObsIx // v.Valid K U}
  let _ : Countable Side := side_countable
  obtain ⟨ei, hei⟩ := exists_surjective_nat CallerIx
  have hk : IsExteriorKernel U (exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let _ : IsMarkovKernel (exteriorKernel U) := hk.1
  let _ : IsProbabilityMeasure (auxiliaryLaw.map (localField U)) :=
    (Measure.isProbabilityMeasure_map_iff (P200.Aux.measurable_part U).aemeasurable).2 inferInstance
  let G : Set AuxiliaryField := {J | ∃ r, RingSeparates J r p q}
  have hG : MeasurableSet G := by
    have : G = ⋃ r, {J | RingSeparates J r p q} := by ext J; simp [G]
    rw [this]; exact MeasurableSet.iUnion fun r => measurable_ringSeparates hh r p q
  let f : ℕ → ℕ → ℕ → AuxiliaryField → CellPattern := fun v r i =>
    observed d L U p q (e v).1 r (ei i)
  have hfm (v r i) : Measurable (f v r i) := measurable_observed hs hh hL hd _ _ _
  obtain ⟨κ₀, hκ₀, hac⟩ := exists_coinKernel (exteriorKernel U) hG
  have hm₀ : ConditionalMarginals U κ₀ := fun s => Eventually.of_forall fun x => hκ₀ x s
  obtain ⟨v, hv, l, hl, hvl⟩ := select_index_and_list hfm (auxiliaryLaw.map (localField U))
    (condKernel (exteriorKernel U) hG) {x | exteriorKernel U x G ≠ 0}
    (fun r J => RingSeparates J r p q) noPattern
    (fun v r i J hr => if_neg fun h => hr h.1)
    (Eventually.of_forall fun x (hx : exteriorKernel U x G ≠ 0) => by
      rw [condKernel_apply, if_neg hx]
      exact Measure.ae_smul_measure (ae_restrict_mem hG) _)
    (by
      filter_upwards [h1 d hd K U p q hB κ₀ hm₀,
        P220.ae_conditional_copies U κ₀ hm₀ _ hLgood] with x hx1 hx2 hx
      refine (hac x hx).ae_le ?_
      filter_upwards [hx1, hx2] with J hJ1 hJ2 roots hr
      obtain ⟨w, hw, hfin⟩ := finite_observed (d := d) (L := L) (p := p) (q := q)
        hB.1 hJ2 (hJ1 roots hr).1
      obtain ⟨n, hn⟩ := he ⟨w, hw⟩
      refine ⟨n, hfin.subset (iUnion_mono fun s => ?_)⟩
      rintro _ ⟨i, rfl⟩
      exact ⟨ei i, by simp only [f, hn]⟩)
  refine ⟨fun x => rwin (e (v x)).1.win,
    (measurable_from_top (f := fun n : ℕ => rwin (e n).1.win)).comp hv, l, hl, fun κ hκ => ?_⟩
  filter_upwards [hvl, ae_all_iff.2 hκ, P220.ae_conditional_copies U κ hκ _ hLgood]
    with x hx hmarg hlift
  refine ⟨(e (v x)).2.1, (e (v x)).2.2.1, ?_⟩
  have h2 : ∀ᵐ a ∂exteriorKernel U x, a ∈ G → ∀ r i, f (v x) r i a ∈ l x := by
    rw [← ae_restrict_iff' hG, ← smul_condKernel _ hG]
    by_cases h0 : exteriorKernel U x G = 0
    · rw [h0, zero_smul]; exact ae_zero.symm ▸ mem_bot
    · exact Measure.ae_smul_measure (hx h0) _
  have h3 : ∀ᵐ J ∂κ x, ∀ s, J s ∈ G → ∀ r i, f (v x) r i (J s) ∈ l x := by
    refine ae_all_iff.2 fun s => ?_
    refine ae_of_ae_map (f := fun J : ExtensionArray => J s)
      (p := fun a => a ∈ G → ∀ r i, f (v x) r i a ∈ l x) (measurable_pi_apply s).aemeasurable ?_
    rw [hmarg s]; exact h2
  filter_upwards [h3, hlift] with J hJ hJL roots hr
  refine mem_of_observed hJL hr (e (v x)).2 fun s r i => ?_
  obtain ⟨m, rfl⟩ := hei i
  exact hJ s ⟨_, hr s⟩ r m

/-- U6.localVersions: the finite-support clause and the local reader clause
need no hypothesis. -/
theorem U6_localVersions_of (h1 : S11.P6_11) (ha : S10.U6_1a) (hb : S10.U6_1b)
    (hh : S10.U6_1h) (hf : S10.U6_1f_measurability) : S11.U6_localVersions :=
  ⟨U6_localVersions_atoms_of, U6_localVersions_geometry_of h1 ha hb hh hf, fun _ =>
    measurable_fst.prodMk ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_snd)⟩

end CriticalFK.P223
