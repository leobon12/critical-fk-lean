import CriticalFK.P469PerimeterLaw
import IGBlueprint.Lib.N79_1Standard

/-! The nested lengths of the marked-disk sample are almost measurable, and the
decoded path is a measurable function of them, at every perimeter and almost every label. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P770
open S41 S44 P469

abbrev Nests := S07.Side → S42.Nest

theorem nests_aemeasurable (hB : Q14_beads) : AEMeasurable duoNests duoLaw := by
  refine AEMeasurable.of_eval fun s => AEMeasurable.of_eval fun σ => ?_
  have h := (hB.2.1 σ.length).eval (ofSide7 s)
  have h' := h.eval σ
  refine h'.congr (ae_of_all _ fun x => ?_)
  simp [lensUpTo, S42.Nest.upToLevel, duoNests]

/-- A Borel version `n` of the nested lengths and a Borel reader `D` of the path. -/
def HasReader (c : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ (n : DiskInput → Nests) (D : Nests → S07.CornerPath), Measurable n ∧ Measurable D ∧
    ∀ᵐ w ∂S07.signedInputLaw z c,
      duoNests (duoOf c w) = n w ∧ decodeNests (duoNests (duoOf c w)) = D (duoNests (duoOf c w))

theorem reader_ae (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (h12 : S42.Q12_pair) (c : ℝ) :
    ∃ (n : DiskInput → Nests) (D : Nests → S07.CornerPath), Measurable n ∧ Measurable D ∧
      ∀ᵐ z ∂volume.restrict F04.positiveQuadrant, ∀ᵐ w ∂S07.signedInputLaw z c,
        duoNests (duoOf c w) = n w ∧
          decodeNests (duoNests (duoOf c w)) = D (duoNests (duoOf c w)) := by
  have : StandardBorelSpace HField := S15O3.stdFld hWin
  have : StandardBorelSpace (Option (ℝ × (ℝ × ℝ))) := Lib.N79_1Std.option_standard
  have : StandardBorelSpace S42.Nest := inferInstance
  have : StandardBorelSpace Nests := inferInstance
  have : Nonempty S07.CornerPath := ⟨(0, S05.constantLengths 0)⟩
  have : Nonempty Nests := ⟨fun _ _ => none⟩
  obtain ⟨G, hG, hg, hGa, hi⟩ := exists_gauge_set
  have hN := nests_aemeasurable hB
  have hgn : ∀ᵐ x ∂duoLaw, duoNests (gaugeDuo G x) = duoNests x :=
    (ae_gauge_nests hB hF h12 hg hGa).mono fun x hx => funext fun s => hx.1 _
  obtain ⟨g, hgm, hge⟩ := exists_ae_measurable_factor (ψ := duoNests)
    (measurable_gaugeDuo hG) hN (hgn.mono fun _ h => h.symm)
  obtain ⟨V, hVm, _, hV⟩ := nest_pair_decoded hF h12
  obtain ⟨D, hD, hDe⟩ := exists_ae_measurable_factor (ψ := decodeNests)
    hN.measurable_mk hVm.snd (by
      filter_upwards [hV, hN.ae_eq_mk] with x hv he
      rw [← he]; exact (decodeNests_eq hv).symm)
  have ht := link_ae_gauge hL c hG hg hi
    (P := fun x => duoNests x = g x ∧ decodeNests (duoNests x) = D (duoNests x)) (by
      filter_upwards [hgn, hge, hDe, hV, hN.ae_eq_mk] with x h1 h2 h3 h4 h5
      rw [h1]
      refine ⟨h2, ?_⟩
      rw [decodeNests_eq h4, h3, ← h5])
  have hn := input_nests_eq_gauge hL hB hF h12 c hG hg hGa hi
  refine ⟨fun w => g (gaugeDuo G (borelDuo c w)), D,
    hgm.comp ((measurable_gaugeDuo hG).comp (measurable_borelDuo c)), hD, ?_⟩
  filter_upwards [ht, hn, ae_restrict_mem measurableSet_quadrant] with z hzt hzn hz
  filter_upwards [hzt, hzn, borelDuo_ae_eq hz c] with w hw hn he
  have heq : duoNests (duoOf c w) = duoNests (gaugeDuo G (duoOf c w)) :=
    funext fun s => hn (ofSide7 s)
  rw [he, heq]
  exact hw

theorem measurable_scaleNest (a : ℝ) : Measurable (scaleNest a) := by
  refine measurable_pi_iff.2 fun σ => ?_
  have hs : Measurable (some : ℝ × (ℝ × ℝ) → Option (ℝ × (ℝ × ℝ))) := MoT.measurable_some
  have h : Measurable fun o : Option (ℝ × (ℝ × ℝ)) =>
      o.elim (none : Option (ℝ × (ℝ × ℝ))) fun p => some (a * p.1, (a * p.2.1, a * p.2.2)) :=
    S04J0.measurable_elim none (hs.comp (by fun_prop))
  have h' := h.comp (measurable_pi_apply (X := fun _ : List ℕ => Option (ℝ × (ℝ × ℝ))) σ)
  convert h' using 1
  funext N
  dsimp only [Function.comp_def, scaleNest]
  cases N σ <;> rfl

theorem scaleNest_inv {a : ℝ} (ha : a ≠ 0) (N : S42.Nest) :
    scaleNest a⁻¹ (scaleNest a N) = N := by
  funext σ
  dsimp only [scaleNest]
  cases N σ with
  | none => rfl
  | some p => simp [inv_mul_cancel_left₀ ha]

theorem measurable_scaleNests (a : ℝ) :
    Measurable fun (N : Nests) (s : S07.Side) => scaleNest a (N s) :=
  measurable_pi_iff.2 fun s => (measurable_scaleNest a).comp (measurable_pi_apply s)

theorem reader_scaled (hScale : Q14_scale) {c : ℝ} {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    {n : DiskInput → Nests} {D : Nests → S07.CornerPath} (hn : Measurable n) (hD : Measurable D)
    (h : ∀ᵐ w ∂S07.signedInputLaw z c,
      duoNests (duoOf c w) = n w ∧ decodeNests (duoNests (duoOf c w)) = D (duoNests (duoOf c w)))
    (hFits : ∀ᵐ w ∂S07.signedInputLaw z c, ∃ v, FitsNests (duoNests (duoOf c w)) v)
    (hShift : ∀ᵐ w ∂S07.signedInputLaw z c, ∀ b : ℝ, ∀ s,
      nestLens s (shiftDuo b (duoOf c w)) = scaleNest (Real.exp b) (nestLens s (duoOf c w)))
    {l : ℝ} (hl : 0 < l) : HasReader c (l * z.1, l * z.2) := by
  let a : ℝ≥0 := ⟨l, hl.le⟩
  have ha : 0 < a := hl
  refine ⟨fun w s => scaleNest l (n (scaleInput l⁻¹ w) s),
    fun N => scaleCorner a ha (D fun s => scaleNest l⁻¹ (N s)),
    (measurable_scaleNests l).comp (hn.comp (measurable_scaleInput l⁻¹)),
    (measurable_scaleCorner a ha).comp (hD.comp (measurable_scaleNests l⁻¹)), ?_⟩
  apply ae_scale hScale hl hz
  filter_upwards [h, hFits, hShift, (hScale l hl z hz c).2] with w hw hf hshift hinput
  obtain ⟨v, hv⟩ := hf
  have he : duoNests (duoOf c (scaleInput l w)) =
      fun s => scaleNest l (duoNests (duoOf c w) s) := by
    funext s
    change nestLens (ofSide7 s) (duoOf c (scaleInput l w)) = _
    rw [hinput]
    exact (hshift (Real.log l) (ofSide7 s)).trans (by rw [Real.exp_log hl]; rfl)
  rw [he]
  refine ⟨?_, ?_⟩
  · simp only [scale_inv, hw.1]
  · simp only [scaleNest_inv hl.ne']
    exact (decodeNests_scale hv a ha).trans (congrArg _ hw.2)

theorem reader_forSplits (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family)
    (h12 : S42.Q12_pair) (hScale : Q14_scale) (c : ℝ) : ForSplits (HasReader c) := by
  let R : ℝ × ℝ → Prop := fun z => ∀ l : ℝ, 0 < l → HasReader c (l * z.1, l * z.2)
  have hR : ForSplits R := by
    apply forSplits_of_scale
    · intro l hl z hz hr t ht
      change HasReader c (t * (l * z.1), t * (l * z.2))
      rw [← mul_assoc, ← mul_assoc]
      exact hr (t * l) (mul_pos ht hl)
    · obtain ⟨n, D, hn, hD, h⟩ := reader_ae hL hB hF h12 c
      obtain ⟨q, _, hq⟩ := exists_input_decoder hL hB hF h12 c
      filter_upwards [h, hq, input_nests_shift hL hB hF h12 c,
        ae_restrict_mem measurableSet_quadrant] with z h1 h2 h3 hz
      intro l hl
      exact reader_scaled hScale hz hn hD h1 (h2.2.mono fun w hw => ⟨_, hw⟩) h3 hl
  intro s hs
  filter_upwards [hR s hs] with u hu
  simpa only [one_mul] using hu 1 zero_lt_one

end CriticalFK.P770

#print axioms CriticalFK.P770.reader_forSplits
