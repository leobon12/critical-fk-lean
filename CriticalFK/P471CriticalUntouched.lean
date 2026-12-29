import CriticalFK.P471CriticalTransport
import CriticalFK.P114Untouched

/-! Critical transport and inherited labels on an untouched boundary arc. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S04 S05 P114

/-- The exceptional points of either half-plane chart have zero mass. -/
theorem critical_transport_rel {kA kB : HField}
    (HA : P291.CG {0}ᶜ kA)
    (hA : ∀ z, P104.LM 2 kA {z} = 0)
    (hB : ∀ z, P104.LM 2 kB {z} = 0)
    {φ : ℂ → ℂ} {O : Set ℂ} {a b : ℂ} (hR : Rel φ O a b)
    (hk : kB = chg 2 hWin (lift φ) kA) (hn : halfLength 2 kB ≠ 0)
    {S : Set ℂ} (hS : MeasurableSet S)
    (hSc : ∀ x ∈ S, ‖x‖ = 1 ∧ φ x ∈ O) :
    P104.LM 2 kB S = P104.LM 2 kA (φ '' S) := by
  let E : Set ℂ := Metric.closedBall 0 1 ∩ φ ⁻¹' {1, -1}
  have hE : IsClosed E := hR.cont.preimage_isClosed_of_isClosed
    Metric.isClosed_closedBall (isClosed_singleton.union isClosed_singleton)
  have hnull (z : ℂ) : P104.LM 2 kB (S ∩ φ ⁻¹' {z}) = 0 := by
    by_cases he : (S ∩ φ ⁻¹' {z}).Nonempty
    · obtain ⟨x, hx⟩ := he
      apply measure_mono_null (t := {x}) _ (hB x)
      intro y hy
      exact hR.inj (hSc y hy.1).1 (hSc x hx.1).1
        (hSc y hy.1).2 (hy.2.trans hx.2.symm)
    · rw [not_nonempty_iff_eq_empty.1 he, measure_empty]
  have hSE : P104.LM 2 kB (S ∩ E) = 0 := by
    apply measure_mono_null (t := (S ∩ φ ⁻¹' {1}) ∪ (S ∩ φ ⁻¹' {-1}))
    · rintro x ⟨hx, -, hz | hz⟩
      · exact Or.inl ⟨hx, hz⟩
      · exact Or.inr ⟨hx, hz⟩
    · exact measure_union_null (hnull 1) (hnull (-1))
  have heq : P104.LM 2 kB (S \ E) = P104.LM 2 kA (φ '' (S \ E)) := by
    apply critical_transport HA hA hR.conf hR.cont hk hn
      (O := (O \ {1}) \ {-1})
      ((hR.opn.sdiff isClosed_singleton).sdiff isClosed_singleton)
      (fun x hx hxO => hR.circ x hx hxO.1.1)
      (fun z hz => ⟨hz.1.2, hz.2⟩) (hS.diff hE.measurableSet)
    intro x hx
    refine ⟨(hSc x hx.1).1, ⟨⟨(hSc x hx.1).2, ?_⟩, ?_⟩⟩
    · intro he
      exact hx.2 ⟨mem_closedBall_zero_iff.2 (hSc x hx.1).1.le, Or.inl he⟩
    · intro he
      exact hx.2 ⟨mem_closedBall_zero_iff.2 (hSc x hx.1).1.le, Or.inr he⟩
  have hleft : P104.LM 2 kB S = P104.LM 2 kB (S \ E) := by
    apply le_antisymm _ (measure_mono sdiff_subset)
    calc
      P104.LM 2 kB S ≤ P104.LM 2 kB ((S \ E) ∪ (S ∩ E)) := by
        apply measure_mono
        intro x hx
        by_cases he : x ∈ E
        · exact Or.inr ⟨hx, he⟩
        · exact Or.inl ⟨hx, he⟩
      _ ≤ P104.LM 2 kB (S \ E) + P104.LM 2 kB (S ∩ E) := measure_union_le _ _
      _ = P104.LM 2 kB (S \ E) := by rw [hSE, add_zero]
  rw [hleft, heq]
  apply le_antisymm (measure_mono (image_mono sdiff_subset))
  have hzero : P104.LM 2 kA ({1} ∪ {-1}) = 0 :=
    measure_union_null (hA 1) (hA (-1))
  calc
    P104.LM 2 kA (φ '' S) ≤ P104.LM 2 kA (φ '' (S \ E) ∪ ({1} ∪ {-1})) := by
      apply measure_mono
      rintro _ ⟨x, hx, rfl⟩
      by_cases he : x ∈ E
      · exact Or.inr he.2
      · exact Or.inl ⟨x, ⟨hx, he⟩, rfl⟩
    _ ≤ P104.LM 2 kA (φ '' (S \ E)) + P104.LM 2 kA ({1} ∪ {-1}) := measure_union_le _ _
    _ = P104.LM 2 kA (φ '' (S \ E)) := by rw [hzero, add_zero]

/-- An untouched critical arc retains its lengths and boundary accesses. -/
theorem critical_untouched {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    {s u : ℝ≥0} (hsu : s ≤ u)
    (HA : P291.CG {0}ᶜ (kf 2 (stateAt 2 d g s)))
    (hA : 0 < mass (stateAt 2 d g s))
    (hCA : CircleLength (stateAt 2 d g s).boundary (mass (stateAt 2 d g s)))
    (hB : 0 < mass (stateAt 2 d g u))
    (hCB : CircleLength (stateAt 2 d g u).boundary (mass (stateAt 2 d g u)))
    {h : ℝ} (hh : 0 < h) (hL : h < mass (stateAt 2 d g s)) (i : Bool)
    (hdis : Disjoint ((stateAt 2 d g s).prime i '' Icc 0 h)
      (closure (IGBlueprint.D ∩ (stateAt 2 d g s).chart ⁻¹'
        (parentTrace d g '' Ioc s u)))) :
    h < mass (stateAt 2 d g u) ∧
    (∀ q ∈ Icc 0 h,
      rel d g s u ((stateAt 2 d g u).prime i q) = (stateAt 2 d g s).prime i q ∧
      (stateAt 2 d g u).point i q = (stateAt 2 d g s).point i q ∧
      primeAccess (stateAt 2 d g u).chart ((stateAt 2 d g u).prime i q) =
        primeAccess (stateAt 2 d g s).chart ((stateAt 2 d g s).prime i q)) ∧
    prefixMeasure (stateAt 2 d g s) i h = prefixMeasure (stateAt 2 d g u) i h := by
  set a := stateAt 2 d g s
  set b := stateAt 2 d g u
  obtain ⟨eA, -⟩ := pos_boundary hA
  obtain ⟨eB, nB⟩ := pos_boundary hB
  have hta := (tgt_spec hd hg h0 s).1
  have htb := (tgt_spec hd hg h0 u).1
  have pa : ∀ q, a.prime i q = lab a.boundary (tgt d g s) (mass a) i q := prime_eq s i
  have pb : ∀ q, b.prime i q = lab b.boundary (tgt d g u) (mass b) i q := prime_eq u i
  have hcont : Continuous (a.prime i) := by
    have h1 := P91.label_cont hA hCA hta
    refine h1.comp (g := boundaryLabel a.boundary (tgt d g s))
      (f := fun q : ℝ => (if i then q else -q) / mass a) ?_
    cases i <;> simp <;> fun_prop
  have na : ∀ q, ‖a.prime i q‖ = 1 := fun q => P91.label_mem _ hta _
  have nb : ∀ q, ‖b.prime i q‖ = 1 := fun q => P91.label_mem _ htb _
  obtain ⟨O, hCO, hR⟩ := run_rel hd hg h0 hsu (isCompact_Icc.image hcont)
    (isPreconnected_Icc.image _ hcont.continuousOn)
    (by rintro _ ⟨q, -, rfl⟩; exact na q)
    ⟨0, ⟨le_rfl, hh.le⟩, by rw [pa, lab_zero]⟩ hdis
  obtain ⟨-, -, r3, -⟩ := rel_spec hd hg h0 hsu
  have htr : Transports (rel d g s u) O a.boundary b.boundary := by
    intro S hS hSc
    rw [eA, eB]
    exact critical_transport_rel HA
      (fun z => eA ▸ hCA.2.2.1 z) (fun z => eB ▸ hCB.2.2.1 z)
      hR (kf_rel hd hg h0 hsu) nB hS hSc
  obtain ⟨l1, l2⟩ := labels hR hA hCA (by rw [eB]; exact LM_off _ _)
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm htr hh hL i
    (fun q hq => by rw [← pa]; exact hCO (mem_image_of_mem _ hq))
  have key : ∀ q ∈ Icc 0 h, rel d g s u (b.prime i q) = a.prime i q :=
    fun q hq => by rw [pa, pb]; exact l2 q hq
  refine ⟨l1, fun q hq => ⟨key q hq, ?_, ?_⟩, ?_⟩
  · show tch d g u (b.prime i q) = tch d g s (a.prime i q)
    rw [r3 _ (nb q).le, key q hq]
  · have he := access_comp (A := tch d g s) (B := tch d g u) hR (nb q)
      (by rw [key q hq]; exact hCO (mem_image_of_mem _ hq)) r3
    rw [key q hq] at he
    exact he
  · refine prefix_map hR htr (tch_cht hd hg h0 s).cont r3
      (isCompact_Icc.image hcont).isClosed hCO
      (by rintro _ ⟨q, -, rfl⟩; exact na q)
      (by rintro _ ⟨q, -, rfl⟩; exact nb q) ?_
    rw [image_image]
    exact image_congr fun q hq => key q hq

#print axioms critical_untouched
end CriticalFK.P471
