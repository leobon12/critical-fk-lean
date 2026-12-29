import CriticalFK.P1047Line
import CriticalFK.P1047Regular

/-! P1047: `P892.GapExposed`. The rim of an exposed cell is an arc of its own line
and an arc of the line before it. Off the contacts, which are null, both arcs are
covered by countably many pairs of banks with the same length. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical

namespace CriticalFK.P1047
open S49 ST3 S44 P719 P721 P889

theorem weldArc_meas {h : PField} {L : Loop} {A : Set ℂ} (H : WeldArc h L A) :
    MeasurableSet A := by
  rcases H with rfl | ⟨-, u, -⟩
  · exact MeasurableSet.empty
  · rw [← u.image]
    refine u.edge.1.measurableSet.image_of_continuousOn_injOn
      (u.cont.comp Complex.continuous_ofReal.continuousOn fun r hr => Or.inr ⟨r, hr, rfl⟩) ?_
    intro r hr r' hr' he
    exact Complex.ofReal_injective (u.inj (Or.inr ⟨r, hr, rfl⟩) (Or.inr ⟨r', hr', rfl⟩) he)

/-- The disk field in the inclusion of a cell is the field of the cell. -/
theorem incl_field {p : MDuo} {s : Side} {σ : List ℕ} {v : Node}
    (hv : cell s p.1 σ = some v) (hw : p.2 ∈ H) (hz : (content s σ p).2 ∈ H)
    (hd : NodeData p.1 v) :
    chg 2 pWin (cellIncl s σ p) (chg 2 pWin (rootH p.2) p.1.1) =
      chg 2 pWin (rootH (content s σ p).2) v.duo.1 := by
  have hr : Conf (rootH (content s σ p).2) pWin (winOf p.2 v) := by
    have h := P603.conf_rootH hz
    refine ⟨h.diff, h.inj, fun u hu => ?_⟩
    rw [points_winOf, ← content_zero hv]
    refine ⟨h.maps hu, fun he => ?_⟩
    have hu' := P603.mem_p.1 hu
    have h1 := P612.rootChart_pt hz hu'.2
    rw [mem_singleton_iff.1 he, ← P612.rootChart_zero hz] at h1
    have h2 := OnePoint.coe_injective ((P612.rootChart _ hz).injective h1)
    rw [h2, norm_zero] at hu'
    exact lt_irrefl _ hu'.1
  have he : EqOn (cellIncl s σ p) (gl p.2 hw v.chart ∘ rootH (content s σ p).2)
      (points pWin) := fun u hu => by
    rw [incl_of hv hw hz, P612.rootChart_pt hz (P603.mem_p.1 hu).2]; rfl
  rw [S03S2.chg_congr' 2 he, ← chg_comp 2 (gl_conf hd) hr, gl_field hd,
    S03S2.chg_rest 2 hr (winOf_le _ _)]

/-- Distances of a null part of a bank are a null part of the line. -/
theorem lenM_bank {h : HField} {t : Side} {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B)
    (h0 : S41.bank 2 h t B = 0) : S41.lenM 2 h ((fun r => t.sign * r) '' B) = 0 := by
  rw [P291.lenM_two, Measure.smul_apply, smul_eq_mul, ← P291.bank_apply h t hB hm, h0]

theorem piece_field {s t : Side} {n k : ℕ} {b w : Node}
    (h : P611.IsNext s n b t k w) : w.duo.1 =
      chg 2 hWin (localCoord ((nodeLists s n b t).piece k).F) b.duo.1 := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h.1
  have h3 := (P468.cutList_entry (s := t) (x := b.duo) hq).2
  have h4 : fieldAt (nodeLists s n b t).out k = q.2 := by
    unfold fieldAt; rw [hq]; rfl
  rw [h.2.1]
  exact h4.trans h3

theorem exposed_at {R : Reader} {p : MDuo} (hx : TreeGood p.1)
    (hfull : ∀ s σ v, cell s p.1 σ = some v →
      v.duo.1 ∈ P467.G0 ∧ P468.CriticalBoundaryFull2 v.duo.1)
    {s : Side} {σ : List ℕ} (hAt : p ∈ At s σ) {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hb : Boundary (cellIncl s σ p) L) : HasAtlas (view R p).1 L := by
  obtain ⟨v, hv, z₀, hz₀, hzp⟩ := hAt
  have hch := P468.cell_charted hv
  have hw : p.2 ∈ H := hzp ▸ hch.conf.maps hz₀
  have hz : (content s σ p).2 ∈ H := by
    rw [content_zero hv]
    exact Function.invFunOn_mem ⟨z₀, hz₀, hzp⟩
  obtain ⟨hG, hF2⟩ := hfull s σ v hv
  have hd : NodeData p.1 v := ⟨hch, P468.cell_cont hv, (P467.fit hG).1.cg⟩
  have hD := fun z hzz => cell_inside hv hw hz hb (z := z) hzz
  have hout := fun (v' : Node) (h' : NodeData p.1 v') hdis z hzz =>
    node_outside hv hw hz hb hd h' hdis (z := z) hzz
  have hrim := cell_rim hv hw hz hb
  have hinj := fun r r' => cell_rim_inj hv hw hz hb (r := r) (r' := r')
  obtain ⟨hσ, b₁, k, hb₁, hk⟩ := P468.cell_entry hv
  have hn : σ.length ≠ 0 := fun h => hσ (List.length_eq_zero_iff.1 h)
  have hk' : P611.IsNext s σ.length b₁ s k v := by
    refine P611.isNext_map ?_
    have h1 : nodeLists s σ.length b₁ s =
        cutList s s.opp b₁.duo (nodeLine s σ.length b₁.duo.2) := by
      unfold nodeLists; rw [ite_eq_right hn]
    rw [h1]; exact hk
  obtain ⟨hcut₁, hweld₁⟩ := hx.1 s σ b₁ hb₁
  have hP₁ := P611.piece_of (x := bw s σ.length b₁) hcut₁ hk'.1
  have hf₁ : v.duo.1 = chg 2 hWin (localCoord ((nodeLists s σ.length b₁ s).piece k).F)
      b₁.duo.1 := piece_field hk'
  -- the line of the cell itself
  have H₁ := along_piece hweld₁ hP₁
  rw [show (bw s σ.length b₁).h = b₁.duo.1 from rfl, ← hf₁] at H₁
  obtain ⟨A₁, hA₁, hc₁⟩ := line_atlas hx hb₁ hd hD hout hrim hinj hP₁ hk'.2.2
    (piece_into hP₁) H₁
  -- the line before it
  obtain ⟨j, σ₀, rfl⟩ := List.exists_cons_of_ne_nil hσ
  have hb₁' := hb₁
  rw [S49.bead_cons] at hb₁'
  obtain ⟨b₀, hb₀, hj⟩ := Option.bind_eq_some_iff.1 hb₁'
  have hj' := P611.isNext_map hj
  obtain ⟨hcut₀, hweld₀⟩ := hx.1 s σ₀ b₀ hb₀
  have hP₀ := P611.piece_of (x := bw s σ₀.length b₀) hcut₀ hj'.1
  have hpts : ∀ r : ℝ, ‖gl p.2 hw v.chart r‖ < 1 := fun r => by
    obtain ⟨a, ha, he⟩ := hsub (hrim r)
    rw [← OnePoint.coe_injective he]
    exact (P603.mem_p.1 ha).2
  have hσ₀ : σ₀ ≠ [] := by
    rintro rfl
    simp only [bead, Option.some.injEq] at hb₀
    subst b₀
    obtain ⟨G, hG0, -, -, e⟩ := S13O.outer_ray hP₁
    simp only [ite_true] at hP₀ hj'
    obtain ⟨G', -, -, -, e'⟩ := S13O.outer_ray hP₀
    have h1 : v.chart (realPt (s.sign * 1)) = realPt (s.sign * G' (G 1)) := by
      rw [hk'.2.2, hj'.2.2]
      show _ = _
      simp only [Function.comp_apply, id_eq]
      rw [e 1 one_pos]
      exact e' _ (hG0 1 one_pos)
    obtain ⟨u, h2, -, -, h3⟩ := disk_point hw (line_closed (s.sign * G' (G 1)))
    have h4 : gl p.2 hw v.chart ((s.sign * 1 : ℝ) : ℂ) = u := by
      apply OnePoint.coe_injective
      show pt _ = pt u
      rw [gl_pt hd (line_closed _), h2]
      exact congrArg _ h1
    have h5 := hpts (s.sign * 1)
    rw [h4, h3 (P439.realPt_not_half _)] at h5
    exact lt_irrefl _ h5
  simp only [ite_eq_right hσ₀] at hP₀ hj'
  have hf₀ : b₁.duo.1 = chg 2 hWin
      (localCoord ((nodeLists s σ₀.length b₀ s.opp).piece j).F) b₀.duo.1 := piece_field hj'
  have H₀ := along_piece hweld₀ hP₀
  rw [show (bw s σ₀.length b₀).h = b₀.duo.1 from rfl, ← hf₀,
    show s.opp.opp = s by cases s <;> rfl] at H₀
  obtain ⟨τ, H₂⟩ := along_outer H₀ hP₁ (hx.2 s _ b₁ hb₁).1 (hf₁ ▸ hd.cg)
  rw [← hf₁] at H₂
  obtain ⟨A₂, hA₂, hc₂⟩ := line_atlas hx hb₀ hd hD hout hrim hinj hP₀
    (F := ((nodeLists s σ₀.length b₀ s.opp).piece j).F ∘
      ((nodeLists s (j :: σ₀).length b₁ s).piece k).F)
    (by rw [hk'.2.2, hj'.2.2]; rfl)
    ((piece_into hP₀).comp (P468.piece_maps_half hP₁)) H₂
  -- the exceptional points
  have n₁ := lenM_bank (fun r hr => hr.1) (contact_meas H₁ s.opp) (along_contact hweld₁ H₁ s.opp)
  have n₂ := lenM_bank (fun r hr => hr.1) (contact_meas H₂ s.opp.opp)
    (along_contact hweld₀ H₂ s.opp.opp)
  have n₀ : S41.lenM 2 v.duo.1 {0} = 0 := by
    rw [P291.lenM_two, Measure.smul_apply, P291.cr_off, smul_zero]
  have hnull := circle_null hF2 hz (measure_union_null n₀ (measure_union_null n₁ n₂))
  have hreg := regular_rooted (P467.fit hG) hF2 hz
  have hfield : chg 2 pWin (cellIncl s (j :: σ₀) p) (view R p).1 =
      chg 2 pWin (rootH (content s (j :: σ₀) p).2) v.duo.1 := incl_field hv hw hz hd
  let e := Equiv.natSumNatEquivNat.symm
  let A : ℕ → Set ℂ := fun n => Sum.elim A₁ A₂ (e n)
  have hA : ∀ n, WeldArc (view R p).1 L (A n) := fun n => by
    show WeldArc _ L (Sum.elim A₁ A₂ (e n))
    rcases e n with m | m
    exacts [hA₁ m, hA₂ m]
  have hU₁ : (⋃ m, A₁ m) ⊆ ⋃ n, A n := iUnion_subset fun m a ha =>
    mem_iUnion.2 ⟨e.symm (Sum.inl m), by simpa [A] using ha⟩
  have hU₂ : (⋃ m, A₂ m) ⊆ ⋃ n, A n := iUnion_subset fun m a ha =>
    mem_iUnion.2 ⟨e.symm (Sum.inr m), by simpa [A] using ha⟩
  refine P892.atlas_of_witness hs hsub h0 ⟨A, _, _, hA, hb, hfield ▸ hreg, ?_⟩
  rw [hfield]
  have hma := P625.aem_supported P88.meas_circle hreg.2.2.2.1 (hb.cont.mono subset_union_right)
  rw [Measure.map_apply_of_aemeasurable hma
    (MeasurableSet.iUnion fun n => weldArc_meas (hA n)).compl]
  refine measure_mono_null (fun u hu => ?_) (ae_iff.1 hnull)
  rintro ⟨-, r, hr, he⟩
  apply hu
  show cellIncl s (j :: σ₀) p u ∈ _
  rw [incl_of hv hw hz, he]
  show gl p.2 hw v.chart r ∈ _
  simp only [mem_union, not_or] at hr
  obtain ⟨t, ht, hpos⟩ := P291.real_side (show r ≠ 0 from hr.1) s
  have hr' : r = t.sign * (t.sign * r) := (P291.sgn t r).symm
  rcases ht with rfl | rfl
  · have h1 := hc₂ (t.sign * r) hpos fun h => hr.2.2 ⟨_, ⟨hpos, h⟩, hr'.symm⟩
    rw [← hr'] at h1
    exact hU₂ h1
  · have h1 := hc₁ (s.opp.sign * r) hpos fun h => hr.2.1 ⟨_, ⟨hpos, h⟩, hr'.symm⟩
    rw [← hr'] at h1
    exact hU₁ h1

/-- **The exposed boundaries of a finite round have welded atlases.** -/
theorem GapExposed_of : CriticalFK.P892.GapExposed := by
  intro c1 c2 R _
  have h : ∀ᵐ x ∂duoLaw, TreeGood x ∧ ∀ s σ v, cell s x σ = some v →
      v.duo.1 ∈ P467.G0 ∧ P468.CriticalBoundaryFull2 v.duo.1 := by
    filter_upwards [treeGood_ae c1 c2, P626.cells_G0 c1 c2, P626.cells_fullBoundary c1 c2]
      with x h1 h2 h3
    exact ⟨h1, fun s σ v hv => ⟨h2 s σ v hv, h3 s σ v hv⟩⟩
  filter_upwards [P607.ae_mark h] with p hp s σ hAt i hi hb
  exact exposed_at hp.1 hp.2 hAt hi.1 hi.2.1 hi.2.2 hb

end CriticalFK.P1047

#print axioms CriticalFK.P1047.GapExposed_of
