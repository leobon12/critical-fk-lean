import CriticalFK.P467Cut
import CriticalFK.P432Dc
import MoT.S25BRBA

/-! P467, part 12: beads in the canonical chart with an independent line. The law of the line does not see dilations; so the cut identity and the good cuts pass from
`D_3 ⊗ line` to `D_3.map nrm ⊗ line`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open MoT.S16RB (exists_time mul)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

/-- The line in the chart `z ↦ a z`. -/
abbrev mv (a : ℝ) (c : Curve) : Curve := c.map (mul (a : ℂ))

theorem mv_law {l r a : ℝ} (ha : 0 < a) : (adjLaw 4 l r).map (mv a) = adjLaw 4 l r := S16C2.law_dil (by norm_num) ha

theorem fin_map {a : ℝ} (ha : 0 < a) (c : Curve) : (mv a c).finiteTrace = (fun z : ℂ => (a : ℂ) * z) '' c.finiteTrace := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have ht : (mv a c).trace = mul (a : ℂ) '' c.trace := (exists_time ha0 c).choose_spec.trace
  ext z
  show pt z ∈ (mv a c).trace ↔ _
  rw [ht]
  constructor
  · rintro ⟨w, hw, hwz⟩
    have h1 : w = pt ((a : ℂ)⁻¹ * z) := by
      refine S16RB.mul_inj ha0 ?_
      show mul (a : ℂ) w = pt ((a : ℂ) * ((a : ℂ)⁻¹ * z))
      rw [mul_inv_cancel_left₀ ha0]; exact hwz
    exact ⟨(a : ℂ)⁻¹ * z, by show pt _ ∈ c.trace; rw [← h1]; exact hw, mul_inv_cancel_left₀ ha0 z⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨pt w, hw, rfl⟩

theorem isCut_dt {c : Curve} (hc : c ∈ Gc) (x : Duo) : S41.IsCut 2 (Cut.raw (x.1, c)) fun s => dt s x c := fun _ => dt_lst hc

/-- **A good cut in another chart.** -/
theorem good_dil {a : ℝ} (ha : 0 < a) {h : HField} {c : Curve} (hc : Good c) (hh : h ∈ G0) (hf : P291.Fine h) (hf' : P291.Fine (dl a h))
    (H : GoodCut 2 (h, mv a c)) (hs : ∀ s, Cut.side 2 s (h, mv a c) ∈ P291.allIn G0) : GoodCut 2 (dl a h, c) := by
  obtain ⟨g1, g2, g3, g4⟩ := H
  have hc' : Good (mv a c) := ⟨g1, g2⟩
  obtain ⟨d₀, hd₀⟩ := g3
  have M₀ := (g4 d₀ hd₀).2
  have hn := M₀.null 0 _ _ _ (raw_zero (h, 0) (mv a c))
  obtain ⟨c1, -⟩ := M₀.contact 0 _ _ _ (raw_zero (h, 0) (mv a c))
  obtain ⟨l1, l2, l3⟩ := M₀.lost 0 _ _ _ (raw_zero (h, 0) (mv a c))
  have F0 : P432.Fit G0 h (mv a c) := ⟨hc', hn, hh, by
      rw [P291.lenM_two, Measure.smul_apply, smul_eq_mul] at c1
      exact (mul_eq_zero.1 c1).resolve_left P291.unit_ne, ⟨d₀, hd₀⟩, fun d hd s m q hq => by
      have := hs s
      rw [P291.side_eq (p := (h, mv a c)) hc' hd s] at this
      exact (P291.mem_allIn inv_G0 _).1 this m q hq, fun d hd => (g4 d hd).2.seam⟩
  have F : P432.Fit G0 (dl a h) c := F0.dil inv_G0 ha hc
  have ar : ∀ B : Set ℂ, MeasurableSet B → S41.area 2 (dl a h) B = S41.area 2 h ((fun z : ℂ => (a : ℂ) * z) '' (B ∩ H)) := fun B hB => by
    have e1 := (P291.ag_chart (conf_mul_half ha) hf.ag).2 (B ∩ H) inter_subset_right (hB.inter hWin.isOpen.measurableSet)
    have e2 : S01.criticalChaos (dl a h) Hᶜ = 0 := (P47.criticalChaos_local (U := hWin) _).1
    rw [P291.area_two, P291.area_two]
    have e3 : S01.criticalChaos (dl a h) (B \ H) = 0 := measure_mono_null (fun z hz => hz.2) e2
    refine Eq.trans ?_ e1
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc S01.criticalChaos (dl a h) B ≤ S01.criticalChaos (dl a h) (B ∩ H) + S01.criticalChaos (dl a h) (B \ H) := measure_le_inter_add_sdiff _ _ _
      _ = _ := by rw [e3, add_zero]; rfl
  have hq : ∀ {d : Side → CutData}, S41.IsCut 2 (Cut.raw (dl a h, c)) d → ∀ s m l g, (d s).out m = some (l, g) → PieceAt s c ((d s).piece m) ∧ g = chg 2 hWin (localCoord ((d s).piece m).F) (dl a h) ∧ g ∈ G0 :=
    fun {d} hd s m l g e => ⟨(Lst.entry (x := (dl a h, 0)) (hd s) e).2.1, (Lst.entry (x := (dl a h, 0)) (hd s) e).2.2, F.even d hd s m _ e⟩
  refine ⟨hc.1, hc.2, F.list, fun d hd => ⟨P289.allPieces hc hd, ?_⟩⟩
  exact
    { seam := F.seam d hd
      outer := fun s m l' g e l h' c' hr B hB hm => by
        obtain ⟨-, -, rfl, -⟩ := P291.raw_some hr
        obtain ⟨k1, k2, k3⟩ := hq hd s m l' g e
        have k := (fit k3).1
        rw [k2] at k ⊢
        exact P291.outer_rule k1 hf'.nice.cg k.cg hB hm
      contact := fun i l h' c' hr => by
        obtain ⟨-, -, rfl, rfl⟩ := P291.raw_some hr
        refine ⟨?_, (fit ((dl_G0 ha).2 hh)).2⟩
        rw [P291.lenM_two, Measure.smul_apply, smul_eq_mul]
        exact mul_eq_zero_of_right _ F.con
      null := fun i l h' c' hr => by
        obtain ⟨-, -, -, rfl⟩ := P291.raw_some hr
        exact F.null
      area := fun s m l' g e l h' c' hr B hB hm => by
        obtain ⟨-, -, rfl, -⟩ := P291.raw_some hr
        obtain ⟨k1, k2, k3⟩ := hq hd s m l' g e
        rw [k2, P291.area_two, P291.area_two]
        exact (P291.ag_chart (P291.piece_conf k1) hf'.ag).2 B hB hm
      lost := fun i l h' c' hr => by
        obtain ⟨-, -, rfl, rfl⟩ := P291.raw_some hr
        have mt : MeasurableSet c.finiteTrace := ((Lib.N9_8.isClosed_trace c).preimage OnePoint.continuous_coe).measurableSet
        refine ⟨?_, ?_, ?_⟩
        · show S41.area 2 (dl a h) c.finiteTrace = 0
          rw [ar _ mt]
          refine measure_mono_null ?_ l1
          show _ ⊆ (mv a c).finiteTrace
          rw [fin_map ha]; exact image_mono inter_subset_left
        · show 0 < S41.area 2 (dl a h) univ
          rw [ar _ MeasurableSet.univ, univ_inter]
          have e : (fun z : ℂ => (a : ℂ) * z) '' H = H := by
            ext z
            constructor
            · rintro ⟨w, hw, rfl⟩
              exact (conf_mul_half ha).maps hw
            · intro hz
              refine ⟨((a⁻¹ : ℝ) : ℂ) * z, (conf_mul_half (inv_pos.2 ha)).maps hz, ?_⟩
              show (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z
              rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
          rw [e]
          refine l2.trans_le ?_
          have e2 : S01.criticalChaos h Hᶜ = 0 := (P47.criticalChaos_local (U := hWin) _).1
          show S41.area 2 h univ ≤ _
          rw [P291.area_two, ← union_compl_self H]
          exact (measure_union_le _ _).trans (by rw [e2, add_zero])
        · show S41.area 2 (dl a h) univ < ⊤
          rw [ar _ MeasurableSet.univ]
          exact (measure_mono (subset_univ _)).trans_lt l3
      diffuse := fun s m l' g e t =>
        ⟨fun x => P291.bank_atom (fit (hq hd s m l' g e).2.2).1 t x, fun B hB hO hBn => P291.bank_full (fit (hq hd s m l' g e).2.2).1 t hO hBn hB⟩ }

/-! ## The map to the canonical chart -/

/-- Surface in the canonical chart, line in the same chart. -/
def Tn (q : HField × Curve) : HField × Curve := (nrm q.1, q.2.map (dilation (Real.exp (Real.log (md q.1)⁻¹))))

theorem measurable_Tn : Measurable Tn := by
  have h1 : Measurable fun q : HField × Curve => Real.log (md q.1)⁻¹ := Real.measurable_log.comp (measurable_md.inv.comp measurable_fst)
  have h2 : Measurable fun q : HField × Curve => (q.2, Real.log (md q.1)⁻¹) := measurable_snd.prodMk h1
  have h3 := S25BRB.meas_dil.comp h2
  have h4 : Measurable fun q : HField × Curve => nrm q.1 := measurable_nrm.comp measurable_fst
  exact h4.prodMk h3

theorem Tn_eq {h : HField} (hh : h ∈ G0) (c : Curve) : Tn (h, c) = (dl (md h) h, mv (md h)⁻¹ c) := by
  unfold Tn
  rw [nrm_eq hh, Real.exp_log (inv_pos.2 (md_pos hh))]
  rfl

theorem mv_mv {a : ℝ} (ha : 0 < a) (c : Curve) : mv a (mv a⁻¹ c) = c := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hb0 : ((a⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_pos.2 ha).ne'
  unfold mv
  rw [Lib.N73_1Fin.map_map_univ _ (continuous_mulSph hb0) (continuous_mulSph ha0)]
  show c.map (mul (a : ℂ) ∘ mul ((a⁻¹ : ℝ) : ℂ)) = c
  rw [mulSph_comp, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, mulSph_one]
  exact Lib.N1_1.map_id _

variable {M : Measure HField} [SFinite M] {l r : ℝ}

theorem Tn_law (hl : Force l) (hr : Force r) (hM : ∀ᵐ h ∂M, h ∈ G0) : (M.prod (adjLaw 4 l r)).map Tn = (M.map nrm).prod (adjLaw 4 l r) := by
  have := P289.Q5_geometry_of.2.2.2 l r hl hr
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF measurable_Tn, lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' measurable_nrm]
  refine (lintegral_prod (fun q => F (Tn q)) (hF.comp measurable_Tn).aemeasurable).trans (lintegral_congr_ae (hM.mono fun h hh => ?_))
  have mF : Measurable fun c : Curve => F (nrm h, c) := hF.comp (measurable_const.prodMk measurable_id)
  have mm : Measurable (mv (md h)⁻¹) := Lib.N61_1.measurable_cmap (Lib.N61_1.continuous_dilation (inv_pos.2 (md_pos hh)).ne')
  show ∫⁻ c, F (Tn (h, c)) ∂_ = ∫⁻ c, F (nrm h, c) ∂_
  conv_rhs => rw [← mv_law (l := l) (r := r) (inv_pos.2 (md_pos hh)), lintegral_map mF mm]
  exact lintegral_congr fun c => by rw [Tn_eq hh, nrm_eq hh]

theorem Tn_good (hl : Force l) (hr : Force r) (hM : ∀ᵐ h ∂M, h ∈ G0) : ∀ᵐ q ∂M.prod (adjLaw 4 l r), q.1 ∈ G0 ∧ q.2 ∈ Gc ∧ (Tn q).2 ∈ Gc := by
  have := P289.Q5_geometry_of.2.2.2 l r hl hr
  have h1 : ∀ᵐ q ∂(M.map nrm).prod (adjLaw 4 l r), q.2 ∈ Gc := Measure.quasiMeasurePreserving_snd.ae (ae_Gc hl hr)
  rw [← Tn_law hl hr hM] at h1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM, Measure.quasiMeasurePreserving_snd.ae (ae_Gc hl hr), ae_of_ae_map measurable_Tn.aemeasurable h1] with q a b c using ⟨a, b, c⟩

/-- **Good cuts** in canonical charts. -/
theorem good_nrm (hl : Force l) (hr : Force r) (hM : ∀ᵐ h ∂M, h ∈ G0) (hf : ∀ᵐ h ∂M, P291.Fine h ∧ ∀ a : ℝ, 0 < a → P291.Fine (dl a h))
    (H : ∀ᵐ q ∂M.prod (adjLaw 4 l r), GoodCut 2 q) (hs : ∀ᵐ q ∂M.prod (adjLaw 4 l r), ∀ s, Cut.side 2 s q ∈ P291.allIn G0) :
    ∀ᵐ q ∂(M.map nrm).prod (adjLaw 4 l r), GoodCut 2 q := by
  have := P289.Q5_geometry_of.2.2.2 l r hl hr
  rw [← Tn_law hl hr hM]
  refine S34J1.ae_map' measurable_Tn ?_
  filter_upwards [Tn_good hl hr hM, H, hs, Measure.quasiMeasurePreserving_fst.ae hf] with q h1 h2 h3 h4
  obtain ⟨h, c⟩ := q
  have ha := md_pos h1.1
  have e := Tn_eq h1.1 c
  have h5 := h1.2.2
  rw [e] at h5 ⊢
  exact good_dil ha (good_Gc h5) h1.1 h4.1 (h4.2 _ ha) (by rw [mv_mv ha]; exact h2) fun s => by rw [mv_mv ha]; exact h3 s

/-- A Borel version of the two sides. -/
def sm (q : Cut) : Chain (Bead 2) × Chain (Bead 2) := (plainBeads 2 (dt .left (q.1, 0) q.2).out, plainBeads 2 (dt .right (q.1, 0) q.2).out)
theorem measurable_sm : Measurable sm := by
  have h : ∀ s, Measurable fun q : Cut => plainBeads 2 (dt s (q.1, 0) q.2).out := fun s =>
    (measurable_plainBeads 2).comp (((Sl s).meas_out (S13C2.measurable_walls _)).comp (measurable_raw.comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd : Measurable fun q : Cut => (((q.1, (0 : HField)) : Duo), q.2))))
  exact (h .left).prodMk (h .right)
theorem sm_eq {q : Cut} (h : q.2 ∈ Gc) : Cut.sides 2 q = sm q := Prod.ext (side_dt h q.1 0) (side_dt h q.1 0)

/-- **The cut identity** in canonical charts. -/
theorem cut_nrm (hl : Force l) (hr : Force r) (hM : ∀ᵐ h ∂M, h ∈ G0) {K K' : ℝ → Measure (RawChain HField)} (H : CutIdentity M (adjLaw 4 l r) K K') :
    CutIdentity (M.map nrm) (adjLaw 4 l r) K K' := by
  have := P289.Q5_geometry_of.2.2.2 l r hl hr
  have h1 : ∀ᵐ q ∂(M.map nrm).prod (adjLaw 4 l r), Cut.sides 2 q = sm q := (Measure.quasiMeasurePreserving_snd.ae (ae_Gc hl hr)).mono fun q hq => sm_eq hq
  obtain ⟨-, c, c0, c1, hc⟩ := H
  refine ⟨measurable_sm.aemeasurable.congr (h1.mono fun q hq => hq.symm), c, c0, c1, fun F hF => ?_⟩
  rw [← hc F hF, lintegral_congr_ae (h1.mono fun q hq => by simp only [hq] : (fun q => F (Cut.sides 2 q)) =ᵐ[(M.map nrm).prod (adjLaw 4 l r)] fun q => F (sm q)),
    ← Tn_law hl hr hM, lintegral_map (f := fun q => F (sm q)) (hF.comp measurable_sm) measurable_Tn]
  refine lintegral_congr_ae ?_
  filter_upwards [Tn_good hl hr hM] with q h1
  obtain ⟨h, c'⟩ := q
  have ha := md_pos h1.1
  have h5 := h1.2.2
  have e := Tn_eq h1.1 c'
  refine congrArg F ?_
  rw [← sm_eq h5]
  rw [e] at h5 ⊢
  have := P432.dil_sides ha h (good_Gc h5) (by rw [show (mv (md h)⁻¹ c').map (mul (md h : ℂ)) = c' from mv_mv ha c']; exact good_Gc h1.2.1)
    ⟨_, isCut_dt h5 (dl (md h) h, 0)⟩
  rw [show (mv (md h)⁻¹ c').map (mul (md h : ℂ)) = c' from mv_mv ha c'] at this
  exact this

end CriticalFK.P467
