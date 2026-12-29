import CriticalFK.P467Base
import CriticalFK.P464WeakMeas

/-! P610: measurable representatives of the canonically normalized charts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467 S41 S44

def rankIndex {X : Type} (ℓ : X → ℝ≥0∞) (r : RawChain X) (k : ℕ) : ℕ :=
  if h : ∃! n, P467.At ℓ r k n then h.choose else 0

theorem rankIndex_eq {X : Type} {ℓ : X → ℝ≥0∞} {r : RawChain X} {k n : ℕ}
    (hn : P467.At ℓ r k n) (hu : ∀ m, P467.At ℓ r k m → m = n) : rankIndex ℓ r k = n := by
  have H : ∃! n, P467.At ℓ r k n := ⟨n, hn, hu⟩
  rw [rankIndex, dif_pos H]
  exact hu _ H.choose_spec.1

theorem measurable_rankIndex {X : Type} [MeasurableSpace X] {ℓ : X → ℝ≥0∞}
    (hℓ : Measurable ℓ) (k : ℕ) : Measurable fun r => rankIndex ℓ r k := by
  refine measurable_glue (measurableSet_only hℓ k) (fun _ => measurable_const)
    (g := fun _ => 0) measurable_const (fun n r hr => rankIndex_eq hr.1 hr.2) ?_
  intro r hr
  exact dif_neg fun ⟨n, hn, hu⟩ => hr n ⟨hn, hu⟩

def rawChart (s : Side) (q : Duo × Curve) (m : ℕ) : ℂ → ℂ :=
  localCoord ((dt s q.1 q.2).piece m).F

theorem measurable_rawChart (s : Side) (m : ℕ) :
    Measurable fun p : (Duo × Curve) × H => rawChart s p.1 m p.2 := by
  let C : Duo × Curve → S13C2.Code := fun q =>
    (Sl s).σ m.unpair.2 ((Sl s).dat (Cut.raw (q.1.1, q.2)) m).2.2
  have mC : Measurable C := ((Sl s).measσ _).comp (((Sl s).meas_cur m).comp measurable_raw)
  have me : Measurable fun p : (Duo × Curve) × H =>
      (C p.1).2.2.1 ⟨pt p.2, S13C2.pt_mem_cl p.2.2⟩ := by
    exact continuous_eval.measurable.comp ((mC.comp measurable_fst).snd.snd.fst.prodMk
      (((OnePoint.continuous_coe.measurable.comp measurable_subtype_coe).comp measurable_snd).subtype_mk))
  have e : (fun p : (Duo × Curve) × H => rawChart s p.1 m p.2) =
      fun p => value ((C p.1).2.2.1 ⟨pt p.2, S13C2.pt_mem_cl p.2.2⟩) := by
    funext p
    exact congrArg value ((C p.1).map_eq (S13C2.pt_mem_cl p.2.2))
  rw [e]
  exact Lib.N34_4.OfChordMeas.measurable_value.comp me

def chartIndex (s t : Side) (q : Duo × Curve) (k : ℕ) : ℕ :=
  rankIndex (fun y : Duo => len 2 t y.1) (rawd s q) k

def chartScale (s : Side) (q : Duo × Curve) (m : ℕ) : ℝ :=
  Real.exp (Real.log (md ((rawd s q m).getD (0, 0)).2.1))

def pieceChart (s t : Side) (q : Duo × Curve) (k : ℕ) (z : ℂ) : ℂ :=
  rawChart s q (chartIndex s t q k) ((chartScale s q (chartIndex s t q k) : ℂ) * z)

theorem measurable_chartIndex (s t : Side) (k : ℕ) : Measurable fun q => chartIndex s t q k :=
  (measurable_rankIndex ((P291.measurable_len t).comp measurable_fst) k).comp (measurable_rawd s)

theorem measurable_chartScale (s : Side) (m : ℕ) : Measurable fun q => chartScale s q m :=
  Real.measurable_exp.comp (Real.measurable_log.comp (measurable_md.comp
    (((S13C2.meas_getD (0, (0 : Duo))).comp ((measurable_pi_apply m).comp (measurable_rawd s))).snd.fst)))

theorem measurable_pieceChart (s t : Side) (k : ℕ) :
    Measurable fun p : (Duo × Curve) × H => pieceChart s t p.1 k p.2 := by
  have h : ∀ m, Measurable fun p : (Duo × Curve) × H =>
      rawChart s p.1 m ((chartScale s p.1 m : ℂ) * p.2) := by
    intro m
    exact (measurable_rawChart s m).comp (measurable_fst.prodMk
      ((((Complex.measurable_ofReal.comp (measurable_chartScale s m)).comp measurable_fst).mul
        (measurable_subtype_coe.comp measurable_snd)).subtype_mk
          (h := fun p : (Duo × Curve) × H => (conf_mul_half (Real.exp_pos _)).maps p.2.2)))
  refine measurable_glue (A := fun m => {p : (Duo × Curve) × H | chartIndex s t p.1 k = m})
    (fun m => measurableSet_eq_fun ((measurable_chartIndex s t k).comp measurable_fst) measurable_const)
    h (g := fun _ => 0) measurable_const (fun m p hp => ?_) (fun p hp => (hp (chartIndex s t p.1 k) rfl).elim)
  simp only [pieceChart, mem_setOf_eq] at hp ⊢
  rw [hp]

theorem pieceChart_eq {s t : Side} {x : Duo} {c : Curve} (hc : c ∈ Gc)
    (hT : Cut.side 2 s (x.1, c) ∈ T0 t) {k : ℕ} {p : ℝ × HField}
    (hp : (cutList s t x c).out k = some p) {z : ℂ} (hz : z ∈ H) :
    localCoord ((cutList s t x c).piece k).F z = pieceChart s t (x, c) k z := by
  obtain ⟨hd, hnum, er⟩ := cutList_row hc hT
  have ht := hT
  rw [side_dt hc x.1 x.2, mem_T0] at ht
  have he : row s t (x, c) k = some (p.1, (p.2, psiIn ((cutList s t x c).piece k) x.2)) := by
    rw [← er]; simp only [duos, hp, Option.map_some]
  unfold row at he
  obtain ⟨q, hq, eq⟩ := map_some he
  obtain ⟨n, r, hr, ha, hu, eq'⟩ := cl_some hq
  subst q
  have hi : chartIndex s t (x, c) k = n := rankIndex_eq ha hu
  have hr' := hr
  rw [rawd_eq] at hr'
  obtain ⟨p', hp', er'⟩ := Option.map_eq_some_iff.1 hr'
  have efield : p.2 = nrm p'.2 := by
    have e := congrArg (fun v : ℝ × Duo => v.2.1) eq
    rw [← er'] at e
    simpa only [nrmD_fst] using e
  have hg : p'.2 ∈ G0 := ht.1 n p' hp'
  have hg0 : p.2 ∈ G0 := efield ▸ nrm_mem hg
  obtain ⟨m, p'', hm, hU, -, a, hap, ea⟩ := hd.corr (dt_lst hc) (good_Gc hc) hp
  have ee : p''.2 = dl a p.2 := by
    rw [(dt_lst hc).entry hm |>.2.2, hd.entry hp |>.2.2]
    exact congrArg Prod.fst ea
  have mn : n = m := ht.2.inj n m p' p'' hp' hm (by
    rw [ee, len_dl hg0 hap, efield, len_nrm hg])
  subst m
  have hp'' : p'' = p' := Option.some.inj (hm.symm.trans hp')
  subst p''
  have hraw := (dt_lst hc).entry hp'
  have hcan := hd.entry hp
  obtain ⟨b, hb, hmap, -⟩ := S13C0.determined
    (S13R3.wl_good ⟨(good_Gc hc).1, (good_Gc hc).2⟩ s)
    hcan.2.1 hraw.2.1 hU.symm S13C1.pole_notMem_half
  have eb : p.2 = dl b p'.2 := by
    rw [hcan.2.2, hraw.2.2]
    rw [show dl b (chg 2 hWin (localCoord ((dt s x c).piece n).F) x.1) =
      chg 2 hWin (localCoord (S12E1.dil b ((dt s x c).piece n)).F) x.1 from
        (S12E1.field_dil (x := ⟨0, c, 0, 0⟩) (s := s) hb hraw.2.1 x.1).symm]
    exact S13C0.chg_congr x.1 fun w hw => congrArg value (hmap w hw)
  have hb' : b⁻¹ * md p'.2 = 1 := by
    rw [← md_dl hg hb, ← eb]
    simpa only [md, fieldAt, hp, Option.map_some, Option.getD_some] using (hnum k (by rw [hp]; rfl)).1
  have bmd : md p'.2 = b := by
    calc
      md p'.2 = b * (b⁻¹ * md p'.2) := by rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
      _ = b := by rw [hb', mul_one]
  have hs : chartScale s (x, c) n = b := by
    unfold chartScale
    rw [hr, Option.getD_some, ← er', Real.exp_log (md_pos hg), bmd]
  unfold pieceChart
  rw [hi, hs]
  exact congrArg value (hmap z hz)

end CriticalFK.P610

#print axioms CriticalFK.P610.pieceChart_eq
