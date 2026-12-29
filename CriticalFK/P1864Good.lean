import CriticalFK.P1864Near
import CriticalFK.P1853Node

/-! P1864: **almost every node is `NearGood`**: for the marks and the field of every caller which a tour can visit, almost all dilations are good. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1864
open S10 P231
open P110 (Mo)
open P475 (GoodC)
open S04 (DiskAut autMap)
open S44 (levelLaw GoodMarks)
open S07 (Node freshTreeUniforms freshMarked)

abbrev TwoMarks : Type := {p : ℂ × ℂ // GoodMarks p.1 p.2}

theorem meas_marks : MeasurableSet {p : ℂ × ℂ | GoodMarks p.1 p.2} :=
  (measurable_const (a := (0 : ℝ))).prodMk measurable_id measurableSet_marks

theorem meas_phi (z : ℂ) : Measurable fun ω : TwoMarks × ℝ => phi ω.1.1.1 ω.1.1.2 ω.2 z := by
  have hx : Measurable fun ω : TwoMarks × ℝ => ω.1.1.1 := (measurable_subtype_coe.comp measurable_fst).fst
  have hy : Measurable fun ω : TwoMarks × ℝ => ω.1.1.2 := (measurable_subtype_coe.comp measurable_fst).snd
  have hm : Measurable fun ω : TwoMarks × ℝ => P101.mid ω.1.1.1 ω.1.1.2 := P101.measurable_mid.comp (hx.prodMk hy)
  have he : Measurable fun ω : TwoMarks × ℝ => ((Real.exp ω.2 : ℝ) : ℂ) * W0 z :=
    (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_snd)).mul_const _
  unfold phi Mo
  exact ((hx.mul hm).mul ((hm.mul he).add_const 1)).div (he.add hm)

/-- The good triples contain a measurable set which every pair of fixed marks fills. -/
theorem exists_near {N : ℝ → Set (Fld dWin)} (mN : ∀ c, MeasurableSet (N c)) (hN : ∀ c, ∀ᵐ J ∂levelLaw c, J ∈ N c) (c : ℝ) :
    ∃ R : Set ((ℂ × ℂ) × Fld dWin), MeasurableSet R ∧ (∀ x y, GoodMarks x y → ∀ᵐ J ∂levelLaw c, ((x, y), J) ∈ R) ∧
      ∀ x y J, GoodMarks x y → ((x, y), J) ∈ R → NearGood N c x y J := by
  let f : TwoMarks × ℝ → ℂ → ℂ := fun ω => phi ω.1.1.1 ω.1.1.2 ω.2
  have hf : ∀ ω, MoT.Conf (f ω) dWin dWin := fun ω => phi_conf ω.1.2 ω.2
  have mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z := fun z _ => meas_phi z
  let G : Set ((TwoMarks × ℝ) × Fld dWin) := {p | GoodC (f p.1) c p.2 ∧ pullAdd dWin (f p.1) (fun _ => 0) p.2 ∈ N c}
  have mG : MeasurableSet G := (P475.meas_goodC hTV hf mf c).inter ((P475.meas_pull hf mf) (mN c))
  have hG : ∀ ω, ∀ᵐ J ∂levelLaw c, (ω, J) ∈ G := by
    rintro ⟨⟨⟨x, y⟩, h⟩, v⟩
    obtain ⟨B, hB⟩ := phi_aut h v
    have e : pullAdd dWin (phi x y v) (fun _ => 0) = mv B := funext fun J => IGBlueprint.Lib.PullAddCongr.pullAdd_congr hB _ _
    have hl : (levelLaw c).map (pullAdd dWin (phi x y v) fun _ => 0) = levelLaw c := by rw [e]; exact P475.mv_law B c
    have h1 := P475.fixed_good hTV (phi_conf h v) hl
    have h2 : ∀ᵐ J ∂(levelLaw c).map (mv B), J ∈ N c := by rw [P475.mv_law]; exact hN c
    filter_upwards [h1, ae_of_ae_map (P475.measurable_mv B).aemeasurable h2] with J a b
    refine ⟨a, ?_⟩
    show pullAdd dWin (phi x y v) (fun _ => 0) J ∈ N c
    rw [e]; exact b
  let S : Set ((ℂ × ℂ) × Fld dWin) := {p | GoodMarks p.1.1 p.1.2}
  have mS : MeasurableSet S := measurable_fst meas_marks
  let r : S × ℝ → (TwoMarks × ℝ) × Fld dWin := fun p => ((⟨p.1.1.1, p.1.2⟩, p.2), p.1.1.2)
  have mr : Measurable r :=
    ((Measurable.subtype_mk (measurable_subtype_coe.comp measurable_fst).fst).prodMk measurable_snd).prodMk
      (measurable_subtype_coe.comp measurable_fst).snd
  let B : Set S := {p | (volume : Measure ℝ) {v | (p, v) ∈ r ⁻¹' Gᶜ} = 0}
  have mB : MeasurableSet B := (measurable_measure_prodMk_left (mr mG.compl)) (measurableSet_singleton 0)
  refine ⟨Subtype.val '' B, mS.subtype_image mB, fun x y h => ?_, ?_⟩
  · let ω : TwoMarks := ⟨(x, y), h⟩
    have mT : MeasurableSet {q : Fld dWin × ℝ | ((ω, q.2), q.1) ∈ G} :=
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst) mG
    have k1 : ∀ᵐ q ∂(volume : Measure ℝ).prod (levelLaw c), ((ω, q.1), q.2) ∈ G :=
      (Measure.ae_prod_iff_ae_ae (((measurable_const.prodMk measurable_fst).prodMk measurable_snd) mG)).2 (ae_of_all _ fun v => hG (ω, v))
    have k2 : ∀ᵐ q ∂(levelLaw c).prod (volume : Measure ℝ), ((ω, q.2), q.1) ∈ G := by
      rw [← Measure.prod_swap] at k1
      exact ae_of_ae_map measurable_swap.aemeasurable k1
    exact (Measure.ae_ae_of_ae_prod k2).mono fun J hJ => ⟨⟨((x, y), J), h⟩, hJ, rfl⟩
  · rintro x y J h ⟨⟨p, hs⟩, hp, e⟩
    obtain rfl : p = ((x, y), J) := e
    exact hp

/-- The label of the first fraction, with the source. -/
def firstMarks (w : TreeSp) : (ℂ × ℂ) × Fld dWin := ((w.1.1.2, (freshMarked w.1.1 (w.2 [])).2), w.1.2)

theorem meas_first : Measurable firstMarks :=
  (measurable_fst.fst.snd.prodMk (P229.measurable_fresh.comp (measurable_fst.fst.prodMk ((measurable_pi_apply _).comp measurable_snd))).snd).prodMk
    measurable_fst.snd

theorem tree_near {N : ℝ → Set (Fld dWin)} (mN : ∀ c, MeasurableSet (N c)) (hN : ∀ c, ∀ᵐ J ∂levelLaw c, J ∈ N c) (c : ℝ) {ρ : Measure ℝ}
    (hρ : LengthLaw ρ) : ∀ᵐ w ∂treeMix ρ c, GoodMarks (firstMarks w).1.1 (firstMarks w).1.2 →
      NearGood N c (firstMarks w).1.1 (firstMarks w).1.2 (firstMarks w).2 := by
  obtain ⟨R, mR, h1, h2⟩ := exists_near mN hN c
  have := rootLaw_prob P158.l44 hρ
  have := fld_prob c
  have := P157.tree_prob
  let Bd : Set ((ℂ × ℂ) × Fld dWin) := {p | GoodMarks p.1.1 p.1.2} \ R
  have mBd : MeasurableSet Bd := (measurable_fst meas_marks).diff mR
  have key : ∀ᵐ w ∂treeMix ρ c, firstMarks w ∉ Bd := by
    refine (Measure.ae_prod_iff_ae_ae (meas_first mBd).compl).2 ?_
    refine (Measure.ae_prod_iff_ae_ae ?_).2 (ae_of_all _ fun e => ?_)
    · have : MeasurableSet {x : S05.D × Fld dWin | freshTreeUniforms {u | (x, u) ∈ firstMarks ⁻¹' Bd} = 0} :=
        (measurable_measure_prodMk_left (meas_first mBd)) (measurableSet_singleton 0)
      convert this using 2 with x
      simp only [ae_iff]; simp
    · have k1 : ∀ᵐ q ∂freshTreeUniforms.prod (gffLaw dWin fun _ => c), firstMarks ((e, q.2), q.1) ∉ Bd := by
        refine (Measure.ae_prod_iff_ae_ae ((meas_first.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)) mBd).compl).2
          (ae_of_all _ fun u => ?_)
        by_cases hg : GoodMarks e.2 (freshMarked e (u [])).2
        · exact (h1 _ _ hg).mono fun J hJ hb => hb.2 hJ
        · exact ae_of_all _ fun J hb => hg hb.1
      rw [← Measure.prod_swap] at k1
      exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable k1)
  exact key.mono fun w hw hg => h2 _ _ _ hg (by_contra fun hr => hw ⟨hg, hr⟩)

open K13 P1832 P1853

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- **All callers are near good.** -/
theorem near_good {N : ℝ → Set (Fld dWin)} (mN : ∀ c, MeasurableSet (N c)) (hN : ∀ c, ∀ᵐ J ∂levelLaw c, J ∈ N c)
    (hq : IsExploration q Λ) (hF : ∀ᵐ r ∂(Λ ⊗ₘ q), P231.Fair r.2.1.1.1) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n k, Met r.2.1 n → 
      GoodNode ((caller r.2.1 n).node.mean * heightGap) (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k)
        (S11.unitScalar depth (baseOf r.2) 0 n) →
      NearGood N ((caller r.2.1 n).node.mean * heightGap) (source r.2.1 n) (target r.2.1 n k) (S11.unitScalar depth (baseOf r.2) 0 n) := by
  have h1 : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n k, ∀ z : ℤ, Met r.2.1 n → (caller r.2.1 n).node.mean * heightGap = z * heightGap →
      ∀ᵐ u ∂freshTreeUniforms, (fun w => GoodMarks (firstMarks w).1.1 (firstMarks w).1.2 →
      NearGood N (z * heightGap) (firstMarks w).1.1 (firstMarks w).1.2 (firstMarks w).2)
        ((((quantum r.2.1 n).disk, source r.2.1 n), S11.unitScalar depth (baseOf r.2) 0 n),
        Function.update u ([] : Node) (frac (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k))) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun z => ?_
    by_cases hk : ∀ b, (S11.slotCaller depth b 0 n).kind ≠ 1
    · exact (slot_good P158.l44 _ (fun ρ hρ => tree_near mN hN _ hρ) hq n (birth_of (birth_tour hq n) hk) k).mono fun r hr hn => hr hn.1
    · push Not at hk
      obtain ⟨b,hb⟩ := hk
      exact ae_of_all _ fun r hn => absurd ((kind_const n _ b).trans hb) hn.2
  filter_upwards [h1, hF] with r a f n k hn g
  obtain ⟨m, t, a', V, hC, e⟩ := P231.slot_at hn.1
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (caller r.2.1 n).node.mean = z := by
    have hp := hC.present
    unfold caller
    rw [e]
    rw [P231.caller_node hC.wall] at hp ⊢
    exact P231.present_int f (P231.occurs_of f hC.wall hC.parity) t a' hp
  have hc : (caller r.2.1 n).node.mean * heightGap = z * heightGap := by rw [hz]
  have := P157.tree_prob
  obtain ⟨u, hu⟩ := (a n k z hn hc).exists
  obtain ⟨s, hs, H⟩ := g.len
  have e2 : freshMarked ((quantum r.2.1 n).disk, source r.2.1 n) (frac (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k)) =
      (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k) := fresh_frac hs H g.marks.1 g.marks.2.1
  simp only [firstMarks, Function.update_self] at hu
  rw [e2, ← hc] at hu
  exact hu g.marks

end CriticalFK.P1864
