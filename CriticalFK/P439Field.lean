import MoT.S15O1
import MoT.S15O3D
import MoT.S13C0D
import MoT.Pf.S19_N1w
import MoT.Pf.S17_N7c
import IGBlueprint.Lib.N31_7FinDim
import IGBlueprint.Lib.N79_1RingUnique

/-! P439, part 2: fields. Equality of two fields is local; the change of coordinates by a map which is pasted from charts of pieces; off a thin
set this determines the field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal

namespace CriticalFK.P439

/-- **Equality of fields is local.** -/
theorem fld_local {V : Window} {F G : Fld V} {ι : Type} (O : ι → Window) (hO : ∀ i, O i ≤ V)
    (hcov : ∀ z ∈ points V, ∃ i, z ∈ points (O i)) (he : ∀ i, restrictField (O i) F = restrictField (O i) G) : F = G := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  have h2 := Lib.N21_2Fin.rep_of_local (F - G) (U := points V) (g := fun _ => 0)
    continuousOn_const (c := 0) (fun z hz => ?_) φ φ.tsupport_subset
  · simp only [zero_mul, integral_zero, add_zero] at h2
    exact sub_eq_zero.1 h2
  · obtain ⟨i, hi⟩ := hcov z hz
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (O i).isOpen z hi
    refine ⟨δ, hδ, hb.trans (hO i), fun ψ hψ => ?_⟩
    obtain ⟨χ, hχ⟩ := Lib.N21_2Fin.exists_test_window (W := O i) ψ (hψ.trans hb)
    have e : asTest V χ = ψ := by
      ext z; rw [Lib.N4_7.asTest_apply (hO i), hχ]
    have h1 := congrArg (fun k : Fld (O i) => k χ) (he i)
    simp only [Lib.N4_7.restrictField_apply (hO i), e] at h1
    simp only [zero_mul, integral_zero, add_zero]
    exact sub_eq_zero.2 h1

theorem conf_id {W V : Window} (h : W ≤ V) : Conf id W V := ⟨differentiableOn_id, injOn_id _, fun _ hz => h hz⟩

/-- Restriction, then a chart of the smaller window. -/
theorem chg_of_restrict (γ : ℝ) {U V W : Window} {f : ℂ → ℂ} (hVU : V ≤ U) (hf : Conf f W V) (h : Fld U) :
    chg γ W f (restrictField V h) = chg γ W f h := by
  rw [Pf.S17_N7.restr_eq γ hVU, chg_comp γ (conf_id hVU) hf]; rfl

theorem conf_inv {p : ℂ → ℂ} {V W : Window} {U : Window} (hp : Conf p V U) (hW : points W = p '' points V) :
    Conf (Function.invFunOn p (points V)) W V where
  diff := by
    have := Lib.N79_1Ring.differentiableOn_invFunOn V.isOpen hp.diff hp.inj
    rwa [hW]
  inj := by rw [hW]; exact (Function.invFunOn_injOn_image p (points V))
  maps := by rw [hW]; exact fun z hz => Function.invFunOn_mem hz

/-- **One piece.** `p`, `q` are the charts of a piece in two surfaces, `g` identifies the parts `V` of the two charts, and `ψ` is the map of the
surfaces. -/
theorem field_piece (γ : ℝ) {x y : HField} {p q g ψ : ℂ → ℂ} {V W : Window} (hV : V ≤ hWin) (hp : Conf p hWin hWin)
    (hq : Conf q hWin hWin) (hg : Conf g V hWin) (hW : points W = p '' points V) (hWH : W ≤ hWin)
    (hψ : ∀ w ∈ points V, ψ (p w) = q (g w))
    (he : chg γ V g (chg γ hWin q y) = restrictField V (chg γ hWin p x)) : chg γ W ψ y = restrictField W x := by
  have hpV : Conf p V hWin := ⟨hp.diff.mono hV, hp.inj.mono hV, hp.maps.mono_left hV⟩
  have hr := conf_inv hpV hW
  set r := Function.invFunOn p (points V)
  have hpr : ∀ z ∈ points W, p (r z) = z := fun z hz => Function.invFunOn_eq (show ∃ w ∈ points V, p w = z by
    rw [hW] at hz; exact hz)
  have hqg : Conf (q ∘ g) V hWin := ⟨hq.diff.comp hg.diff hg.maps, hq.inj.comp hg.inj hg.maps, hq.maps.comp hg.maps⟩
  calc chg γ W ψ y = chg γ W ((q ∘ g) ∘ r) y := S13C0.chg_congr y fun z hz => by
          show ψ z = q (g (r z))
          rw [← hψ _ (hr.maps hz), hpr z hz]
    _ = chg γ W r (chg γ V g (chg γ hWin q y)) := by rw [chg_comp γ hq hg, chg_comp γ hqg hr]
    _ = chg γ W (p ∘ r) x := by rw [he, chg_of_restrict γ hV hr, chg_comp γ hp ⟨hr.diff, hr.inj, fun z hz => hV (hr.maps hz)⟩]
    _ = chg γ W id x := S13C0.chg_congr x fun z hz => hpr z hz
    _ = _ := (Pf.S17_N7.restr_eq γ hWH x).symm

/-- **The pasted field.** The two fields agree on open sets which cover the window up to a thin set. -/
theorem field_glue (γ : ℝ) {x y : HField} (hx : NegSobolev (1 / 8) x) (hy : NegSobolev (1 / 8) y) {T : Set ℂ}
    (hT : S15O1.IsThin hWin T) {V : Window} (hV : V ≤ hWin) {ψ : ℂ → ℂ} (hψ : Conf ψ V hWin) {ι : Type} (O : ι → Window)
    (hO : ∀ i, O i ≤ V) (hcov : ∀ z ∈ points V, z ∉ T → ∃ i, z ∈ points (O i))
    (he : ∀ i, chg γ (O i) ψ y = restrictField (O i) x) : chg γ V ψ y = restrictField V x := by
  have hop : IsOpen (points V \ T) := by
    have : points V \ T = points V ∩ (points hWin \ T) := by
      ext z; exact ⟨fun h => ⟨h.1, hV h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [this]; exact V.isOpen.inter hT.1
  have hTV : S15O1.IsThin V T := ⟨hop, (dimH_mono (inter_subset_inter_left _ hV)).trans_lt hT.2⟩
  refine S15O1.field_unique hTV (Lib.N31_7Fin.sob_restrict hV hx) (S15O3.chg_neg γ hψ (by norm_num) (by norm_num) hy) ?_
  set W := win (points V \ T)
  have hW : points W = points V \ T := hop.interior_eq
  have hWV : W ≤ V := fun z hz => by
    have : z ∈ points W := hz
    rw [hW] at this; exact this.1
  let O' : ι → Window := fun i => O i ⊓ W
  refine fld_local O' (fun i => inf_le_right) (fun z hz => ?_) fun i => ?_
  · have h1 := hz
    rw [hW] at h1
    obtain ⟨i, hi⟩ := hcov z h1.1 h1.2
    exact ⟨i, hi, hz⟩
  · have h1 : O' i ≤ O i := inf_le_left
    rw [Lib.N21_2.restrictField_trans inf_le_right hWV, Lib.N21_2.restrictField_trans inf_le_right hWV,
      Lib.N21_2.restrictField_trans (h1.trans (hO i)) hV, ← Pf.S19_N1.chg_restrict γ (h1.trans (hO i)) hψ,
      Pf.S19_N1.chg_restrict γ h1 ⟨hψ.diff.mono (hO i), hψ.inj.mono (hO i), hψ.maps.mono_left (hO i)⟩, he i,
      Lib.N21_2.restrictField_trans h1 ((hO i).trans hV)]

end CriticalFK.P439
