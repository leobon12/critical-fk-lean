import CriticalFK.P1372Trace
import CriticalFK.P1372Weight
import CriticalFK.P1372Error
import CriticalFK.P1372Bound
import CriticalFK.P1209Data

/-! P1372: at one sample, the error in a child cell seen from the other side is at most twice
the averaged error of the two records plus a vanishing boundary part. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open InteractingSLE.LocalSets
namespace CriticalFK.P1372
open S10 P801 P1209 P1317
open P1183 (bk punct mv punct_le)
open P25 (rn rn_lt dn dn_pos)
open P1187 (up errF errFL up_rel measurable_errF)

/-- Compact parts of a side in a chart where the side is bounded. -/
theorem chart_compact {a : ℂ} {n : ℕ} {W : S10.Wall} (hW : W.Valid) {s : Side}
    (hd : sid a W s ≤ dsk n) {L : Set Sph} (hL : IsCompact L) (hLW : L ⊆ W.side s) :
    ∃ L' : Set ℂ, IsCompact L' ∧ L' ⊆ H \ up (lft n) (sid a W s) ∧
      ∀ y, y - lft n ≠ 0 → y ∉ L' → pt (bk a (y - lft n)) ∉ L := by
  set K : Set Sph := Lib.SphereTopology.toPole a '' L with hK
  have hKc : IsCompact K := hL.image (Lib.SphereTopology.toPole a).continuous
  have hKr : K ⊆ range (OnePoint.some : ℂ → Sph) := by
    intro x hx
    have hne : x ≠ pole := by
      rintro rfl
      exact off_of_dsk hW hd (hLW ((P1183.pole_mem_iff a L).1 hx))
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hne
    exact ⟨y, hy⟩
  have hc : IsCompact (pt ⁻¹' K) :=
    (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff hKr).2 hKc
  refine ⟨(fun w => w + lft n) '' (pt ⁻¹' K), hc.image (continuous_add_const _), ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [P1187.compl_up_eq (lifts_of_dsk hd), mem_preimage, add_sub_cancel_right, sid,
      P206.points_side, P1183.mv_side a hW]
    exact image_mono hLW hw
  · intro y hy hyL h
    exact hyL ⟨y - lft n, (P1183.mem_image_iff a hy L).2 h, sub_add_cancel _ _⟩

theorem measurable_errFL {S C : Set ℂ} (hS : S ⊆ H ∧ IsOpen (H \ S)) (hC : C ⊆ H ∧ IsOpen (H \ C))
    {w : ℂ → ℝ} (hw : Measurable w) (η T : ℝ) : Measurable fun y => errFL η T S C w y := by
  have h1 : ∀ i, Measurable fun y => errF (dn i) (dn_pos i) η T S C w y := fun i => by
    have h := measurable_errF (Ω := Unit) (A := fun _ => S) (C := fun _ => C)
      (w := fun p => w p.2) measurable_const (fun _ => hS) measurable_const (fun _ => hC)
      (hw.comp measurable_snd) (dn_pos i) η T
    exact Measurable.of_uncurry_left
      (f := fun (_ : Unit) y => errF (dn i) (dn_pos i) η T S C w y) h (x := ())
  exact Measurable.liminf h1

/-- **One sample point.** `Q` is the union of the child cells, `X.side u` one of them. -/
theorem control {W W₂ X : S10.Wall} {s s₂ u : Side} {k n : ℕ} {Q : Window} (hW : W.Valid)
    (hW₂ : W₂.Valid) (hX : X.Valid) (hc : closure (W₂.side s₂.opp) ⊆ W.side s)
    (hd : sid (rationalPoint k) W₂ s₂ ≤ dsk n) (hXQ : sideWindow X u ≤ Q)
    (hQ : Q ≤ sideWindow W s) {g : PlaneField} {v v' r : ℂ → ℝ} {e K : ℝ}
    (hv : Harmonic (points (sideWindow W s ⊓ sideWindow W₂ s₂)) v)
    (hK : ∀ z ∈ points (sideWindow W s ⊓ sideWindow W₂ s₂), |v z| ≤ K)
    (hg : ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow W s ⊓ sideWindow W₂ s₂) →
      g φ = ∫ z, v z * φ z)
    (ht : P1081.PhysicalBoundaryTrace ⊤ g (W₂.side s₂) (W.side s) e) (mr : Measurable r)
    (hr : ∀ z ∈ points (Q ⊓ sideWindow W₂ s₂), r z = v' z - v z) {t : ℝ} (ht0 : 0 < t) (z : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, Err k n W₂ X s₂ u e v' z t (rn j) ≤
      2 * avg k n ((z - rationalPoint k)⁻¹ + lft n) t (rn j) (sid (rationalPoint k) W₂ s₂)
        (ch (rationalPoint k) (sideWindow W s ⊓ sideWindow W₂ s₂))
        (ch (rationalPoint k) (Q ⊓ sideWindow W₂ s₂)) r + ENNReal.ofReal ε * weight j := by
  set a : ℂ := rationalPoint k with ha
  set S : Window := sid a W₂ s₂ with hS
  set A : Window := ch a (sideWindow W s ⊓ sideWindow W₂ s₂) with hA
  set O : Window := ch a (Q ⊓ sideWindow W₂ s₂) with hO
  set C : Window := punct (S ⊓ sid a X u) with hC
  have hAS : A ≤ S := ch_side a hW₂ inf_le_right
  have hOA : O ≤ A := ch_mono a (inf_le_inf_right _ hQ)
  have hCO : C ≤ O := fun w hw => mem_ch.2 ⟨hw.2,
    hXQ ((match_sid a hX u w hw.2).1 hw.1.2), (match_sid a hW₂ s₂ w hw.2).1 hw.1.1⟩
  have hCH : ∀ y ∈ H \ up (lft n) C, y - lft n ∈ points C := fun y hy => by
    rw [P1187.compl_up] at hy; exact hy.2
  set q : ℂ → ℝ := fun y => v (bk a (y - lft n)) - e with hq
  have hqK : ∀ y ∈ H \ up (lft n) C, |q y| ≤ K + |e| := fun y hy =>
    (abs_sub _ _).trans (add_le_add_left (hK _ (mem_ch.1 (hOA (hCO (hCH y hy)))).2) _)
  have hSo := (up_rel (lft n) S)
  have hrem := remainder (S := up (lft n) S) hSo.1 hSo.2 (z := (z - a)⁻¹ + lft n)
    (simply_up hW₂ hd) (R := rest t⁻¹ (up (lft n) C) q)
    (M := ENNReal.ofReal (K + |e|) + ENNReal.ofReal (2 * (K + |e|) ^ 2) * ENNReal.ofReal t⁻¹⁻¹)
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)
    (rest_bound _ _ hqK) (fun ε' hε' => by
      obtain ⟨η, hη, h1⟩ := rest_small (inv_pos.2 ht0) hε'
      obtain ⟨L, hL, hLS, h2⟩ := near_boundary hW hW₂ hc hv hK hg ht hη
      obtain ⟨L', hL', hLS', h3⟩ := chart_compact hW₂ hd hL hLS
      refine ⟨L', hL', hLS', fun y hy => h1 _ _ _ fun hyC => ?_⟩
      have h4 := hCH y hyC
      exact (h2 _ (mem_ch.1 (hOA (hCO h4))).2 (h3 y h4.2 hy)).le) hε
  filter_upwards [hrem] with j hj
  have mw : Measurable fun y => r (bk a (y - lft n)) :=
    mr.comp (by unfold bk; fun_prop : Measurable fun y : ℂ => bk a (y - lft n))
  have mE := measurable_errFL (up_rel (lft n) A) (up_rel (lft n) O) mw t t⁻¹
  have mW := measurable_weight hSo.1 hSo.2 (rn j) ((z - a)⁻¹ + lft n)
  have hpt : ∀ y, errFL t t⁻¹ (up (lft n) S) (up (lft n) C) (fun y => v' (bk a (y - lft n)) - e) y ≤
      2 * errFL t t⁻¹ (up (lft n) A) (up (lft n) O) (fun y => r (bk a (y - lft n))) y +
        rest t⁻¹ (up (lft n) C) q y := fun y => by
    refine errFL_le (fun δ hδ hF => ⟨⟨hF.1, hF.2.mono_left (up_anti hCO)⟩,
      rd_mono hd hAS hCO (hOA.trans (hAS.trans hd)) (hCO.trans (hOA.trans (hAS.trans hd))) hδ hF⟩)
      fun hy => ?_
    simp only [hq]
    rw [hr _ (mem_ch.1 (hCO (hCH y hy))).2]
    ring
  calc Err k n W₂ X s₂ u e v' z t (rn j) ≤
        ∫⁻ y, (2 * (P25.W (rn j) (up (lft n) S) ((z - a)⁻¹ + lft n) y *
          errFL t t⁻¹ (up (lft n) A) (up (lft n) O) (fun y => r (bk a (y - lft n))) y) +
          P25.W (rn j) (up (lft n) S) ((z - a)⁻¹ + lft n) y * rest t⁻¹ (up (lft n) C) q y) := by
        refine lintegral_mono fun y => (mul_le_mul_right (hpt y) _).trans (le_of_eq ?_)
        ring
    _ = _ := by
        have mP : Measurable fun y => P25.W (rn j) (up (lft n) S) ((z - a)⁻¹ + lft n) y *
            errFL t t⁻¹ (up (lft n) A) (up (lft n) O) (fun y => r (bk a (y - lft n))) y :=
          mW.mul mE
        rw [lintegral_add_left (mP.const_mul 2), lintegral_const_mul 2 mP]
        rfl
    _ ≤ _ := add_le_add le_rfl hj

end CriticalFK.P1372
