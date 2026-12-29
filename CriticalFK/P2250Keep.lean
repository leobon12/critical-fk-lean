import CriticalFK.P2250Move
import CriticalFK.P2217Eat
import CriticalFK.P2220Ring

/-! P2250, part 2: slots of one side at two times (`into_keep`), and at time 0 as slots of the whole rim (`into_rim`). A slot whose height above the target stays below the length of the side keeps this height (`holds`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2250
open I01 S08 P1153 P1374 P1644 P2179
open P1798 (sg src first_ev start_lim ev_lt)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf)
open P2178 (SlotAt RimAt)
open P1823 (Stop)
open P2220 (side_len stay)

theorem floor_lim {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {c : ℝ} (hc : 0 ≤ c) : Tendsto (fun j => (⌊c * P j⌋₊ : ℝ) / P j) atTop (𝓝 c) :=
  (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc).comp hP

section limit
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- Every time before the end is the limit of steps. -/
theorem stop_ex (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < life v) : ∃ f, Stop p ω a v 1 f s := by
  by_cases h0 : G (path v) s = 0
  · exact ⟨fun j => ⌊(s : ℝ) * T p j⌋₊, floor_lim (T_atTop g.scale) s.coe_nonneg, fun h => absurd h0 h⟩
  · obtain ⟨I, hI⟩ := jump_at g hv hs h0
    have h3 := (at_next h0 hI).tendsto g hv
    exact ⟨_, h3, fun _ => ⟨I, hI, .of_forall fun _ => rfl⟩⟩

/-- **The side stays above a level** which is below its infimum. -/
theorem holds (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {s t : ℝ≥0} (ht : (t : ℝ≥0∞) < life v) {f h : ℕ → ℕ} (hf : Stop p ω a v 1 f s) (hh : Stop p ω a v 1 h t)
    {k : Fin 2} {D D' : ℝ} (hD : D < D') (hup : ∀ u, s ≤ u → u ≤ t → D' ≤ sw v k u) {H : ℕ → ℕ} (hH : Tendsto (fun j => (H j : ℝ) / p.scale j) atTop (𝓝 D)) :
    ∀ᶠ j in atTop, ∀ i, f j ≤ i → i ≤ h j → H j < len p ω a j i k := by
  by_contra hn
  have hfr : ∃ᶠ j in atTop, ∃ i, f j ≤ i ∧ i ≤ h j ∧ len p ω a j i k ≤ H j := by
    refine (not_eventually.1 hn).mono fun j hj => ?_
    push Not at hj
    exact hj
  have hNB := frequently_iff_neBot.1 hfr
  let V : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {j | ∃ i, f j ≤ i ∧ i ≤ h j ∧ len p ω a j i k ≤ H j})
  have hV : (V : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hV' : ∀ᶠ j in (V : Filter ℕ), ∃ i, f j ≤ i ∧ i ≤ h j ∧ len p ω a j i k ≤ H j := (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self _)
  let i : ℕ → ℕ := fun j => if q : ∃ i, f j ≤ i ∧ i ≤ h j ∧ len p ω a j i k ≤ H j then q.choose else 0
  have hi : ∀ᶠ j in (V : Filter ℕ), f j ≤ i j ∧ i j ≤ h j ∧ len p ω a j (i j) k ≤ H j := hV'.mono fun j q => by
    simp only [i, dite_eq_left q]; exact q.choose_spec
  have th := hh.1.mono_left hV
  have tf := hf.1.mono_left hV
  have hT := hV ((T_atTop g.scale).eventually_gt_atTop 0)
  obtain ⟨x, ⟨hx0, -⟩, hx⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t + 1)).ultrafilter_le_nhds (V.map fun j => (i j : ℝ) / T p j) (by
    rw [le_principal_iff]
    change ∀ᶠ j in (V : Filter ℕ), (i j : ℝ) / T p j ∈ Icc (0:ℝ) (t + 1)
    filter_upwards [hi, hT, th.eventually_lt_const (show (t : ℝ) < t + 1 by linarith)] with j h1 h2 h3
    exact ⟨div_nonneg (Nat.cast_nonneg _) h2.le, (div_le_div_of_nonneg_right (by exact_mod_cast h1.2.1) h2.le).trans h3.le⟩)
  have hx : Tendsto (fun j => (i j : ℝ) / T p j) V (𝓝 x) := hx
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ≥0, x = θ := ⟨⟨x, hx0⟩, rfl⟩
  have h1 : s ≤ θ := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto tf hx (by
    filter_upwards [hi, hT] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1.1) h2.le))
  have h2 : θ ≤ t := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto hx th (by
    filter_upwards [hi, hT] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1.2.1) h2.le))
  have hθ : (θ : ℝ≥0∞) < life v := lt_of_le_of_lt (ENNReal.coe_le_coe.2 h2) ht
  have low : ∀ {L : ℝ}, Tendsto (fun j => (len p ω a j (i j) k : ℝ) / p.scale j) V (𝓝 L) → L < D' := fun hL =>
    (le_of_tendsto_of_tendsto hL (hH.mono_left hV) (by
      filter_upwards [hi, hV (g.scale.eventually_gt_atTop 0)] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1.2.2) h2.le)).trans_lt hD
  have hDθ := hup θ h1 h2
  rcases h1.eq_or_lt with rfl | h1
  · exact absurd (low (P2217.stop_lim g hv hF hθ hf hV hx (hi.mono fun j h => h.1) k)) (not_lt.2 hDθ)
  by_cases hG : G (path v) θ = 0
  · exact absurd (low (lim_flat g hv hF hθ hG hV hx k)) (not_lt.2 hDθ)
  obtain ⟨J, hJ⟩ := P2217.at_exists g hv hθ hG
  by_cases hc : ∀ᶠ j in (V : Filter ℕ), J j < i j
  · exact absurd (low (lim_after g hv hθ hG hJ hV hx hc k)) (not_lt.2 hDθ)
  have hc := (Ultrafilter.eventually_not.2 hc).mono fun j h => not_lt.1 h
  refine absurd (low (lim_before g hv hθ hG hJ hV hx hc k)) (not_lt.2 ?_)
  exact P143.le_leftLim_of (side (path v) k).property h1 fun r hr => hup r hr.1.le (hr.2.le.trans h2)

/-- The step after a birth comes before every later stop. -/
theorem after_le (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) < life v) (h0 : G (path v) s ≠ 0) {I h : ℕ → ℕ} (hI : At p ω a v I s) (hh : Stop p ω a v 1 h t)
    {k : Fin 2} (hk : Function.leftLim (sw v k) s ≠ sw v k s) : ∀ᶠ j in atTop, I j + 1 ≤ h j := by
  rcases hst.eq_or_lt with rfl | hst
  · obtain ⟨I', hI', e⟩ := hh.2 h0
    suffices ∀ᶠ j in atTop, ¬ I' j < I j by filter_upwards [this, e] with j h1 h2; omega
    by_contra hn
    have hfr : ∃ᶠ j in atTop, I' j < I j := (not_eventually.1 hn).mono fun j => not_not.1
    have hNB := frequently_iff_neBot.1 hfr
    have hl : atTop ⊓ 𝓟 {j | I' j < I j} ≤ (atTop : Filter ℕ) := inf_le_left
    have hx := (at_tendsto g hv hI).mono_left hl
    refine hk (tendsto_nhds_unique (lim_before g hv ht h0 hI hl hx (.of_forall fun _ => le_rfl) k) (lim_after g hv ht h0 hI' hl hx ?_ k))
    exact (inf_le_right : _ ≤ 𝓟 {j | I' j < I j}) (mem_principal_self _)
  · exact lt_ev g tendsto_id ((at_next h0 hI).tendsto g hv) hh.1 (NNReal.coe_lt_coe.2 hst) |>.mono fun j h => le_of_lt h

end limit

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {a : S12.Address} {p : S12.PrimaryNode}

theorem tends_sub {f h : ℕ → ℕ} {x z : ℝ} (hf : Tendsto (fun j => (f j : ℝ) / y.primary.scale j) atTop (𝓝 x)) (hh : Tendsto (fun j => (h j : ℝ) / y.primary.scale j) atTop (𝓝 z)) :
    Tends y (fun j => (f j : ℤ) - h j) (x - z) :=
  (hf.sub hh).congr fun j => by push_cast; ring

/-- **Slots which stay.** -/
theorem into_keep (S : P1860.Fit y ω) (hv : (y.primary.limit ω).tree a = .inr p) (hF : Fine (side (path p), life p)) {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) < life p) {f h : ℕ → ℕ}
    (hf : Stop y.primary ω a p 1 f s) (hh : Stop y.primary ω a p 1 h t) (hle : ∀ᶠ j in atTop, f j ≤ h j) {k : Fin 2} {u w D : ℝ} (huw : u < w) (hw : w < sideOf p k t) (hu : sideOf p k t - u < D)
    (hup : ∀ r, s ≤ r → r ≤ t → D ≤ sideOf p k r) :
    ∃ v, Tends y v (sideOf p k s - sideOf p k t) ∧ Into y (fun j => SlotAt y ω j a (h j) k) (fun j => SlotAt y ω j a (f j) k) false v u w := by
  have g := S.sam.fine.base
  have hP := g.scale
  have hs := (ENNReal.coe_le_coe.2 hst).trans_lt ht
  have lf : Tendsto (fun j => (len y.primary ω a j (f j) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k s)) := P2217.stop_lim g hv hF hs hf le_rfl hf.1 (.of_forall fun _ => le_rfl) k
  have lh : Tendsto (fun j => (len y.primary ω a j (h j) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k t)) := P2217.stop_lim g hv hF ht hh le_rfl hh.1 (.of_forall fun _ => le_rfl) k
  refine ⟨_, tends_sub lf lh, ?_⟩
  obtain ⟨E, e1, e2⟩ := exists_between hu
  have hE := floor_lim hP (show 0 ≤ E by linarith)
  have H := holds g hv hF ht hf hh e2 hup hE
  have top : Tendsto (fun j => ((len y.primary ω a j (h j) k : ℝ) - u * y.primary.scale j) / y.primary.scale j) atTop (𝓝 (sideOf p k t - u)) :=
    (lh.sub (P1798.self_lim hP u)).congr fun j => by rw [sub_div]
  filter_upwards [H, hle, ev_lt hP top hE e1, ev_lt hP (P1798.self_lim hP w) lh hw] with j k1 k2 k3 k4 n x ℓ m1 m2 m3 ⟨z, hz, hl⟩
  have k5 : n < len y.primary ω a j (h j) k := by exact_mod_cast m2.trans_lt k4
  have k6 : len y.primary ω a j (h j) k - n < ⌊E * y.primary.scale j⌋₊ := by
    have : ((len y.primary ω a j (h j) k - n : ℕ) : ℝ) < ⌊E * y.primary.scale j⌋₊ := by rw [Nat.cast_sub k5.le]; linarith
    exact_mod_cast this
  obtain ⟨z0, hz0⟩ := P2078.state_earlier k2 hz
  have q1 := side_len (i := k) hz
  have q2 := side_len (i := k) hz0
  change _ = len y.primary ω a j (h j) k at q1
  change _ = len y.primary ω a j (f j) k at q2
  have r1 := k1 (h j) k2 le_rfl
  have r2 := k1 (f j) le_rfl k2
  have hb := P2217.label_back z.frame k (m := n) (by omega) (by omega) hl
  rw [q1, stay hz0 k2 hz fun q a1 a2 => k6.trans (k1 q a1 a2)] at hb
  simp only [Bool.false_eq_true, ite_false] at m3
  refine ⟨z0, hz0, P2217.label_at _ _ (by omega) (by omega) ?_⟩
  rw [q2, show len y.primary ω a j (f j) k - x = len y.primary ω a j (h j) k - n by omega]
  exact hb

/-- Source and perimeter, over the scale. -/
theorem src_lim (S : P1860.Fit y ω) (hv : (y.primary.limit ω).tree a = .inr p) (hF : Fine (side (path p), life p)) :
    0 < life p ∧ Tendsto (fun j => ((len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 : ℕ) : ℝ) / y.primary.scale j) atTop (𝓝 (perimOf p)) ∧
    Tendsto (fun j => (src y.primary ω a j : ℝ) / y.primary.scale j) atTop (𝓝 (sourceOf p * perimOf p)) ∧ ∀ᶠ j in atTop, src y.primary ω a j < len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 := by
  have T := S.sam.typ
  have g := T.base
  have hP := g.scale
  obtain ⟨p', hp', hg⟩ := P964.present T.conv.good a
  cases hv.symm.trans hp'
  have m0 : Tendsto (fun j => (len y.primary ω a j 0 0 : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p 0 0)) := start_lim g hv hF hg.life_pos 0
  have m1 : Tendsto (fun j => (len y.primary ω a j 0 1 : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p 1 0)) := start_lim g hv hF hg.life_pos 1
  have fe := first_ev T hv
  have pl : Tendsto (fun j => ((len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 : ℕ) : ℝ) / y.primary.scale j) atTop (𝓝 (perimOf p)) :=
    P2217.add_lim hP 2 ((m0.add m1).congr fun j => by push_cast; ring)
  refine ⟨hg.life_pos, pl, ?_, ?_⟩
  · have h1 := (P1697.source_lim' T a).mul pl
    have h2 : Tendsto (fun j => (src y.primary ω a j : ℝ) / y.primary.scale j - P560.sourceOf (P1697.tr y.primary ω j a) * (((len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 : ℕ) : ℝ) / y.primary.scale j)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP)
      filter_upwards [fe, hP.eventually_gt_atTop 0] with j ⟨c, z0, _, _, b1, b2, _⟩ hj
      rw [b1] at b2
      rw [Real.norm_eq_abs, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hj]
      exact div_le_div_of_nonneg_right b2 hj.le
    have h3 := h1.add h2
    rw [add_zero, hv] at h3
    exact h3.congr fun j => by ring
  · filter_upwards [P1697.data_ev T a, fe] with j ⟨c, a1, _, _, _, a5, _⟩ ⟨c', z0, b1, _, b2, _⟩
    cases a1.symm.trans b1
    have : src y.primary ω a j = c.sourceIndex := by simp [src, a1]
    rw [this]; exact a5.trans_eq b2

/-- **Slots at time 0 are slots of the whole rim.** -/
theorem into_rim (S : P1860.Fit y ω) (hv : (y.primary.limit ω).tree a = .inr p) (hF : Fine (side (path p), life p)) (k : Fin 2) {u w : ℝ} (h0 : 0 ≤ u) (h1 : u < w) (h2 : w ≤ sideOf p k 0) :
    ∃ u' w' τ κ v, u < u' ∧ u' < w' ∧ w' < w ∧ Tends y v κ ∧ 0 ≤ low τ κ u' w' ∧ high τ κ u' w' ≤ perimOf p ∧ Into y (fun j => SlotAt y ω j a 0 k) (fun j => RimAt y ω j a) τ v u' w' := by
  have g := S.sam.fine.base
  have hP := g.scale
  obtain ⟨l0, pl, sl, sle⟩ := src_lim S hv hF
  have m : ∀ k : Fin 2, Tendsto (fun j => (len y.primary ω a j 0 k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf p k 0)) := fun k => start_lim g hv hF l0 k
  have pos : ∀ k : Fin 2, 0 ≤ sideOf p k 0 := fun k => ge_of_tendsto (m k) ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)
  have e : perimOf p = sideOf p 0 0 + sideOf p 1 0 := rfl
  have wP : w ≤ perimOf p := by
    have := pos 0; have := pos 1
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] at h2 <;> linarith
  set A := sourceOf p * perimOf p with hA
  have A0 : 0 ≤ A := ge_of_tendsto sl ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)
  have A1 : A ≤ perimOf p := le_of_tendsto_of_tendsto sl pl (by
    filter_upwards [sle, hP.eventually_gt_atTop 0] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1.le) h2.le)
  have sl' : Tends y (fun j => (src y.primary ω a j : ℤ)) A := sl.congr fun j => by push_cast; rfl
  have fe := first_ev S.sam.typ hv
  set per : ℕ → ℕ := fun j => len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 with hper
  -- the place on the rim, with the turn
  have core : ∀ {u' w'}, u < u' → w' < w → ∀ᶠ j in atTop, ∀ n x ℓ : ℕ, u' * y.primary.scale j ≤ n → (n : ℝ) ≤ w' * y.primary.scale j → x < per j →
      (x % per j = (if k = 0 then src y.primary ω a j + n else src y.primary ω a j + per j - n) % per j) → SlotAt y ω j a 0 k n ℓ → RimAt y ω j a x ℓ := by
    intro u' w' h3 h4
    filter_upwards [fe, ev_lt hP (P1798.self_lim hP w') (m k) (h4.trans_le h2), hP.eventually_gt_atTop 0] with j ⟨d, z0, c1, c2, c3, _, c4, c5⟩ q1 q2 n x ℓ r1 r2 r3 r4 ⟨z, hz, hl⟩
    obtain rfl : z = z0 := Option.some.inj (hz.symm.trans c2)
    have n0 : 0 < n := by exact_mod_cast (mul_pos (h0.trans_lt h3) q2).trans_le r1
    have n1 : n < len y.primary ω a j 0 k := by exact_mod_cast r2.trans_lt q1
    have q3 := side_len (i := k) hz
    change _ = len y.primary ω a j 0 k at q3
    have hb := P2217.label_back z.frame k n0 (by omega) hl
    rw [q3] at hb
    refine ⟨d, c1, ?_⟩
    rw [Nat.mod_eq_of_lt r3] at r4
    have hpj : per j = len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 := rfl
    rw [r4]
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, ite_true] at hb n1 ⊢
      rw [← hb, c4 _ (by omega), c3, show src y.primary ω a j + len y.primary ω a j 0 0 - (len y.primary ω a j 0 0 - n) = src y.primary ω a j + n by omega]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false] at hb n1 ⊢
      rw [← hb, c5 _ (by omega), c3, show src y.primary ω a j + len y.primary ω a j 0 0 + 2 + (len y.primary ω a j 0 1 - n) = src y.primary ω a j + per j - n by omega]
  have cut : ∀ {m}, u < m → u < (2 * u + m) / 3 ∧ (2 * u + m) / 3 < (u + 2 * m) / 3 ∧ (u + 2 * m) / 3 < m := fun h => ⟨by linarith, by linarith, by linarith⟩
  by_cases hk : k = 0
  · by_cases hu : u < perimOf p - A
    · obtain ⟨b1, b2, b3⟩ := cut (lt_min h1 hu)
      set u' := (2 * u + min w (perimOf p - A)) / 3
      set w' := (u + 2 * min w (perimOf p - A)) / 3
      have b4 := b3.trans_le (min_le_left _ _)
      have b5 := b3.trans_le (min_le_right _ _)
      refine ⟨u', w', false, A, _, b1, b2, b4, sl', ?_, ?_, ?_⟩
      · simp only [low, Bool.false_eq_true, ite_false]; linarith
      · simp only [high, Bool.false_eq_true, ite_false]; linarith
      · filter_upwards [core b1 b4, P1798.ev_lt hP ((P1798.self_lim hP w').add sl |>.congr fun j => (add_div _ _ _).symm) pl (show w' + A < perimOf p by linarith)] with j q1 q2 n x ℓ r1 r2 r3
        simp only [Bool.false_eq_true, ite_false] at r3
        have : n + src y.primary ω a j < per j := by exact_mod_cast (show (n : ℝ) + src y.primary ω a j < per j by linarith)
        refine q1 n x ℓ r1 r2 (by omega) ?_
        rw [ite_eq_left hk, show x = src y.primary ω a j + n by omega]
    · obtain ⟨b1, b2, b3⟩ := cut h1
      set u' := (2 * u + w) / 3
      set w' := (u + 2 * w) / 3
      refine ⟨u', w', false, A - perimOf p, _, b1, b2, b3, tends_sub sl pl, ?_, ?_, ?_⟩
      · simp only [low, Bool.false_eq_true, ite_false]; linarith
      · simp only [high, Bool.false_eq_true, ite_false]; linarith
      · filter_upwards [core b1 b3, sle, P1798.ev_lt hP (P1798.self_lim hP w') pl (show w' < perimOf p by linarith)] with j q1 q2 q3 n x ℓ r1 r2 r3
        simp only [Bool.false_eq_true, ite_false] at r3
        have q4 : n < per j := by exact_mod_cast r2.trans_lt q3
        have q2 : src y.primary ω a j < per j := q2
        have r3 : (x : ℤ) = (src y.primary ω a j : ℤ) - (per j : ℕ) + n := r3
        refine q1 n x ℓ r1 r2 (by omega) ?_
        rw [ite_eq_left hk, show src y.primary ω a j + n = x + per j by omega, Nat.add_mod_right]
  · by_cases hu : u < A
    · obtain ⟨b1, b2, b3⟩ := cut (lt_min h1 hu)
      set u' := (2 * u + min w A) / 3
      set w' := (u + 2 * min w A) / 3
      have b4 := b3.trans_le (min_le_left _ _)
      have b5 := b3.trans_le (min_le_right _ _)
      refine ⟨u', w', true, A, _, b1, b2, b4, sl', ?_, ?_, ?_⟩
      · simp only [low, ite_true]; linarith
      · simp only [high, ite_true]; linarith
      · filter_upwards [core b1 b4, sle] with j q1 q2 n x ℓ r1 r2 r3
        simp only [ite_true] at r3
        have q2 : src y.primary ω a j < per j := q2
        refine q1 n x ℓ r1 r2 (by omega) ?_
        rw [ite_eq_right hk, show src y.primary ω a j + per j - n = x + per j by omega, Nat.add_mod_right]
    · obtain ⟨b1, b2, b3⟩ := cut h1
      set u' := (2 * u + w) / 3
      set w' := (u + 2 * w) / 3
      have hs : Tends y (fun j => (src y.primary ω a j : ℤ) + per j) (A + perimOf p) := (sl.add pl).congr fun j => by simp only [Int.cast_add, Int.cast_natCast]; rw [add_div]
      refine ⟨u', w', true, A + perimOf p, _, b1, b2, b3, hs, ?_, ?_, ?_⟩
      · simp only [low, ite_true]; linarith
      · simp only [high, ite_true]; linarith
      · filter_upwards [core b1 b3, P1798.ev_lt hP sl (P1798.self_lim hP u') (show A < u' by linarith)] with j q1 q2 n x ℓ r1 r2 r3
        simp only [ite_true] at r3
        have q4 : src y.primary ω a j < n := by exact_mod_cast q2.trans_le r1
        refine q1 n x ℓ r1 r2 (by omega) ?_
        rw [ite_eq_right hk, show src y.primary ω a j + per j - n = x by omega]

end CriticalFK.P2250
#print axioms CriticalFK.P2250.into_keep
#print axioms CriticalFK.P2250.into_rim
