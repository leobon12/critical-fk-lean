import CriticalFK.P1734Steps

/-! P1734: the bound with readings on both sides, from the exchange at the address `l` and the bound for the opposite root disk. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1734
open I01 P594 S03 S48 P1158 P480

variable {N : ℕ} {as : Fin N → Bool × List ℕ} {P : ℝ} {l : S12.Address} {V : Set (P1679.Vals N)} {W : Set ℕ}

theorem some_of_per {x : PalmSample} (h : 0 < diskPerimeter l x) : (finiteCaller x l).isSome := by
  unfold diskPerimeter at h
  cases hc : finiteCaller x l with
  | none => rw [hc] at h; simp at h
  | some d => rfl

theorem good_cut (h3 : CriticalFK.P1158.Gap3) (h4 : CriticalFK.P1158.Gap4) (h5 : CriticalFK.P1158.Gap5) (hV : MeasurableSet V) (hl : Apart as l)
    (hW : ∀ p ∈ W, 3 ≤ p) : Good P l (cutSet as P l V W) {F | 0 < F.1} where
  meas := cutSet_measurable hV
  some x hx := some_of_per (by have := hW _ hx.1.2.1; omega)
  hold x hx D hD := by
    have h := hW _ hx.1.2.1
    rw [hD.perimeter] at h
    exact ⟨by change 0 < D.filling.1; omega, by omega⟩
  same a b _ _ h ha hb := same_plain h3 (cut_step h4 h5 hl _) a b h ha hb

theorem good_end (h3 : CriticalFK.P1158.Gap3) (hF : StopFan) (hV : MeasurableSet V) (hl : Apart as l)
    (hW : ∀ p ∈ W, 3 ≤ p) (τ : Option ℕ) (j : ℕ) : Good P l (endSet as P l V W τ j) (endFill τ j) where
  meas := endSet_measurable hV τ j
  some x hx := some_of_per (by have := hW _ hx.1.2.1; omega)
  hold x hx D hD := by
    have h := hW _ hx.1.2.1
    rw [hD.perimeter] at h
    obtain ⟨-, -, d, hd, rfl, hp⟩ := hx
    have hv := (finiteCaller_valid hd).2.2
    rw [hole_fill hd hD] at hp hv
    exact ⟨⟨by omega, hv.resolve_right (by omega), hp⟩, by omega⟩
  same a b _ _ h ha hb := by
    have hs := end_step (P := P) (V := V) (W := W) hF hl τ j
    cases τ with
    | none =>
      refine same_coin h3 (endSet_measurable hV none j) (H := endFill none j) (fun F hF => hF) ?_ a b h ha hb
      exact fun x x' D D' ρ g1 g2 g3 g4 g5 => hs x x' D D' ρ g1 g2 g3 g4 fun _ => g5
    | some i =>
      refine same_plain h3 ?_ a b h ha hb
      exact fun x x' D D' ρ g1 g2 g3 g4 _ => hs x x' D D' ρ g1 g2 g3 g4 fun h => by cases h

theorem prof_disj {F : S08.Filling} {τ τ' : Option ℕ} (hp : 2 ≤ F.1) (h : F ∈ Prof τ) (h' : F ∈ Prof τ') : τ = τ' := by
  have no : ∀ i, F ∈ Prof none → F ∈ Prof (some i) → False := by
    rintro i ⟨C, E, h1, h2⟩ ⟨C', E', -, -, h3⟩
    obtain ⟨w, hw⟩ := reads_runs .left [C.1] one_pos C.1 (by simp)
    exact not_both h3 h2 (k := 1) one_pos (by omega) hw
  cases τ with
  | none => cases τ' with
    | none => rfl
    | some i => exact (no i h h').elim
  | some i => cases τ' with
    | none => exact (no i h' h).elim
    | some i' =>
      obtain ⟨C, E, h1, -, h3⟩ := h
      obtain ⟨C', E', h1', -, h3'⟩ := h'
      rw [← h1, ← h1', (h3.pieces_unique h3').1]

theorem crit_nonzero {p : ℕ} (hp : 0 < p) : crit p {F | 0 < F.1} = 1 := by
  refine (prob_compl_eq_zero_iff (by exact .of_discrete)).1 (ae_iff.1 ?_)
  filter_upwards [crit_per p] with E hE
  rw [hE]; exact hp

/-- **The bound for one size**, at an address below a root. -/
theorem base_bound (h1 : CriticalFK.P1158.Gap1) (h2 : CriticalFK.P1158.Gap2) (h3 : CriticalFK.P1158.Gap3) (h4 : CriticalFK.P1158.Gap4)
    (h5 : CriticalFK.P1158.Gap5) (hF : StopFan) (hP : 1 < P) (hV : MeasurableSet V) (hl : Apart as l) (hW : ∀ p ∈ W, 3 ≤ p) (n : ℕ) (θ : ℝ≥0∞)
    (hθ : ∀ p ∈ W, ∀ v ≤ 2 * (n + 1), crit p {F | diskVolume F.2 = v} ≤ θ)
    (hθ' : ∀ p ∈ W, ∀ v ≤ 2 * (n + 1), ∀ τ j, crit p {F | rr j F ∈ Prof τ ∧ diskVolume F.2 = v} ≤ θ * crit p {F | rr j F ∈ Prof τ}) :
    pairLaw P (base as P l V W ∩ sizeSet n) ≤ 2 * θ * pairLaw P {x | P1682.obs2 as P x ∈ V} := by
  have b1 : pairLaw P (cutSet as P l V W ∩ sizeSet n) ≤ θ * pairLaw P (cutSet as P l V W) :=
    size_bound h1 h2 hP (good_cut h3 h4 h5 hV hl hW) n θ fun x hx D hD v hv => by
      have hw := hx.1.2.1
      rw [hD.perimeter] at hw
      rw [crit_nonzero (by have := hW _ hw; omega), mul_one]
      exact (measure_mono (t := {F | diskVolume F.2 = v}) fun F hF => hF.2).trans (hθ _ hw v hv)
  have b2 : ∀ q : Option ℕ × ℕ, pairLaw P (endSet as P l V W q.1 q.2 ∩ sizeSet n) ≤ θ * pairLaw P (endSet as P l V W q.1 q.2) := fun ⟨τ, j⟩ =>
    size_bound h1 h2 hP (good_end h3 hF hV hl hW τ j) n θ fun x hx D hD v hv => by
      have hw := hx.1.2.1
      obtain ⟨hfl, -⟩ := (good_end (P := P) h3 hF hV hl hW τ j).hold x hx D hD
      rw [hD.perimeter] at hw
      have e : crit D.filling.1 (endFill τ j) = crit D.filling.1 {F | rr j F ∈ Prof τ} := by
        refine measure_congr ?_
        filter_upwards [crit_per D.filling.1] with F hF
        exact propext ⟨fun h => h.2.2, fun h => ⟨by rw [hF]; exact hfl.1, by rw [hF]; exact hfl.2.1, h⟩⟩
      rw [e]
      exact (measure_mono (t := {F | rr j F ∈ Prof τ ∧ diskVolume F.2 = v}) fun F hF => ⟨hF.1.2.2, hF.2⟩).trans (hθ' _ hw v hv τ j)
  have hd : Pairwise (Function.onFun Disjoint fun q : Option ℕ × ℕ => endSet as P l V W q.1 q.2) := by
    rintro ⟨τ, j⟩ ⟨τ', j'⟩ hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    have hw := hW _ hx.1.2.1
    obtain ⟨-, -, d, hd, rfl, hp⟩ := hx
    obtain ⟨-, -, d', hd', rfl, hp'⟩ := hx'
    obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
    have h6 : diskPerimeter l x = d.disk.filling.1 := by simp [diskPerimeter, hd]
    exact Prod.ext (prof_disj (F := rr d.sourceIndex d.disk.filling) (by change 2 ≤ d.disk.filling.1; omega) hp hp') rfl
  have cover : base as P l V W ∩ sizeSet n ⊆ (cutSet as P l V W ∩ sizeSet n) ∪ ⋃ q : Option ℕ × ℕ, endSet as P l V W q.1 q.2 ∩ sizeSet n := by
    rintro x ⟨hx, hn⟩
    by_cases hc : Cut x l
    · exact .inl ⟨⟨hx, hc⟩, hn⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (some_of_per (x := x) (l := l) (by have := hW _ hx.2.1; omega))
    obtain ⟨g, hg, ht⟩ := survivor hd hl.ne hl.ne' hc
    obtain ⟨τ, hτ⟩ := survivor_prof (finiteCaller_valid hg) (P1311.caller_located hx.1 hg).toPlaced ht
    exact .inr (mem_iUnion.2 ⟨(τ, d.sourceIndex), ⟨hx, hc, d, hd, rfl, hτ⟩, hn⟩)
  have low : ∀ S ⊆ base as P l V W, pairLaw P S ≤ pairLaw P {x | P1682.obs2 as P x ∈ V} := fun S hS => measure_mono fun x hx => (hS hx).2.2
  calc _ ≤ pairLaw P (cutSet as P l V W ∩ sizeSet n) + ∑' q : Option ℕ × ℕ, pairLaw P (endSet as P l V W q.1 q.2 ∩ sizeSet n) :=
        (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add_right (measure_iUnion_le _) _))
    _ ≤ θ * pairLaw P (cutSet as P l V W) + ∑' q : Option ℕ × ℕ, θ * pairLaw P (endSet as P l V W q.1 q.2) :=
        add_le_add b1 (ENNReal.tsum_le_tsum b2)
    _ = θ * pairLaw P (cutSet as P l V W) + θ * pairLaw P (⋃ q : Option ℕ × ℕ, endSet as P l V W q.1 q.2) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hd fun q => endSet_measurable hV q.1 q.2]
    _ ≤ θ * pairLaw P {x | P1682.obs2 as P x ∈ V} + θ * pairLaw P {x | P1682.obs2 as P x ∈ V} :=
        add_le_add (mul_le_mul_right (low _ inter_subset_left) _) (mul_le_mul_right (low _ (iUnion_subset fun q => inter_subset_left)) _)
    _ = _ := by ring

theorem cst_ne_top (α : ℝ) : cst α ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The address is below a root. -/
theorem hole_bound (h1 : CriticalFK.P1158.Gap1) (h2 : CriticalFK.P1158.Gap2) (h3 : CriticalFK.P1158.Gap3) (h4 : CriticalFK.P1158.Gap4)
    (h5 : CriticalFK.P1158.Gap5) (hF : StopFan) (as : Fin N → Bool × List ℕ) (b : Bool × List ℕ) (hb : b.2 ≠ [])
    (hab : ∀ i, ¬ (b.1 = (as i).1 ∧ b.2 <+: (as i).2)) (M : ℝ) (hM : 1 < M) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ V : Set (P1679.Vals N), MeasurableSet V →
      exactPalmLaw n (unitScale n) {x | P1682.Hole M (unitScale n) b x ∧ P1682.obs2 as (unitScale n) x ∈ V} ≤
        K * pairLaw (unitScale n) {x | P1682.obs2 as (unitScale n) x ∈ V} := by
  obtain ⟨C, hC, h'⟩ := P1161.size_probability
  have hl := apart_of hb hab
  have hB : Tendsto (fun n : ℕ => B (n+1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  have hM0 : 0 < M⁻¹ := inv_pos.2 (by linarith)
  have hM1 : M⁻¹ < M + 1 := (inv_le_one_of_one_le₀ hM.le).trans_lt (by linarith)
  set c := max (cst M⁻¹) (cst (M⁻¹ / 4))
  have hc : c ≠ ⊤ := max_ne_top (cst_ne_top _) (cst_ne_top _)
  refine ⟨C * (2 * c), ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (by simp) hc), ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (volume_bound hM0 hM1), (tendsto_add_atTop_nat 1).eventually (prof_volume hM0 hM1), h',
    hB.eventually_ge_atTop 2, hB.eventually_ge_atTop (3 * M)] with n g1 g2 g3 hB2 hB3 V hV
  have hP : unitScale n = B (n+1) := max_eq_right hB2
  have hP2 : 2 ≤ unitScale n := le_max_left _ _
  have hP0 : 0 < unitScale n := by linarith
  set P := unitScale n with hPd
  have hz : pairLaw P (sizeSet n) ≠ 0 := fun h0 => by
    change 1 ≤ C * _ * pairLaw P (sizeSet n) at g3
    rw [h0, mul_zero] at g3; exact absurd g3 (by simp)
  have p1 : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P660.ring_law hP0
  have ht := measure_ne_top (pairLaw P) (sizeSet n)
  rw [exact_eq hz ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_size n)]
  let W : Set ℕ := {p | M⁻¹ ≤ p / P ∧ p / P ≤ M + 1}
  have hW : ∀ p ∈ W, 3 ≤ p := by
    rintro p ⟨hp, -⟩
    rw [le_div_iff₀ hP0, hP] at hp
    have h6 : M⁻¹ * (3 * M) ≤ M⁻¹ * B (n+1) := mul_le_mul_of_nonneg_left hB3 hM0.le
    have h7 : M⁻¹ * (3 * M) = 3 := by field_simp
    have h8 : (3 : ℝ) ≤ p := by linarith
    exact_mod_cast h8
  have hn0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hnt : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have key := base_bound (P := P) (V := V) (W := W) h1 h2 h3 h4 h5 hF (by linarith) hV hl hW n (c / (n + 1 : ℕ))
    (fun p hp v hv => by
      rw [ENNReal.le_div_iff_mul_le (.inl hn0) (.inl hnt), mul_comm]
      exact (g1 p v (by rw [← hP]; exact hp.1) (by rw [← hP]; exact hp.2) hv).trans (le_max_left _ _))
    (fun p hp v hv τ j => (g2 τ p v j (by rw [← hP]; exact hp.1) (by rw [← hP]; exact hp.2) hv).trans
      (mul_le_mul_left (ENNReal.div_le_div_right (le_max_right _ _) _) _))
  have e2 : pairLaw P ({x | P1682.Hole M P b x ∧ P1682.obs2 as P x ∈ V} ∩ sizeSet n) ≤
      pairLaw P (base as P (sideAddress b.1 b.2) V W ∩ sizeSet n) := by
    refine measure_mono_ae ?_
    filter_upwards [P1160.free_weight P] with x hx
    rintro ⟨⟨h6, h7⟩, h8⟩
    have hb := (P659.weight_support hx).1
    exact ⟨⟨hb, hole_perimeter hM hP2 hb h6, h7⟩, h8⟩
  have e4 : (pairLaw P (sizeSet n))⁻¹ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) := by
    calc (pairLaw P (sizeSet n))⁻¹ = 1 * (pairLaw P (sizeSet n))⁻¹ := (one_mul _).symm
      _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * pairLaw P (sizeSet n) * (pairLaw P (sizeSet n))⁻¹ := mul_le_mul_left g3 _
      _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel hz ht, mul_one]
  calc _ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞) * (2 * (c / (n + 1 : ℕ)) * pairLaw P {x | P1682.obs2 as P x ∈ V}) := mul_le_mul' e4 (e2.trans key)
    _ = C * (2 * c) * (((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * pairLaw P {x | P1682.obs2 as P x ∈ V} := by
        rw [div_eq_mul_inv]; ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hn0 hnt, mul_one]

/-- The address is a root: then all readings are on the other side. -/
theorem root_bound (as : Fin N → Bool × List ℕ) (b : Bool × List ℕ) (hb : b.2 = [])
    (hab : ∀ i, ¬ (b.1 = (as i).1 ∧ b.2 <+: (as i).2)) (M : ℝ) (hM : 1 < M) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ V : Set (P1679.Vals N), MeasurableSet V →
      exactPalmLaw n (unitScale n) {x | P1682.Hole M (unitScale n) b x ∧ P1682.obs2 as (unitScale n) x ∈ V} ≤
        K * pairLaw (unitScale n) {x | P1682.obs2 as (unitScale n) x ∈ V} := by
  obtain ⟨K, hK, h⟩ := P1679.exact_bound (m := M + 1) (by linarith)
  refine ⟨K, hK, h.mono fun n hn V hV => ?_⟩
  have hP2 : 2 ≤ unitScale n := le_max_left _ _
  have hs : ∀ i, (as i).1 = !b.1 := fun i => by
    have h1 : b.1 ≠ (as i).1 := fun h => hab i ⟨h, by rw [hb]; exact List.nil_prefix⟩
    revert h1; cases b.1 <;> cases (as i).1 <;> simp
  have e : ∀ x, P1682.obs2 as (unitScale n) x = P1679.num (unitScale n) (P1679.obs (!b.1) (fun i => (as i).2) x) := by
    intro x; funext i
    unfold P1682.obs2
    rw [hs i]; rfl
  have key := hn (!b.1) N (fun i => (as i).2) (P1679.num (unitScale n) ⁻¹' V) (P1679.num_measurable _ hV)
  simp only [e]
  refine le_trans (measure_mono_ae ?_) key
  filter_upwards [P1160.exact_weight n (unitScale n)] with x hx
  rintro ⟨h1, h2⟩
  refine ⟨?_, h2⟩
  have hbit := (P659.weight_support hx).1
  obtain ⟨h3, h4⟩ := hole_perimeter hM hP2 hbit h1
  rw [hb, root_perimeter hbit] at h3 h4
  unfold P1160.Window
  rw [Bool.not_not]
  exact ⟨(inv_anti₀ (by linarith) (by linarith)).trans h3, h4⟩

theorem twoSides_of (h1 : CriticalFK.P1158.Gap1) (h2 : CriticalFK.P1158.Gap2) (h3 : CriticalFK.P1158.Gap3) (h4 : CriticalFK.P1158.Gap4)
    (h5 : CriticalFK.P1158.Gap5) (hF : StopFan) : P1682.TwoSides := by
  intro N as b hab M hM
  by_cases hb : b.2 = []
  · exact root_bound as b hb hab M hM
  · exact hole_bound h1 h2 h3 h4 h5 hF as b hb hab M hM

end CriticalFK.P1734
