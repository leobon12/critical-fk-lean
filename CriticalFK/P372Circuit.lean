import CriticalFK.P372Ring
import CriticalFK.P372Paths
import CriticalFK.P372Walks
import CriticalFK.P372Prob

/-! P372. Eight reference curves of finite length around the band, and the winding circuit
which their followers make. Nothing is asked of the followers but one tube each. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P372
open S17

/-- Logarithmic radii `a < a' < b' < b` of the band. -/
structure Radii where
  a : ℝ
  a' : ℝ
  b' : ℝ
  b : ℝ
  h1 : a < a'
  h2 : a' < b'
  h3 : b' < b

/-- Tube and end regions of the piece `i`: even pieces cross the radii, odd ones the angles. -/
def tube (z : ℂ) (q : Radii) (i : ℕ) : Set ℂ :=
  if i % 2 = 0 then box z (i / 2) (-(1 / 10)) (1 / 10) q.a q.b
  else box z (i / 2) (-(3 / 10)) (19 / 10) q.a' q.b'

def port₀ (z : ℂ) (q : Radii) (i : ℕ) : Set ℂ :=
  if i % 2 = 0 then box z (i / 2) (-(1 / 10)) (1 / 10) q.a q.a'
  else box z (i / 2) (-(3 / 10)) (-(1 / 10)) q.a' q.b'

def port₁ (z : ℂ) (q : Radii) (i : ℕ) : Set ℂ :=
  if i % 2 = 0 then box z (i / 2) (-(1 / 10)) (1 / 10) q.b' q.b
  else box z (i / 2) (17 / 10) (19 / 10) q.a' q.b'

theorem box_nonempty (z : ℂ) (k : ℕ) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    (box z k x₁ x₂ y₁ y₂).Nonempty :=
  ⟨_, ⟨(y₁ + y₂) / 2, (x₁ + x₂) / 2⟩, ⟨⟨by simp only; linarith, by simp only; linarith⟩,
    ⟨by simp only; linarith, by simp only; linarith⟩⟩, rfl⟩

theorem tube_facts (z : ℂ) (q : Radii) (i : ℕ) :
    IsOpen (tube z q i) ∧ IsOpen (port₀ z q i) ∧ IsOpen (port₁ z q i) ∧
      IsPreconnected (tube z q i) ∧ port₀ z q i ⊆ tube z q i ∧ port₁ z q i ⊆ tube z q i ∧
      (port₀ z q i).Nonempty ∧ (port₁ z q i).Nonempty ∧ Disjoint (port₀ z q i) (port₁ z q i) ∧
      ∀ w ∈ tube z q i, Real.exp q.a < dist w z ∧ dist w z < Real.exp q.b := by
  have := q.h1; have := q.h2; have := q.h3
  unfold tube port₀ port₁
  split_ifs with h
  · refine ⟨isOpen_box _ _ _ _ _ _, isOpen_box _ _ _ _ _ _, isOpen_box _ _ _ _ _ _,
      isPreconnected_box _ _ _ _ _ _,
      box_mono le_rfl le_rfl le_rfl (by linarith), box_mono le_rfl le_rfl (by linarith) le_rfl,
      box_nonempty _ _ (by norm_num) q.h1, box_nonempty _ _ (by norm_num) q.h3, ?_,
      fun w hw => box_dist hw⟩
    refine disjoint_left.2 fun w h1 h2 => ?_
    linarith [(box_dist h1).2, (box_dist h2).1, Real.exp_lt_exp.2 q.h2]
  · refine ⟨isOpen_box _ _ _ _ _ _, isOpen_box _ _ _ _ _ _, isOpen_box _ _ _ _ _ _,
      isPreconnected_box _ _ _ _ _ _,
      box_mono le_rfl (by norm_num) le_rfl le_rfl, box_mono (by norm_num) le_rfl le_rfl le_rfl,
      box_nonempty _ _ (by norm_num) q.h2, box_nonempty _ _ (by norm_num) q.h2, ?_,
      fun w hw => box_dist (box_mono le_rfl le_rfl q.h1.le q.h3.le hw)⟩
    refine disjoint_left.2 fun w h1 h2 => ?_
    linarith [(box_coord (by norm_num) (by norm_num) h1).1.1.2,
      (box_coord (by norm_num) (by norm_num) h2).1.1.1]

/-- The instruction of the piece `i`. -/
def piece (O : Window) (z : ℂ) (q : Radii) (i : ℕ) : PortInstruction O :=
  oneTube (Subtype.val ⁻¹' port₀ z q i) (Subtype.val ⁻¹' port₁ z q i) (Subtype.val ⁻¹' tube z q i)

/-- Reference curves for all pieces, with twice their total length at most `M`. -/
def RefBound {O : Window} (z : ℂ) (q : Radii) (d : P02.Distance O) (M : ℝ) : Prop :=
  ∃ γ : ℕ → C(unitInterval, O), (∀ i < 8, StrictlyFollows (piece O z q i) (γ i)) ∧
    2 * ∑ i ∈ Finset.range 8, P02.curveLength d (γ i) ≤ ENNReal.ofReal M

theorem RefBound.mono {O : Window} {z : ℂ} {q : Radii} {d : P02.Distance O} {M N : ℝ}
    (h : RefBound z q d M) (hMN : M ≤ N) : RefBound z q d N :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.trans (ENNReal.ofReal_le_ofReal hMN)⟩

theorem exists_refBound {O : Window} {z : ℂ} {q : Radii} {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d)
    (hO : ∀ w, Real.exp q.a < dist w z → dist w z < Real.exp q.b → w ∈ (O : Set ℂ)) :
    ∃ n : ℕ, RefBound z q d n := by
  have h : ∀ i, ∃ γ : C(unitInterval, O), StrictlyFollows (piece O z q i) γ ∧
      P02.curveLength d γ < ∞ := by
    intro i
    obtain ⟨o, o0, o1, c, s0, s1, ⟨x, hx⟩, ⟨y, hy⟩, -, hr⟩ := tube_facts z q i
    have hsub : tube z q i ⊆ (O : Set ℂ) := fun w hw => hO w (hr w hw).1 (hr w hw).2
    have hc : IsPreconnected (Subtype.val ⁻¹' tube z q i : Set O) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      have he : (fun x : O => x.1) '' (Subtype.val ⁻¹' tube z q i : Set O) = tube z q i := by
        ext w
        exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hw => ⟨⟨w, hsub hw⟩, hw, rfl⟩⟩
      exact (congrArg IsPreconnected he).mpr c
    obtain ⟨p, h0, h1, hp, hl⟩ := exists_finite_curve hd (o.preimage continuous_subtype_val) hc
      (x := ⟨x, hsub (s0 hx)⟩) (y := ⟨y, hsub (s1 hy)⟩) (s0 hx) (s1 hy)
    exact ⟨p, strictlyFollows_oneTube (o0.preimage continuous_subtype_val)
      (o1.preimage continuous_subtype_val) (o.preimage continuous_subtype_val)
      (by rw [h0]; exact hx) (by rw [h1]; exact hy) hp, hl⟩
  choose γ hγ hl using h
  have hfin : 2 * ∑ i ∈ Finset.range 8, P02.curveLength d (γ i) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.2 fun i _ => (hl i).ne)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfin
  exact ⟨n, γ, fun i _ => hγ i, by rw [ENNReal.ofReal_natCast]; exact hn.le⟩

variable {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W}

/-- The drawing in the plane. -/
def plane (γ : C(unitInterval, O)) : C(unitInterval, ℂ) :=
  ⟨fun t => (γ t).1, continuous_subtype_val.comp γ.continuous⟩

/-- Followers of all pieces make a winding circuit of at most twice their total cost. -/
theorem circuit_of_followers (hE : Splicing E) {ω : Ω} {j : ℕ} {g : S15.ShellGeometry}
    {s : S15.Shell} {q : Radii} (ha : Real.exp q.a = g.inner * s.radius)
    (hb : Real.exp q.b = g.outer * s.radius) {v : ℕ → W j}
    (hv : ∀ i < 8, E.available ω j (v i))
    (hf : ∀ i < 8, Follows (piece O s.center q i) (E.draw ω j (v i))) :
    ∃ w : W j, E.available ω j w ∧ Winds g s (E.draw ω j w) ∧
      E.edges ω j w = 2 * ∑ i ∈ Finset.range 8, E.edges ω j (v i) := by
  let V : ℕ → C(unitInterval, ℂ) := fun k => plane (E.draw ω j (v (2 * k)))
  let U : ℕ → C(unitInterval, ℂ) := fun k => plane (E.draw ω j (v (2 * k + 1)))
  have hV : ∀ k < 4, Radial s.center q.a q.a' q.b' q.b k (V k) := fun k hk => by
    obtain ⟨h0, h1, h2⟩ := follows_oneTube (hf (2 * k) (by omega))
    simp only [mem_preimage, port₀, port₁, tube, Nat.mul_mod_right, ite_true,
      Nat.mul_div_cancel_left k two_pos] at h0 h1 h2
    exact ⟨h2, h0, h1⟩
  have hU : ∀ k < 4, Angular s.center q.a' q.b' k (U k) := fun k hk => by
    obtain ⟨h0, h1, h2⟩ := follows_oneTube (hf (2 * k + 1) (by omega))
    have e1 : (2 * k + 1) % 2 = 1 := by omega
    have e2 : (2 * k + 1) / 2 = k := by omega
    simp only [mem_preimage, port₀, port₁, tube, e1, e2, one_ne_zero, ite_false] at h0 h1 h2
    exact ⟨h2, h0, h1⟩
  have hmeet : ∀ i < 7, ∃ k ≤ i,
      (range (E.draw ω j (v k)) ∩ range (E.draw ω j (v (i + 1)))).Nonempty := by
    intro i hi
    refine ⟨i, le_rfl, ?_⟩
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · obtain ⟨a, b, h⟩ := meet_same (hU k (by omega)) (hV k (by omega))
      exact ⟨_, ⟨b, rfl⟩, ⟨a, Subtype.ext h⟩⟩
    · obtain ⟨a, b, h⟩ := meet_next (hU k (by omega)) (hV (k + 1) (by omega))
      exact ⟨_, ⟨a, rfl⟩, ⟨b, Subtype.ext h.symm⟩⟩
  obtain ⟨w, hw, hcl, hn, hr⟩ := closed_tour hE 7 v (fun i hi => hv i (by omega)) hmeet
  refine ⟨w, hw, ⟨hcl, ha ▸ Real.exp_pos _, ?_, fun t => ?_, fun p h0 h1 => ?_⟩, hn⟩
  · rw [← ha, ← hb]; exact Real.exp_lt_exp.2 ((q.h1.trans q.h2).trans q.h3)
  · have : E.draw ω j w t ∈ range (E.draw ω j w) := ⟨t, rfl⟩
    rw [hr] at this
    obtain ⟨i, hi, u, hu⟩ := mem_iUnion₂.1 this
    have := (follows_oneTube (hf i (Finset.mem_range.1 hi))).2.2 u
    rw [← ha, ← hb, ← hu]
    exact (tube_facts s.center q i).2.2.2.2.2.2.2.2.2 _ this
  · obtain ⟨u, t, k, hk, h⟩ := ring_separates q.h1.le q.h3.le hU hV p (by rwa [ha]) (by rwa [hb])
    have : ∃ i ∈ Finset.range 8, p u ∈ Subtype.val '' range (E.draw ω j (v i)) := by
      rcases h with h | h
      · exact ⟨2 * k + 1, Finset.mem_range.2 (by omega), _, ⟨t, rfl⟩, h.symm⟩
      · exact ⟨2 * k, Finset.mem_range.2 (by omega), _, ⟨t, rfl⟩, h.symm⟩
    obtain ⟨i, hi, x, hx, hxu⟩ := this
    have hx' : x ∈ range (E.draw ω j w) := by rw [hr]; exact mem_iUnion₂.2 ⟨i, hi, hx⟩
    obtain ⟨t', ht'⟩ := hx'
    exact ⟨u, t', by rw [ht', hxu]⟩

/-- The upper retest on one outcome. -/
theorem winding_eventually (hpos : E.PositiveUnits) (hE : Splicing E) {ω : Ω}
    {g : S15.ShellGeometry} {s : S15.Shell} {q : Radii}
    (ha : Real.exp q.a = g.inner * s.radius) (hb : Real.exp q.b = g.outer * s.radius)
    {d : P02.Distance O} {M : ℝ} (hM : 0 ≤ M) (hR : RefBound s.center q d M) {C : ℝ≥0}
    (hU : UpperAt E d C ω) {t : ℝ} (ht : (C : ℝ) * M < t) :
    ∀ᶠ j in atTop, normalizedWinding E g s j ω ≤ ENNReal.ofReal t := by
  obtain ⟨γ, hγ, hl⟩ := hR
  let ε : ℝ≥0 := ⟨(t - C * M) / 16, by linarith⟩
  have hε : 0 < ε := by change (0 : ℝ) < (t - C * M) / 16; linarith
  have hlen : ∀ i ∈ Finset.range 8, P02.curveLength d (γ i) < ∞ := by
    intro i hi
    have h2 := hl.trans_lt ENNReal.ofReal_lt_top
    have : ∑ i ∈ Finset.range 8, P02.curveLength d (γ i) < ∞ :=
      lt_top_iff_ne_top.2 fun h => by rw [h] at h2; simp at h2
    exact (Finset.single_le_sum (fun _ _ => zero_le) hi).trans_lt this
  have hev : ∀ᶠ j in atTop, ∀ i ∈ Finset.range 8, ∃ w : W j, E.available ω j w ∧
      Follows (piece O s.center q i) (E.draw ω j w) ∧
      E.cost ω j w ≤ (C : ℝ≥0∞) * P02.curveLength d (γ i) + ε := by
    refine (Finset.eventually_all _).2 fun i hi => ?_
    have hs := hγ i (Finset.mem_range.1 hi)
    refine hU (γ i) ⟨0, 1, fun h => ?_⟩ (hlen i hi) _ hs ε hε
    obtain ⟨-, r, hr, t, -, h0, h1, hp, -⟩ := hs
    have h2 : γ i 0 ∈ (Subtype.val ⁻¹' port₀ s.center q i : Set O) := by
      have := hp 0; rw [h0] at this; exact this (Metric.mem_closedBall_self hr.le)
    have h3 : γ i 1 ∈ (Subtype.val ⁻¹' port₁ s.center q i : Set O) := by
      have := hp (Fin.last _); rw [h1] at this; exact this (Metric.mem_closedBall_self hr.le)
    rw [h] at h2
    exact disjoint_left.1 (tube_facts s.center q i).2.2.2.2.2.2.2.2.1 h2 h3
  filter_upwards [hev] with j hj
  have : Nonempty (W j) := ⟨(hj 0 (by simp)).choose⟩
  choose! v hv hf hc using hj
  obtain ⟨w, hw, hW, hn⟩ := circuit_of_followers hE ha hb
    (fun i hi => hv i (Finset.mem_range.2 hi)) (fun i hi => hf i (Finset.mem_range.2 hi))
  have h1 : normalizedWinding E g s j ω ≤ E.cost ω j w := by
    rw [cost_eq hpos, normalizedWinding]
    exact ENNReal.div_le_div_right (iInf_le_of_le w (iInf_le_of_le hw (iInf_le_of_le hW le_rfl))) _
  have h2 : E.cost ω j w = 2 * ∑ i ∈ Finset.range 8, E.cost ω j (v i) := by
    simp only [cost_eq hpos, div_eq_mul_inv]
    rw [hn, ← Finset.sum_mul, ← mul_assoc]
    push_cast
    rfl
  have h3 : (2 : ℝ≥0∞) * ∑ i ∈ Finset.range 8, E.cost ω j (v i) ≤
      C * (2 * ∑ i ∈ Finset.range 8, P02.curveLength d (γ i)) + 16 * ε := by
    refine (mul_le_mul_right (Finset.sum_le_sum hc) 2).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    ring
  refine h1.trans (h2.trans_le (h3.trans ?_))
  refine (add_le_add (mul_le_mul_right hl _) le_rfl).trans_eq ?_
  have e1 : (16 : ℝ≥0∞) * ε = ENNReal.ofReal (t - C * M) := by
    rw [← ENNReal.ofReal_coe_nnreal, show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    change (16 : ℝ) * ((t - C * M) / 16) = _
    ring
  rw [e1, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg C.coe_nonneg hM) (by linarith)]
  congr 1
  ring

end CriticalFK.P372
