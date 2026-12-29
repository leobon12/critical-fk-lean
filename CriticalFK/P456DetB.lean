import CriticalFK.P456DetA

/-! # P456. Almost surely the nested family is canonical, fills the sides, and has the values of the path -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open P143 (leftNeBot)
open S42 (Nest LChain onLine)
open MoT (lab)

variable {d s u : ℝ≥0} {x : SP} {e y : E} {b : Bool} {k : ℕ} {σ τ : List ℕ} {z w : Z}

lemma onLine_coe (x : ℝ≥0 → ℝ) (r : ℝ≥0) : onLine x r = x r := congrArg x Real.toNNReal_coe

lemma onLine_left (x : SP) {r : ℝ≥0} (h : 0 < r) : Function.leftLim (onLine x.val) (r : ℝ) = Function.leftLim x.val r := by
  refine leftLim_eq_of_tendsto ?_
  refine (x.2.tendsto_nhdsLT_leftLim r).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h1 : Tendsto Real.toNNReal (𝓝 (r : ℝ)) (𝓝 r) := by
      have := (continuous_real_toNNReal.tendsto (r : ℝ))
      rwa [Real.toNNReal_coe] at this
    exact h1.mono_left nhdsWithin_le_nhds
  · exact eventually_mem_nhdsWithin.mono fun v (hv : v < r) => by
      have := (Real.toNNReal_lt_toNNReal_iff (by exact_mod_cast h : (0 : ℝ) < r)).2 hv
      rw [Real.toNNReal_coe] at this
      exact this

lemma bodd_even {n : ℕ} : Even n ↔ n.bodd = false := by
  rw [Nat.even_iff, Nat.mod_two_of_bodd]
  cases n.bodd <;> simp

/-- All nodes are good pieces. -/
def AllGP (e : E) : Prop := ∀ σ z, Nd e σ = some z → GP z.2.2

lemma child_data (hG : AllGP e) (hw : Nd e (k :: σ) = some w) : ∃ z d, Nd e σ = some z ∧ GP z.2.2 ∧ d ∈ D z.2.2.2 ∧
    dec0 z.2.2 k = some (bd z.2.2.2 d) ∧ w = rb σ.length.bodd z.2.2.1.2 (bd z.2.2.2 d) := by
  cases hz : Nd e σ with
  | none => rw [Nd_none hz] at hw; cases hw
  | some z =>
    rw [Nd_cons hz] at hw
    obtain ⟨d, h1, h2, h3⟩ := child_bd (hG σ z hz) hw
    exact ⟨z, d, rfl, hG σ z hz, h1, h2, h3⟩

lemma Nn_some (h : Nd e σ = some z) : Nn e σ = some (prj z) := by unfold Nn; rw [h]; rfl

lemma prj_two (b : Bool) (T : ℝ) (z : Z) : (prj (rb b T z)).2 = (prj z).2 := by
  change ((rb b T z).2.1, (rb b T z).2.2.1.2) = _
  rw [rb_snd]; rfl

lemma start_cons (hz : Nd e σ = some z) (hy : GP z.2.2) (hd : d ∈ D z.2.2.2) (hk : dec0 z.2.2 k = some (bd z.2.2.2 d)) :
    (Nn e).start (k :: σ) = (Nn e).start σ + ofs σ.length.bodd z.2.2 d := by
  change (Nn e).start σ + S42.trunkBefore ((Nn e).row σ) k = _
  rw [row_some hz, tB_rw hy hd _ hk]

lemma base_cons (hz : Nd e σ = some z) (hy : GP z.2.2) (hd : d ∈ D z.2.2.2) (hk : dec0 z.2.2 k = some (bd z.2.2.2 d)) :
    (Nn e).base (k :: σ) = (Nn e).base σ + mn d z.2.2.2 := by
  have hw : Nd e (k :: σ) = some (rb σ.length.bodd z.2.2.1.2 (bd z.2.2.2 d)) := by rw [Nd_cons hz, dec, hk]; rfl
  change (if Even σ.length then (Nn e).base σ + (S42.outer ((Nn e).row σ)).toReal - S42.outerBefore ((Nn e).row σ) k
    else (Nn e).base σ + S42.outerBefore ((Nn e).row σ) k + ((Nn e (k :: σ)).map fun p => p.2.1).getD 0) = _
  rw [row_some hz, outer_rw hy, oB_rw hy hd _ hk, Nn_some hw, ENNReal.toReal_ofReal hy.ge.pa.le]
  cases hb : σ.length.bodd
  · rw [ite_eq_left (bodd_even.2 hb), ite_eq_right Bool.false_ne_true]; ring
  · rw [ite_eq_right (fun h => by rw [bodd_even.1 h] at hb; cases hb), ite_eq_left rfl, Option.map_some, Option.getD_some, prj_two]
    change _ + z.2.2.2.val d + (mn d z.2.2.2 - z.2.2.2.val d) = _
    ring

/-- **The path along every bead.** -/
lemma node (hG : AllGP e) : ∀ τ z, Nd e τ = some z → ∃ s : ℝ≥0, (s : ℝ) = (Nn e).start τ ∧ Inv e.2 τ.length.bodd z.2.2 s ((Nn e).base τ) := by
  intro τ
  induction τ with
  | nil =>
    intro z hz
    cases hz
    exact ⟨0, NNReal.coe_zero, Inv.root e.2 e.1⟩
  | cons k σ ih =>
    intro w hw
    obtain ⟨z, d, hz, hy, hd, hk, rfl⟩ := child_data hG hw
    obtain ⟨s, hs, hI⟩ := ih z hz
    refine ⟨s + ofs σ.length.bodd z.2.2 d, ?_, ?_⟩
    · rw [start_cons hz hy hd hk, ← hs, NNReal.coe_add]
    · rw [base_cons hz hy hd hk, rb_snd, List.length_cons, Nat.bodd_succ]
      exact hI.child hy.ge hd

lemma det_canonical (hG : AllGP e) : S42.Canonical (Nn e) := by
  refine ⟨⟨e.1, rfl⟩, fun σ k p hp => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨z, d, hz, hy, hd, hk, rfl⟩ := child_data hG hw
  refine ⟨?_, fun j hj => ?_⟩
  · rw [row_some hz, tB_rw hy hd _ hk, ofs_coe hy.ge hd]; rfl
  · obtain ⟨w', h1, h2⟩ := can_lt (ok_R0 hy.ge hy.dis) hj hk
    refine ⟨prj (rb σ.length.bodd z.2.2.1.2 w'), ?_, ?_⟩
    · refine Nn_some ?_
      rw [Nd_cons hz]
      unfold dec dec0; rw [h1]; rfl
    · rw [prj_two, prj_two]; exact h2

lemma det_fills (hG : AllGP e) : S42.Fills (Nn e) where
  closed σ k h := by
    have : Nd e σ = none := Option.map_eq_none_iff.1 h
    unfold Nn; rw [Nd_none this]; rfl
  pos σ p hp := by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hp
    cases σ with
    | nil =>
      cases hw
      have := (hG [] _ rfl).ge
      exact ⟨this.pa, this.pT⟩
    | cons k σ =>
      obtain ⟨z, d, hz, hy, hd, hk, rfl⟩ := child_data hG hw
      rw [prj_two]
      exact ⟨exc_l_pos hd, hy.ge.exc_t_pos hd⟩
  trunk σ p hp := by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hp
    rw [row_some hw, trunk_rw (hG σ w hw)]; rfl
  outer σ p hp := by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hp
    rw [row_some hw, outer_rw (hG σ w hw)]; exact ENNReal.ofReal_lt_top
  labels σ j k hj hk h := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hk
    have e1 : lab ((Nn e).row σ) j = p.1 := by change ((Nn e (j :: σ)).map Prod.fst).getD 0 = _; rw [hp]; rfl
    have e2 : lab ((Nn e).row σ) k = q.1 := by change ((Nn e (k :: σ)).map Prod.fst).getD 0 = _; rw [hq]; rfl
    rw [e1, e2] at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.1 hq
    obtain ⟨z, d, hz, hy, hd, hk, rfl⟩ := child_data hG hw
    obtain ⟨z', d', hz', hy', hd', hk', rfl⟩ := child_data hG hw'
    rw [hz] at hz'; cases hz'
    have := label_inj hy hd hd' _ h
    subst this
    exact can_inj (ok_R0 hy.ge hy.dis) hk hk' rfl

lemma det_above (hG : AllGP e) : S42.Above (Nn e) (onLine e.2.val) := by
  intro k σ p hp u hu
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨s, hs, hI⟩ := node hG _ w hw
  have hy := hG _ w hw
  rw [← hs] at hu
  have h0 : 0 ≤ u := (NNReal.coe_nonneg s).trans hu.1
  have h1 : s ≤ u.toNNReal := (Real.le_toNNReal_iff_coe_le h0).2 hu.1
  have h2 : u.toNNReal - s < w.2.2.1.2.toNNReal := by
    rw [Real.lt_toNNReal_iff_coe_lt, NNReal.coe_sub h1, Real.coe_toNNReal _ h0]
    have : u < s + w.2.2.1.2 := hu.2
    linarith
  have h3 := hI.above hy.ge h2
  rwa [add_tsub_cancel_of_le h1] at h3

lemma ofs_add (hy : GE y) (hd : d ∈ D y.2) (b : Bool) : ((ofs b y d : ℝ≥0) : ℝ) + (exc d y.2).2.1.2 =
    ((if b then y.1.2.toNNReal - gm d y.2 else d : ℝ≥0) : ℝ) := by
  have h1 := hy.D_lt' hd
  have h2 := (hy.at hd).lt.trans h1
  rw [hy.exc_T hd]
  cases b
  · change (gm d y.2 : ℝ) + (d - gm d y.2) = d; ring
  · change ((y.1.2.toNNReal - d : ℝ≥0) : ℝ) + _ = ((y.1.2.toNNReal - gm d y.2 : ℝ≥0) : ℝ)
    rw [NNReal.coe_sub h1.le, NNReal.coe_sub h2.le]; ring

lemma det_traces (hG : AllGP e) : S42.Traces (Nn e) (onLine e.2.val) := by
  intro k σ v l t hp
  obtain ⟨w, hw, hwp⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨z, d, hz, hy, hd, hk, rfl⟩ := child_data hG hw
  obtain ⟨s, hs, hI⟩ := node hG _ z hz
  have hlt : (l, t) = ((exc d z.2.2.2).1, (exc d z.2.2.2).2.1.2) := by
    have := congrArg Prod.snd hwp
    rw [prj_two] at this; exact this.symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlt
  have hm : (S42.outer ((Nn e).row (k :: σ))).toReal = Function.leftLim z.2.2.2.val d - mn d z.2.2.2 := by
    have hy' := hG _ _ hw
    rw [row_some hw, outer_rw hy', ENNReal.toReal_ofReal hy'.ge.pa.le, rb_snd]
    exact hy.ge.exc_a hd
  have hl : (exc d z.2.2.2).1 = mn d z.2.2.2 - z.2.2.2.val d := rfl
  have h1 := hy.ge.D_lt' hd
  have h2 := (hy.ge.at hd).lt.trans h1
  dsimp only
  have e1 : (Nn e).start (k :: σ) = ((s + ofs σ.length.bodd z.2.2 d : ℝ≥0) : ℝ) := by rw [start_cons hz hy hd hk, ← hs, NNReal.coe_add]
  have e2 : (Nn e).start (k :: σ) + (exc d z.2.2.2).2.1.2 = ((s + if σ.length.bodd then z.2.2.1.2.toNNReal - gm d z.2.2.2 else d : ℝ≥0) : ℝ) := by
    rw [start_cons hz hy hd hk, ← hs, NNReal.coe_add, ← ofs_add hy.ge hd]; ring
  rw [e2, e1, base_cons hz hy hd hk, hm, hl]
  cases hb : σ.length.bodd
  · rw [hb] at hI
    obtain ⟨a1, a2, a3⟩ := hI.ends_f hy.ge hd
    rw [ite_eq_left (bodd_even.2 hb), ite_eq_right Bool.false_ne_true, onLine_coe, onLine_coe, onLine_left _ (hd.1.trans_le le_add_self)]
    refine ⟨a1, a2.trans (by ring), a3.trans (by ring)⟩
  · rw [hb] at hI
    obtain ⟨a1, a2, a3⟩ := hI.ends_b hy.ge hd
    have h3 : 0 < s + ofs true z.2.2 d := (tsub_pos_of_lt h1).trans_le le_add_self
    rw [ite_eq_right (fun h => by rw [bodd_even.1 h] at hb; cases hb), ite_eq_left rfl, onLine_coe, onLine_coe, onLine_left _ h3]
    refine ⟨a1.trans (by ring), a2.trans (by ring), a3⟩

/-- **All facts for one path.** -/
theorem det (hG : AllGP e) : S42.Canonical (Nn e) ∧ S42.Fills (Nn e) ∧ S42.Traces (Nn e) (onLine e.2.val) ∧ S42.Above (Nn e) (onLine e.2.val) :=
  ⟨det_canonical hG, det_fills hG, det_traces hG, det_above hG⟩

end CriticalFK.P456
