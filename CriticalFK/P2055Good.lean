import CriticalFK.P2055Tour
import CriticalFK.P1552Pass

/-! P2055, part 10: **`P1552.Good` of the moved exploration**: births, coverings, level. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2055
open CriticalFK.I01
open S11
open K13 (Slice Data Visit Met caller quantum branchOf rim source target)
open P701 (affineSphere)
open P1622 (Explored)
open P1552 (Tour Visits life track side jump piece Visited Agree Covers sideIx Births Coverings Good)

variable {z a : ℂ} {t : ℝ} {ha : a ≠ 0} {D : Data} {r : Explored} {A : Visits}

theorem fwd_inj (h : Able z a D) {n m : ℕ} (hn : Met D.1 n) (hm : Met D.1 m) (e : fwd t z ha D n = fwd t z ha D m) : n = m := by
  have M := fwd_mate (t := t) (ha := ha) h hn
  rw [e] at M
  exact mate_inj ha (σ' := (data t z ha D).1) h.ground.fields (centre ha h.ground) M.twin (fwd_mate (t := t) (ha := ha) h hm).twin

theorem trunk_seen (ht : 0 < t) (ha : a ≠ 0) {v : SurfaceInput} (hd : Function.Injective v.2.1.1.1.2) (b : S12.Address) (s u : ℝ≥0) :
    P598.trunk .marks (P1996.seenBy t z a v) b s u = affineSphere z a ⁻¹' P598.trunk .marks v b (t.toNNReal * s) (t.toNNReal * u) := by
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have e (ε : ℝ) : {i | ∃ k τ c, P598.BornAt (P1996.seenBy t z a v) b i k τ ∧ s < τ ∧ τ < u ∧ P598.nodeAt (P1996.seenBy t z a v) (P598.kid b i) = some c ∧ P598.perimOf c < ε} =
      {i | ∃ k τ c, P598.BornAt v b i k τ ∧ t.toNNReal * s < τ ∧ τ < t.toNNReal * u ∧ P598.nodeAt v (P598.kid b i) = some c ∧ P598.perimOf c < t * ε} := by
    ext i
    constructor
    · rintro ⟨k, τ, c, h1, h2, h3, h4, h5⟩
      rw [P1996.node_unit] at h4
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h4
      rw [P1996.perim_unit ht, inv_mul_lt_iff₀ ht] at h5
      exact ⟨k, t.toNNReal * τ, p, (P1996.born_seen ht _ _ _ _).1 h1, (mul_lt_mul_iff_right₀ hT).2 h2, (mul_lt_mul_iff_right₀ hT).2 h3, hp, h5⟩
    · rintro ⟨k, τ, c, h1, h2, h3, h4, h5⟩
      rw [← P1996.time_back ht τ] at h1 h2 h3
      refine ⟨k, t.toNNReal⁻¹ * τ, convertNode t c, (P1996.born_seen ht _ _ _ _).2 h1, (mul_lt_mul_iff_right₀ hT).1 h2, (mul_lt_mul_iff_right₀ hT).1 h3, ?_, ?_⟩
      · rw [P1996.node_unit]; exact congrArg (Option.map (convertNode t)) h4
      · rw [P1996.perim_unit ht, inv_mul_lt_iff₀ ht]; exact h5
  unfold P598.trunk
  simp only [preimage_iInter]
  have k (ε : ℝ) := P1996.closure_seen (t := t) (z := z) ha hd {i | ∃ k τ c, P598.BornAt v b i k τ ∧ t.toNNReal * s < τ ∧ τ < t.toNNReal * u ∧ P598.nodeAt v (P598.kid b i) = some c ∧ P598.perimOf c < t * ε} b
  ext x
  simp only [mem_iInter, e, k]
  constructor
  · intro h ε hε
    have := h (t⁻¹ * ε) (mul_pos (inv_pos.2 ht) hε)
    rwa [mul_inv_cancel_left₀ ht.ne'] at this
  · exact fun h ε hε => h (t * ε) (mul_pos ht hε)

/-- **Births.** -/
theorem births_seen (ht : 0 < t) (h : Able z a r.2) (hd : Function.Injective r.1.1.2.1.1.1.2) (hA : Tour r A) (hB : Births r A) : Births (moved t z ha r) (seen t z ha r.2 A) := by
  have hb := rate_pos t
  have hm := P2038.tour_met hA.1
  have M := fun b => fwd_mate (t := t) (ha := ha) h (hm b)
  have R := fun b => h.runs _ (hm b)
  have node (b : S12.Address) : P598.nodeAt (moved t z ha r).1.1 b = (P598.nodeAt r.1.1 b).map (convertNode t) := P1996.node_unit t (P1998.reframe z a r.1.1) b
  have js (b : S12.Address) (s : S07.Side) (u : ℝ≥0) := jump_mate (D' := (moved t z ha r).2) (M b) (R b) (A b).goal s u
  refine ⟨fun b p hp => ?_, fun b i k τ => ?_, fun b u s hu => ?_, fun b i u s hu => ?_, fun b i u s hu => ?_, fun b s u hsu hu => ?_⟩
  · rw [node] at hp
    obtain ⟨p, h1, rfl⟩ := Option.map_eq_some_iff.1 hp
    refine (hB.source b p h1).trans (not_congr ?_)
    show _ ↔ rate t * (A b).start = 0
    rw [mul_eq_zero, or_iff_right hb.ne']
  · refine (P1996.born_seen ht _ _ _ _).trans ((hB.born b i k _).trans ?_)
    have e : (seen t z ha r.2 A b).start + τ = rate t * ((A b).start + t.toNNReal * τ) := by rw [mul_add, rate_mul ht]; rfl
    rw [e]
    exact (cut_shr (f := fwd t z ha r.2) (M b) (R b) i _ _).symm
  · obtain ⟨u, rfl⟩ := exists_rate t u
    obtain ⟨i, hi⟩ := hB.all b u s ((later_shr (f := fwd t z ha r.2) (M b) (R b) u s).1 hu)
    exact ⟨i, (cut_shr (f := fwd t z ha r.2) (M b) (R b) i u s).2 hi⟩
  · obtain ⟨u, rfl⟩ := exists_rate t u
    have h1 := hB.core b i u s ((cut_shr (f := fwd t z ha r.2) (M b) (R b) i u s).1 hu)
    refine (P1996.core_seen ha hd _).trans ?_
    rw [h1, pre_closure ha]
    exact congrArg closure (piece_mate (D' := (moved t z ha r).2) (M b) (R b) (A b).goal s u).symm
  · obtain ⟨u, rfl⟩ := exists_rate t u
    have h1 := hB.sign b i u s ((cut_shr (f := fwd t z ha r.2) (M b) (R b) i u s).1 hu)
    rw [node, Option.map_map]
    refine Eq.trans h1 ?_
    show _ = some (if 0 < jump (moved t z ha r).2 (fwd t z ha r.2 (A b).caller) (A b).goal s (rate t * u) then _ else _)
    rw [js]
    simp only [mul_pos_iff_of_pos_left (NNReal.coe_pos.2 hb)]
  · have e (x : ℝ≥0) : (seen t z ha r.2 A b).start + x = rate t * ((A b).start + t.toNNReal * x) := by rw [mul_add, rate_mul ht]; rfl
    have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
    rw [e] at hu
    have h1 := hB.trunk b (t.toNNReal * s) (t.toNNReal * u) ((mul_lt_mul_iff_right₀ hT).2 hsu) ((lt_life (D' := (moved t z ha r).2) (M b) (R b) _ _).1 hu)
    refine (trunk_seen ht ha hd b s u).trans ?_
    rw [h1, e, e]
    have i1 : Icc (rate t * ((A b).start + t.toNNReal * s)) (rate t * ((A b).start + t.toNNReal * u)) = (fun x => rate t * x) '' Icc ((A b).start + t.toNNReal * s) ((A b).start + t.toNNReal * u) :=
      ((P230.mulIso (rate t) hb).image_Icc _ _).symm
    rw [i1, image_image]
    exact (pre_image ha (fun x => track_mate (D' := (moved t z ha r).2) (M b) (R b) (A b).goal x) _).symm

/-- One address follows the branch before and after. -/
theorem covers_seen (h : Able z a D) (hm : ∀ b, Met D.1 (A b).caller) {n : ℕ} (hn : Met D.1 n) (j : ℕ) (u : ℝ≥0) (b : S12.Address) :
    Covers (data t z ha D) (seen t z ha D A) (fwd t z ha D n) j (rate t * u) b ↔ Covers D A n j u b := by
  have hb := rate_pos t
  have M := fwd_mate (t := t) (ha := ha) h hn
  have R := h.runs _ hn
  refine and_congr ⟨fun e => fwd_inj h (hm b) hn e, fun e => congrArg (fwd t z ha D) e⟩ (and_congr (mul_le_mul_iff_right₀ hb) ?_)
  constructor
  · rintro ⟨x, h1, h2, h3, h4⟩
    obtain ⟨x, rfl⟩ := exists_rate t x
    exact ⟨x, (mul_lt_mul_iff_right₀ hb).1 h1, (lt_life M R _ _).1 h2, (lt_life M R _ _).1 h3, (agree_mate M R _ _ _).1 h4⟩
  · rintro ⟨x, h1, h2, h3, h4⟩
    exact ⟨rate t * x, (mul_lt_mul_iff_right₀ hb).2 h1, (lt_life M R _ _).2 h2, (lt_life M R _ _).2 h3, (agree_mate M R _ _ _).2 h4⟩

theorem visited_seen {n' : ℕ} (hn : Visited (seen t z ha D A) n') : ∃ n, Visited A n ∧ n' = fwd t z ha D n := by
  obtain ⟨b, rfl⟩ := hn; exact ⟨_, ⟨b, rfl⟩, rfl⟩

/-- **Coverings.** -/
theorem coverings_seen (h : Able z a r.2) (hA : Tour r A) (hC : Coverings r A) : Coverings (moved t z ha r) (seen t z ha r.2 A) := by
  have hm := P2038.tour_met hA.1
  constructor
  · intro n' hn j u hu
    obtain ⟨n, ⟨b, rfl⟩, rfl⟩ := visited_seen hn
    obtain ⟨u, rfl⟩ := exists_rate t u
    obtain ⟨c, hc⟩ := hC.covered _ ⟨b, rfl⟩ j u ((lt_life (D' := (moved t z ha r).2) (fwd_mate h (hm b)) (h.runs _ (hm b)) j u).1 hu)
    exact ⟨c, (covers_seen h hm (hm b) j u c).2 hc⟩
  · intro n' j u b c hb hc
    obtain ⟨n, ⟨x, rfl⟩, rfl⟩ := visited_seen (A := A) ⟨b, hb.1⟩
    obtain ⟨u, rfl⟩ := exists_rate t u
    exact hC.unique _ j u b c ((covers_seen h hm (hm x) j u b).1 hb) ((covers_seen h hm (hm x) j u c).1 hc)

/-- **All of `P1552.Good`.** -/
theorem good_seen (ht : 0 < t) (h : Able z a r.2) (hL : ∀ n, Met r.2.1 n → Lines r.2 n) (hd : Function.Injective r.1.1.2.1.1.1.2) (hG : Good r A) : Good (moved t z ha r) (seen t z ha r.2 A) := by
  have hT := tour_seen (ha := ha) ht h hd hG.tour
  refine ⟨hT, births_seen ht h hd hG.tour hG.births, coverings_seen h hG.tour hG.coverings, P2038.level_of (fun n' hn => ?_) hT.1⟩
  obtain ⟨n, M⟩ := mate_back' (t := t) ha h hn
  exact level_mate (D' := (moved t z ha r).2) M (h.runs n M.twin.met) (h.sharp.charts n M.twin.met).2.1 (hL n M.twin.met)

end CriticalFK.P2055
#print axioms CriticalFK.P2055.good_seen
