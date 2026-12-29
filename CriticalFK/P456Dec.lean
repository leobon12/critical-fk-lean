import CriticalFK.P456PoiB

/-! # P456. The canonical list of the beads of a piece -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456

variable {e : E} {d : ℝ≥0} {b : Bool}

/-- The size: the trunk length. -/
def sz (z : Z) : ℝ := z.2.2.1.2
lemma meas_sz : Measurable sz := by unfold sz; fun_prop

/-- The beads numbered by decreasing trunk length; the label is the start. -/
def dec0 (e : E) : ℕ → Option Z := can sz (R0 e)
/-- The label for the order of reading `b`. -/
def rb (b : Bool) (T : ℝ) (z : Z) : Z := if b then (T - z.1 - sz z, z.2) else z
def dec (b : Bool) (e : E) : ℕ → Option Z := fun k => (dec0 e k).map (rb b e.1.2)

lemma rb_snd (b : Bool) (T : ℝ) (z : Z) : (rb b T z).2 = z.2 := by cases b <;> simp [rb]
lemma prj_rb (b : Bool) (T : ℝ) (z : Z) : prj (rb b T z) = lb b T (prj z) := by cases b <;> rfl
lemma meas_rb (b : Bool) : Measurable fun p : ℝ × Z => rb b p.1 p.2 := by
  cases b
  · simp only [rb, Bool.false_eq_true, if_false]; fun_prop
  · simp only [rb, if_true]
    exact ((by fun_prop : Measurable fun p : ℝ × Z => p.1 - p.2.1).sub (meas_sz.comp measurable_snd)).prodMk (by fun_prop)
lemma meas_dec0 : Measurable dec0 := (measurable_can meas_sz).comp meas_R0
lemma meas_dec (b : Bool) : Measurable (dec b) := measurable_pi_iff.2 fun k =>
  meas_omap (measurable_pi_iff.1 meas_dec0 k) (f := fun (e : E) z => rb b e.1.2 z)
    ((meas_rb b).comp ((by fun_prop : Measurable fun p : E × Z => p.1.1.2).prodMk measurable_snd))

/-- Different beads have different trunk lengths. -/
def Dis (e : E) : Prop := ∀ d ∈ D e.2, ∀ d' ∈ D e.2, (exc d e.2).2.1.2 = (exc d' e.2).2.1.2 → d = d'

lemma sz_bd (x : SP) (d : ℝ≥0) : sz (bd x d) = (exc d x).2.1.2 := rfl

lemma GE.bd_inj (h : GE e) {d' : ℝ≥0} (hd : d ∈ D e.2) (hd' : d' ∈ D e.2) (he : bd e.2 d = bd e.2 d') : d = d' := by
  have h1 := h.end_eq hd
  have h2 := h.end_eq hd'
  have e1 : (bef d e).1.2 = (bd e.2 d).1 := rfl
  have e2 : (bef d' e).1.2 = (bd e.2 d').1 := rfl
  have e3 : (exc d e.2).2.1.2 = (bd e.2 d).2.2.1.2 := rfl
  have e4 : (exc d' e.2).2.1.2 = (bd e.2 d').2.2.1.2 := rfl
  rw [e1, e3, he] at h1
  rw [e2, e4] at h2
  exact NNReal.coe_injective (h1.symm.trans h2)

/-- A list of different beads can be numbered. -/
lemma ok_of (h : GE e) (hD : Dis e) {L : ℕ → Option Z} (g : ∀ n z, L n = some z → ∃ d ∈ D e.2, z = bd e.2 d)
    (hi : ∀ m n, ∀ d ∈ D e.2, L m = some (bd e.2 d) → L n = some (bd e.2 d) → m = n) : Ok sz L := by
  refine ⟨fun m n y y' hm hn hs => ?_, fun n y hn => ?_, fun δ hδ => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := g m y hm
    obtain ⟨d', hd', rfl⟩ := g n y' hn
    have := hD d hd d' hd' hs
    subst this
    exact hi m n d hd hm hn
  · obtain ⟨d, hd, rfl⟩ := g n y hn
    exact h.exc_t_pos hd
  · have hf := h.fin_long hδ
    refine (hf.biUnion (t := fun d : D e.2 => {n | L n = some (bd e.2 d)}) fun d _ => ?_).subset ?_
    · exact Set.Subsingleton.finite fun m hm n hn => hi m n d d.2 hm hn
    · rintro n ⟨y, hn, hy⟩
      obtain ⟨d, hd, rfl⟩ := g n y hn
      exact mem_iUnion₂.2 ⟨⟨d, hd⟩, hy, hn⟩

lemma R0_some {n : ℕ} {z : Z} (h : R0 e n = some z) : ∃ d ∈ D e.2, z = bd e.2 d ∧ en e.2 n = some d := by
  unfold R0 at h
  obtain ⟨d, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨d, (en_D h1).1, h2.symm, h1⟩

lemma R0_ex (h : AD e.2) {z : Z} : (∃ n, R0 e n = some z) ↔ ∃ d ∈ D e.2, z = bd e.2 d := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨d, h1, h2, -⟩ := R0_some hn
    exact ⟨d, h1, h2⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨n, hn⟩ := en_ex h hd
    exact ⟨n, by unfold R0; rw [hn]; rfl⟩

lemma ok_R0 (h : GE e) (hD : Dis e) : Ok sz (R0 e) := by
  refine ok_of h hD (fun n z hn => ?_) fun m n d hd hm hn => ?_
  · obtain ⟨d, h1, h2, -⟩ := R0_some hn
    exact ⟨d, h1, h2⟩
  · obtain ⟨d1, h1, h2, h3⟩ := R0_some hm
    obtain ⟨d2, h4, h5, h6⟩ := R0_some hn
    rw [← h.bd_inj hd h1 h2] at h3
    rw [← h.bd_inj hd h4 h5] at h6
    exact en_inj h3 h6

/-- The entries of the canonical list. -/
lemma dec0_ex (h : GE e) (hD : Dis e) {z : Z} : (∃ k, dec0 e k = some z) ↔ ∃ d ∈ D e.2, z = bd e.2 d :=
  (exists_can (ok_R0 h hD)).symm.trans (R0_ex h.ad)

/-- The numbering does not change the order. -/
lemma mk_can {Y : Type} {τ : Y → ℝ} {z : ℕ → Option Y} (hz : Ok τ z) (f : Y → X3) :
    mk' (fun k => (can τ z k).map f) = mk' (fun n => (z n).map f) := by
  have h1 : ∀ k : {k // ((can τ z k).map f).isSome}, ∃ n y, can τ z k = some y ∧ z n = some y := by
    rintro ⟨k, hk⟩
    rw [Option.isSome_map] at hk
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨n, hn, -⟩ := (can_eq_some hz).1 hy
    exact ⟨n, y, hy, hn⟩
  choose g y hy hg using h1
  have hs : ∀ k, ((z (g k)).map f).isSome := fun k => by rw [hg k]; rfl
  let F : {k // ((can τ z k).map f).isSome} → {n // ((z n).map f).isSome} := fun k => ⟨g k, hs k⟩
  have hF : Function.Bijective F := by
    constructor
    · intro k k' hkk
      have h2 : g k = g k' := congrArg Subtype.val hkk
      have h3 : y k = y k' := by have := (hg k).symm.trans ((congrArg z h2).trans (hg k')); exact Option.some.inj this
      exact Subtype.ext (can_inj hz (hy k) (hy k') (by rw [h3]))
    · rintro ⟨n, hn⟩
      rw [Option.isSome_map] at hn
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨k, hk⟩ := (exists_can hz).1 ⟨n, hw⟩
      refine ⟨⟨k, by rw [hk]; rfl⟩, Subtype.ext ?_⟩
      set K : {k // ((can τ z k).map f).isSome} := ⟨k, _⟩
      have h3 : y K = w := Option.some.inj ((hy K).symm.trans hk)
      exact hz.inj _ _ _ _ (hg K) hw (by rw [h3])
  have he : ∀ k : {k // ((can τ z k).map f).isSome}, ((can τ z k).map f).get k.2 = ((z (F k)).map f).get (F k).2 := by
    intro k
    have a1 : (can τ z k).map f = some (f (y k)) := by rw [hy k]; rfl
    have a2 : (z (F k)).map f = some (f (y k)) := by change (z (g k)).map f = _; rw [hg k]; rfl
    exact (Option.get_of_eq_some _ a1).trans (Option.get_of_eq_some _ a2).symm
  exact Quotient.sound ⟨Equiv.ofBijective F hF, fun k => congrArg Prod.snd (he k), fun k k' => by
    rw [he k, he k']; exact Iff.rfl⟩

/-- **The chain of the canonical list.** -/
lemma mk_dec (h : GE e) (hD : Dis e) (b : Bool) : mk' (fun k => (dec b e k).map prj) = mk' (Lb b e) := by
  have := mk_can (ok_R0 h hD) fun z => lb b e.1.2 (prj z)
  refine Eq.trans (congrArg mk' (funext fun k => ?_)) this
  unfold dec dec0
  rw [Option.map_map]
  congr 1
  funext z; exact prj_rb b _ z

/-! ## Joining two pieces and one bead -/

/-- The list: first the bead, then the beads before it at the odd places, those after it at the other places. -/
def jn (e1 : E) (y : ℝ × E) (e2 : E) : ℕ → Option Z := fun n =>
  if n = 0 then some (e1.1.2, y) else if n % 2 = 1 then R0 e1 (n / 2) else (R0 e2 (n / 2 - 1)).map fun z => (e1.1.2 + y.2.1.2 + z.1, z.2)

lemma meas_jn : Measurable fun p : E × (ℝ × E) × E => jn p.1 p.2.1 p.2.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  unfold jn
  split_ifs
  · exact MoT.S06P1B.measurable_some'.comp (by fun_prop)
  · exact (measurable_pi_iff.1 meas_R0 _).comp measurable_fst
  · exact meas_omap ((measurable_pi_iff.1 meas_R0 _).comp (measurable_snd.comp measurable_snd))
      (f := fun (p : E × (ℝ × E) × E) (z : Z) => (p.1.1.2 + p.2.1.2.1.2 + z.1, z.2)) (by unfold Function.uncurry; fun_prop)

/-- Where the entries come from. -/
lemma jn_some (h : GE e) (h1 : GE (bef d e)) (h2 : GE (aft d e)) (hd : d ∈ D e.2) {n : ℕ} {z : Z}
    (hn : jn (bef d e) (exc d e.2) (aft d e) n = some z) : ∃ d' ∈ D e.2, z = bd e.2 d' ∧ ((n = 0 ∧ d' = d) ∨
      (n % 2 = 1 ∧ d' < d ∧ en (bef d e).2 (n / 2) = some d') ∨ (n ≠ 0 ∧ n % 2 ≠ 1 ∧ ∃ u, 0 < u ∧ d' = d + u ∧ en (aft d e).2 (n / 2 - 1) = some u)) := by
  have eT := h.end_eq hd
  unfold jn at hn
  split_ifs at hn with a1 a2
  · cases hn; exact ⟨d, hd, rfl, Or.inl ⟨a1, rfl⟩⟩
  · obtain ⟨d', b1, b2, b3⟩ := R0_some hn
    have b4 := (h.at hd).D_pre.1 b1
    exact ⟨d', b4.1, b2.trans (h.bd_bef hd b1), Or.inr (Or.inl ⟨a2, b4.2, b3⟩)⟩
  · obtain ⟨w, hw, hw'⟩ := Option.map_eq_some_iff.1 hn
    obtain ⟨u, b1, b2, b3⟩ := R0_some hw
    refine ⟨d + u, (sh_D hd b1.1).2 b1, ?_, Or.inr (Or.inr ⟨a1, a2, u, b1.1, rfl, b3⟩)⟩
    rw [h.bd_aft hd b1, ← hw', b2, eT]

lemma jn_ex (h : GE e) (h1 : GE (bef d e)) (h2 : GE (aft d e)) (hd : d ∈ D e.2) (z : Z) :
    (∃ n, R0 e n = some z) ↔ ∃ n, jn (bef d e) (exc d e.2) (aft d e) n = some z := by
  rw [R0_ex h.ad]
  constructor
  · intro hz
    rcases (h.mem_split hd z).1 hz with hz | hz | ⟨u, hu, hz⟩
    · obtain ⟨n, hn⟩ := (R0_ex h1.ad).2 hz
      refine ⟨2 * n + 1, ?_⟩
      unfold jn
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show (2 * n + 1) / 2 = n by omega]; exact hn
    · exact ⟨0, by rw [hz]; rfl⟩
    · obtain ⟨n, hn⟩ := (R0_ex h2.ad).2 ⟨u, hu, rfl⟩
      refine ⟨2 * n + 2, ?_⟩
      unfold jn
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2 * n + 2) / 2 - 1 = n by omega, hn, h.end_eq hd]; exact congrArg some hz.symm
  · rintro ⟨n, hn⟩
    obtain ⟨d', a1, a2, -⟩ := jn_some h h1 h2 hd hn
    exact ⟨d', a1, a2⟩

lemma ok_jn (h : GE e) (hD : Dis e) (h1 : GE (bef d e)) (h2 : GE (aft d e)) (hd : d ∈ D e.2) : Ok sz (jn (bef d e) (exc d e.2) (aft d e)) := by
  refine ok_of h hD (fun n z hn => ?_) fun m n d0 hd0 hm hn => ?_
  · obtain ⟨d', a1, a2, -⟩ := jn_some h h1 h2 hd hn
    exact ⟨d', a1, a2⟩
  · obtain ⟨d1, a1, a2, a3⟩ := jn_some h h1 h2 hd hm
    obtain ⟨d2, b1, b2, b3⟩ := jn_some h h1 h2 hd hn
    obtain rfl := h.bd_inj hd0 a1 a2
    obtain rfl := h.bd_inj hd0 b1 b2
    rcases a3 with ⟨a4, a5⟩ | ⟨a4, a5, a6⟩ | ⟨a4, a5, u, a6, a7, a8⟩ <;> rcases b3 with ⟨b4, b5⟩ | ⟨b4, b5, b6⟩ | ⟨b4, b5, v, b6, b7, b8⟩
    · omega
    · exact absurd a5 b5.ne
    · exact absurd (a5.symm.trans b7) (lt_add_of_pos_right d b6).ne
    · exact absurd b5 a5.ne
    · have := en_inj a6 b6; omega
    · exact absurd a5 (by rw [b7]; exact not_lt.2 le_self_add)
    · exact absurd (b5.symm.trans a7) (lt_add_of_pos_right d a6).ne
    · exact absurd b5 (by rw [a7]; exact not_lt.2 le_self_add)
    · obtain rfl : u = v := add_left_cancel (a7.symm.trans b7)
      have := en_inj a8 b8; omega

/-- **The canonical list from the parts at one bead.** -/
lemma dec0_jn (h : GE e) (hD : Dis e) (h1 : GE (bef d e)) (h2 : GE (aft d e)) (hd : d ∈ D e.2) :
    dec0 e = can sz (jn (bef d e) (exc d e.2) (aft d e)) := can_congr (ok_R0 h hD) (ok_jn h hD h1 h2 hd) (jn_ex h h1 h2 hd)

/-- The bead `d` has the number `k` iff the first entry has. -/
lemma sel_jn (h : GE e) (hD : Dis e) (h1 : GE (bef d e)) (h2 : GE (aft d e)) (hd : d ∈ D e.2) {k : ℕ} :
    sel sz (jn (bef d e) (exc d e.2) (aft d e)) k = some 0 ↔ dec0 e k = some (bd e.2 d) := by
  have ho := ok_jn h hD h1 h2 hd
  have h0 : jn (bef d e) (exc d e.2) (aft d e) 0 = some (bd e.2 d) := rfl
  rw [dec0_jn h hD h1 h2 hd, can_eq_some ho]
  constructor
  · intro hs
    obtain ⟨y, hy, hc⟩ := rk_iff.1 (sel_some hs)
    rw [h0] at hy; cases hy
    exact ⟨0, h0, hc⟩
  · rintro ⟨n, hn, hc⟩
    have := ho.inj n 0 _ _ hn h0 rfl
    subst this
    exact sel_of_rk ho (rk_iff.2 ⟨_, h0, hc⟩)

end CriticalFK.P456
