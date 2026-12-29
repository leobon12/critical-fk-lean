import CriticalFK.P467Base
import CriticalFK.P467Ker

/-! P467, part 24: the nested lengths of `S44DefsNest` as functions of the data `DD n`; the lengths of a bead and of its disk; the test of the level `m`
in the words of `S44`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

variable {x : Duo}

/-- All beads of `x` are good. -/
def TreeOK (x : Duo) : Prop := ∀ s σ v, mb s σ x = some v → NodeOK s σ.length v.2

/-- The nested lengths read from the labels and lengths of the pieces. -/
def ns (l : Ix → LP) (s : Side) : S42.Nest := fun σ =>
  if σ = [] then some (0, ((totL s fun k => l (s, true, [k])).toReal, (totL s.opp fun k => l (s, true, [k])).toReal))
  else (l (s, true, σ)).map fun q => (q.1, (co s q.2, co s.opp q.2))

theorem measurable_ns (s : Side) : Measurable fun l => ns l s := measurable_pi_iff.2 fun σ => by
  unfold ns
  by_cases h : σ = []
  · simp only [h, ite_true]
    have m0 : Measurable fun l : Ix → LP => fun k : ℕ => l (s, true, [k]) := measurable_pi_iff.2 fun k => measurable_pi_apply _
    exact measurable_some.comp (measurable_const.prodMk ((((measurable_totL s).comp m0).ennreal_toReal).prodMk ((measurable_totL s.opp).comp m0).ennreal_toReal))
  · simp only [h, ite_false]
    exact (measurable_omap (measurable_fst.prodMk (((measurable_co s).comp measurable_snd).prodMk ((measurable_co s.opp).comp measurable_snd)))).comp (measurable_pi_apply _)

theorem lo_bead (s : Side) (σ : List ℕ) (x : Duo) : lo (s, true, σ) x = (mb s σ x).map fun v => (v.1, sideLens 2 v.2.1) := by simp [lo, mv0]
theorem lo_cell (s : Side) (σ : List ℕ) (x : Duo) : lo (s, false, σ) x = (mc s σ x).map fun v => (0, sideLens 2 v.2.1) := by
  simp only [lo, mv0, Bool.false_eq_true, ite_false]; cases mc s σ x <;> rfl

theorem mb_cons {s : Side} {σ : List ℕ} {v : ℝ × Duo} (h : mb s σ x = some v) (k : ℕ) :
    mb s (k :: σ) x = row (if σ = [] then s else s.opp) s.opp (v.2, nodeLine s σ.length v.2.2) k := by
  show (mb s σ x).bind _ = _; rw [h]; rfl

/-- The lengths of the children of a bead. -/
theorem lo_cons {s : Side} {σ : List ℕ} {v : ℝ × Duo} (h : mb s σ x = some v) :
    (fun k => lo (s, true, k :: σ) x) = lnsD (row (if σ = [] then s else s.opp) s.opp (v.2, nodeLine s σ.length v.2.2)) := by
  funext k; rw [lo_bead, mb_cons h]; rfl

theorem sl_nonneg (s : Side) (h : HField) : 0 ≤ co s (sideLens 2 h) := by rw [co_sl]; exact ENNReal.toReal_nonneg

theorem nest_ns (h : TreeOK x) (s : Side) : nestLens s x = ns (fun j => lo j x) s := by
  funext σ
  unfold nestLens ns
  by_cases hσ : σ = []
  · simp only [hσ, ite_true]
    have h0 : NodeOK s 0 x := h s [] (0, x) rfl
    have e := lo_cons (s := s) (σ := []) (v := (0, x)) (x := x) rfl
    have e1 : totL s (fun k => lo (s, true, [k]) x) = len 2 s x.1 := by rw [e]; exact h0.tot.1 s
    have e2 : totL s.opp (fun k => lo (s, true, [k]) x) = trunkLen s x := by
      unfold totL trunkLen
      refine tsum_congr fun k => ?_
      have hb := bead_mb h s [k]
      beta_reduce
      rw [lo_bead, ← hb]
      cases hv : bead s x [k] with
      | none => rfl
      | some v =>
        rw [hv] at hb
        exact (len_co (h s [k] (nd v) hb.symm).g0 s.opp).symm
    rw [e1, e2]
  · simp only [hσ, ite_false]
    rw [lo_bead, ← bead_mb h s σ]
    cases bead s x σ with
    | none => rfl
    | some v => simp only [Option.map_some, nd, co_sl]

/-- Up to the level `m` the data of a later level are enough. -/
theorem ns_DD (x : Duo) (s : Side) {m M : ℕ} (h : m ≤ M) (h0 : M ≠ 0) : (ns (DD M x) s).upToLevel m = (ns (fun j => lo j x) s).upToLevel m := by
  funext σ
  unfold S42.Nest.upToLevel
  by_cases hσ : σ.length ≤ m
  · simp only [hσ, ite_true]
    have e : ∀ τ : List ℕ, τ.length ≤ M → DD M x (s, true, τ) = lo (s, true, τ) x := fun τ hτ => ite_eq_left (by simp only [Vis, ite_true]; exact hτ)
    unfold ns
    rw [e σ (hσ.trans h)]
    have : ∀ k, DD M x (s, true, [k]) = lo (s, true, [k]) x := fun k => e [k] (Nat.one_le_iff_ne_zero.2 h0)
    simp only [this]
  · simp only [hσ, ite_false]

theorem lensUpTo_eq (h : TreeOK x) {m M : ℕ} (hm : m ≤ M) (h0 : M ≠ 0) : lensUpTo m x = fun s => (ns (DD M x) s).upToLevel m := by
  funext s; unfold lensUpTo; rw [ns_DD x s hm h0, nest_ns h s]

theorem measurable_up (m : ℕ) : Measurable (S42.Nest.upToLevel m) := measurable_pi_iff.2 fun σ => by
  unfold S42.Nest.upToLevel
  by_cases hσ : σ.length ≤ m
  · simp only [hσ, ite_true]; exact measurable_pi_apply σ
  · simp only [hσ, ite_false]; exact measurable_const

theorem measurable_nsUp (m : ℕ) : Measurable fun l : Ix → LP => fun s => (ns l s).upToLevel m :=
  measurable_pi_iff.2 fun s => (measurable_up m).comp (measurable_ns s)

/-! ## The lengths of a bead and of its disk -/

theorem pair_co (s : Side) (p : ℝ × ℝ) : (s.select (co s p) (co s.opp p), s.select (co s.opp p) (co s p)) = p := by cases s <;> rfl
theorem pair_co' (s : Side) (p : ℝ × ℝ) : s.select (co s p, co s.opp p) (co s.opp p, co s p) = p := by cases s <;> rfl

theorem bead_lens (h : TreeOK x) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {v : Node} (hv : bead s x σ = some v) :
    beadLens s (nestLens s x) σ = sideLens 2 v.duo.1 := by
  unfold beadLens
  rw [nest_ns h s, ns, ite_eq_right hσ, lo_bead, ← bead_mb h s σ, hv]
  exact pair_co s _

theorem outer_ns (h : TreeOK x) (s : Side) {σ : List ℕ} (_ : σ ≠ []) : S42.outer ((nestLens s x).row σ) = totL s fun k => lo (s, true, k :: σ) x := by
  unfold S42.outer S42.Nest.row totL
  refine tsum_congr fun k => ?_
  rw [nest_ns h s, ns, ite_eq_right (List.cons_ne_nil k σ)]
  beta_reduce
  cases lo (s, true, k :: σ) x <;> rfl

theorem tot_single {l : Lns} {q : ℝ × (ℝ × ℝ)} (h0 : l 0 = some q) (h : ∀ k, k ≠ 0 → l k = none) (a : Side) : totL a l = ENNReal.ofReal (co a q.2) := by
  unfold totL
  rw [tsum_eq_single 0 fun k hk => by rw [h k hk]; rfl, h0]; rfl

theorem cell_lens (h : TreeOK x) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {w : Node} (hw : cell s x σ = some w) :
    cellLens s (nestLens s x) σ = sideLens 2 w.duo.1 := by
  have h1 := cell_mc h s hσ
  rw [hw] at h1
  have hb := bead_mb h s σ
  cases hv : bead s x σ with
  | none =>
    rw [hv] at hb
    unfold mc at h1; rw [← hb] at h1; exact absurd h1 (by simp)
  | some v =>
    rw [hv] at hb
    have hm : mb s σ x = some (nd v) := hb.symm
    have ok : NodeOK s σ.length v.duo := h s σ (nd v) hm
    have hn : σ.length ≠ 0 := fun e => hσ (List.length_eq_zero_iff.1 e)
    have hR0 : row s s.opp (v.duo, nodeLine s σ.length v.duo.2) 0 = some (nd w) := by
      unfold mc at h1; rw [hm] at h1; exact h1.symm
    have hR : ∀ k, k ≠ 0 → lnsD (row s s.opp (v.duo, nodeLine s σ.length v.duo.2)) k = none := fun k hk => by
      have : ¬ (row s s.opp (v.duo, nodeLine s σ.length v.duo.2) k).isSome := fun hh =>
        hk ((ok.one hn k).1 ((row_some ok.gc (ok.side s) k).1 hh))
      show (row s s.opp (v.duo, nodeLine s σ.length v.duo.2) k).map _ = none
      rw [Option.not_isSome_iff_eq_none.1 this]; rfl
    have hL0 : lnsD (row s s.opp (v.duo, nodeLine s σ.length v.duo.2)) 0 = some (w.label, sideLens 2 w.duo.1) := by
      show (row s s.opp (v.duo, nodeLine s σ.length v.duo.2) 0).map _ = _
      rw [hR0]; rfl
    have t1 := (tot_single hL0 hR s).symm.trans (ok.tot.1 s)
    have t2 : totL s.opp (lnsD (row s s.opp (v.duo, nodeLine s σ.length v.duo.2))) = totL s (lnsD (row s.opp s.opp (v.duo, nodeLine s σ.length v.duo.2))) := by
      have := ok.tot.2
      cases s
      · exact this
      · exact this.symm
    have t3 := (tot_single hL0 hR s.opp).symm.trans t2
    have ho : S42.outer ((nestLens s x).row σ) = ENNReal.ofReal (co s.opp (sideLens 2 w.duo.1)) := by
      rw [outer_ns h s hσ, lo_cons hm, ite_eq_right hσ]; exact t3.symm
    have hl : ((nestLens s x σ).map fun p => p.2.1).getD 0 = co s (sideLens 2 w.duo.1) := by
      rw [nest_ns h s, ns, ite_eq_right hσ, lo_bead, hm]
      show co s (sideLens 2 v.duo.1) = _
      rw [co_sl s v.duo.1, ← t1, ENNReal.toReal_ofReal (sl_nonneg _ _)]
    unfold cellLens
    simp only
    rw [hl, ho, ENNReal.toReal_ofReal (sl_nonneg _ _)]
    exact pair_co' s _

/-! ## The test of a level -/

theorem prod_split {n : ℕ} {S S' : Finset (Side × List ℕ)} (hS : ∀ j ∈ S, Act n (j.1, true, j.2)) (hS' : ∀ j ∈ S', Act n (j.1, false, j.2)) :
    ∃ T : Finset {j // Act n j}, ∀ C : Ix → ℝ≥0∞, ∏ i ∈ T, C i.1 = (∏ j ∈ S, C (j.1, true, j.2)) * ∏ j ∈ S', C (j.1, false, j.2) := by
  let e1 : Side × List ℕ → Ix := fun j => (j.1, true, j.2)
  let e2 : Side × List ℕ → Ix := fun j => (j.1, false, j.2)
  have i1 : Function.Injective e1 := fun a b h => by simp only [e1, Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2
  have i2 : Function.Injective e2 := fun a b h => by simp only [e2, Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2
  have hd : Disjoint (S.image e1) (S'.image e2) := Finset.disjoint_left.2 fun a h1 h2 => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨c, -, h⟩ := Finset.mem_image.1 h2
    simp [e1, e2] at h
  refine ⟨(S.image e1 ∪ S'.image e2).subtype (Act n), fun C => ?_⟩
  rw [Finset.prod_subtype_of_mem C (fun i hi => ?_), Finset.prod_union hd, Finset.prod_image fun a _ b _ h => i1 h, Finset.prod_image fun a _ b _ h => i2 h]
  rcases Finset.mem_union.1 hi with h | h
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h; exact hS b hb
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h; exact hS' b hb

/-- The test of a piece. -/
def FF (F F' : Side × List ℕ → Duo → ℝ≥0∞) (j : Ix) (o : Option Duo) : ℝ≥0∞ := o.elim 1 (if j.2.1 then F (j.1, j.2.2) else F' (j.1, j.2.2))
/-- Its mean given the data. -/
def KK (F F' : Side × List ℕ → Duo → ℝ≥0∞) (j : Ix) (x : Duo) : ℝ≥0∞ := (RR j x).elim 1 fun y =>
  if j.2.1 then beadKernel j.1 j.2.2.length (sideLens 2 y.1) (F (j.1, j.2.2)) else cellKernel (cellValue j.1 j.2.2.length) (sideLens 2 y.1) (F' (j.1, j.2.2))

variable {F F' : Side × List ℕ → Duo → ℝ≥0∞}

theorem measurable_FF (hF : ∀ j, Measurable (F j)) (hF' : ∀ j, Measurable (F' j)) (j : Ix) : Measurable (FF F F' j) := by
  have m : Measurable (if j.2.1 = true then F (j.1, j.2.2) else F' (j.1, j.2.2)) := by split_ifs; exacts [hF _, hF' _]
  exact meas_elim (o := fun o : Option Duo => o) (c := fun _ => (1 : ℝ≥0∞)) (f := fun q => (if j.2.1 = true then F (j.1, j.2.2) else F' (j.1, j.2.2)) q.1)
    measurable_id measurable_const (m.comp measurable_fst)

theorem mean_FF {μ : Measure Duo} {n : ℕ} (h : Lev μ n) (hF : ∀ j, Measurable (F j) ∧ DuoInvariant (F j)) (hF' : ∀ j, Measurable (F' j) ∧ DuoInvariant (F' j))
    {j : Ix} (hj : Act n j) : ∀ᵐ x ∂μ, ∫⁻ y, FF F F' j y ∂ks j (DD n x) = KK F F' j x := by
  have mF := measurable_FF (fun j => (hF j).1) (fun j => (hF' j).1) j
  have hk : ∀ᵐ p ∂rho (Wt j), ∫⁻ y, FF F F' j (some y) ∂kd (Wt j) (St j) p =
      if j.2.1 then beadKernel j.1 j.2.2.length p (F (j.1, j.2.2)) else cellKernel (cellValue j.1 j.2.2.length) p (F' (j.1, j.2.2)) := by
    obtain ⟨s, b, σ⟩ := j
    cases b
    · exact ker_cell _ (hF' _).1 (hF' _).2
    · exact ker_bead s σ.length (hF _).1 (hF _).2
  filter_upwards [h.av' hj hk] with x hx
  rw [ks_act hj]
  rcases lo_RR j x with ⟨e1, e2⟩ | ⟨u, y, e1, e2⟩
  · rw [e2, ko_none _ _ mF, KK, e1]; rfl
  · rw [e2, ko_some _ _ mF, KK, e1, hx y e1]; rfl

/-- **The test of the level `m`.** -/
theorem level_test {μ : Measure Duo} {m : ℕ} (h : Lev μ m) (hF : ∀ j, Measurable (F j) ∧ DuoInvariant (F j)) (hF' : ∀ j, Measurable (F' j) ∧ DuoInvariant (F' j))
    {S S' : Finset (Side × List ℕ)} (hS : ∀ j ∈ S, Act m (j.1, true, j.2)) (hS' : ∀ j ∈ S', Act m (j.1, false, j.2)) {g : (Ix → LP) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (DD m x) * ((∏ j ∈ S, FF F F' (j.1, true, j.2) (RR (j.1, true, j.2) x)) * ∏ j ∈ S', FF F F' (j.1, false, j.2) (RR (j.1, false, j.2) x)) ∂μ =
      ∫⁻ x, g (DD m x) * ((∏ j ∈ S, KK F F' (j.1, true, j.2) x) * ∏ j ∈ S', KK F F' (j.1, false, j.2) x) ∂μ := by
  obtain ⟨T, hT⟩ := prod_split hS hS'
  have h1 := h.ci T (fun i => FF F F' i.1) g hg fun i => measurable_FF (fun j => (hF j).1) (fun j => (hF' j).1) i.1
  unfold Test at h1
  have e1 : ∀ x, ∏ i ∈ T, FF F F' i.1 (RR i.1 x) = _ := fun x => hT fun i => FF F F' i (RR i x)
  have e2 : ∀ x, ∏ i ∈ T, KK F F' i.1 x = _ := fun x => hT fun i => KK F F' i x
  simp only [e1] at h1
  rw [h1]
  have hae : ∀ᵐ x ∂μ, ∀ i ∈ T, ∫⁻ y, FF F F' i.1 y ∂ks i.1 (DD m x) = KK F F' i.1 x :=
    (ae_ball_iff (Finset.countable_toSet T)).2 fun i _ => mean_FF h hF hF' i.2
  refine lintegral_congr_ae (hae.mono fun x hx => ?_)
  simp only
  rw [← e2 x]
  congr 1
  exact Finset.prod_congr rfl fun i hi => hx i hi

/-- The tests in the words of `S44`. -/
theorem FF_bead (h : TreeOK x) (s : Side) (σ : List ℕ) : FF F F' (s, true, σ) (RR (s, true, σ) x) = (bead s x σ).elim 1 fun v => F (s, σ) v.duo := by
  unfold RR mv0
  simp only [ite_true]
  rw [← bead_mb h s σ]
  cases bead s x σ <;> rfl
theorem KK_bead (h : TreeOK x) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    KK F F' (s, true, σ) x = (bead s x σ).elim 1 fun _ => beadKernel s σ.length (beadLens s (nestLens s x) σ) (F (s, σ)) := by
  unfold KK RR mv0
  simp only [ite_true]
  rw [← bead_mb h s σ]
  cases hv : bead s x σ with
  | none => rfl
  | some v => simp only [Option.map_some, Option.elim_some]; rw [bead_lens h hσ hv]; rfl
theorem FF_cell (h : TreeOK x) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) : FF F F' (s, false, σ) (RR (s, false, σ) x) = (cell s x σ).elim 1 fun v => F' (s, σ) v.duo := by
  unfold RR mv0
  simp only [Bool.false_eq_true, ite_false]
  rw [← cell_mc h s hσ]
  cases cell s x σ <;> rfl
theorem KK_cell (h : TreeOK x) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    KK F F' (s, false, σ) x = (cell s x σ).elim 1 fun _ => cellKernel (cellValue s σ.length) (cellLens s (nestLens s x) σ) (F' (s, σ)) := by
  unfold KK RR mv0
  simp only [Bool.false_eq_true, ite_false]
  rw [← cell_mc h s hσ]
  cases hv : cell s x σ with
  | none => rfl
  | some v => simp only [Option.map_some, Option.elim_some]; rw [cell_lens h hσ hv]; rfl

end CriticalFK.P467
