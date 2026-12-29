import CriticalFK.P467Kern
import CriticalFK.P434Match

/-! P467, part 7: the two families of a cut, chains and single disks: `Fam K D s t W`. Both sides of a cut, in canonical order: given all lengths the pieces are
independent with the laws `kb W` (`cut_ci`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41

/-! ## Lists without equal sizes -/

section
variable {X : Type} (ℓ : X → ℝ≥0∞)

/-- Number of objects of the size `a`. -/
def num (r : RawChain X) (a : ℝ≥0∞) : ℝ≥0∞ := ∑' m, (r m).elim 0 fun q => if ℓ q.2 = a then 1 else 0
/-- Number of objects whose size occurs again. -/
def dupR (r : RawChain X) : ℝ≥0∞ := ∑' n, (r n).elim 0 fun p => if num ℓ r (ℓ p.2) = 1 then 0 else 1

theorem dup_same {r s : RawChain X} (h : SameChain r s) : dupR ℓ r = dupR ℓ s := by
  have e : num ℓ r = num ℓ s := funext fun a => P291.tsum_same (fun x => if ℓ x = a then 1 else 0) h
  unfold dupR; rw [e]
  exact P291.tsum_same (fun x => if num ℓ s (ℓ x) = 1 then 0 else 1) h

theorem dup_map {Y : Type} {ℓ' : Y → ℝ≥0∞} {g : X → Y} {r : RawChain X} (h : ∀ n p, r n = some p → ℓ' (g p.2) = ℓ p.2) : dupR ℓ' (r.map g) = dupR ℓ r := by
  have e : ∀ a, num ℓ' (r.map g) a = num ℓ r a := fun a => tsum_congr fun n => by
    rw [elim_map]; exact elim_congr fun p hp => by simp only [h n p hp]
  refine tsum_congr fun n => ?_
  rw [elim_map]; exact elim_congr fun p hp => by simp only [h n p hp, e]

theorem dup_zero {r : RawChain X} : dupR ℓ r = 0 ↔ ∀ m n p q, r m = some p → r n = some q → ℓ p.2 = ℓ q.2 → m = n := by
  constructor
  · intro h m n p q hm hn hpq
    by_contra hne
    have h1 := ENNReal.tsum_eq_zero.1 h m
    rw [hm] at h1
    have h2 : num ℓ r (ℓ p.2) = 1 := by by_contra h3; simp [h3] at h1
    have h3 : (∑ k ∈ ({m, n} : Finset ℕ), (r k).elim 0 fun q' => if ℓ q'.2 = ℓ p.2 then (1 : ℝ≥0∞) else 0) ≤ 1 :=
      (ENNReal.sum_le_tsum _).trans h2.le
    rw [Finset.sum_pair hne, hm, hn] at h3
    simp only [hpq, Option.elim_some, ite_true] at h3
    exact absurd h3 (not_le.2 (by norm_num))
  · intro h
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    cases hn : r n with
    | none => rfl
    | some p =>
      have : num ℓ r (ℓ p.2) = 1 := by
        unfold num
        rw [tsum_eq_single n fun m hm => ?_, hn]
        · simp
        · cases hq : r m with
          | none => rfl
          | some q => simp only [Option.elim_some]; exact ite_eq_right fun e => hm (h m n q p hq hn e)
      simp [this]

theorem measurable_dup [MeasurableSpace X] {ℓ : X → ℝ≥0∞} (hℓ : Measurable ℓ) : Measurable (dupR ℓ) := by
  have m1 : Measurable fun q : RawChain X × ℝ≥0∞ => num ℓ q.1 q.2 := by
    refine Measurable.tsum fun n => ?_
    refine meas_elim (o := fun q : RawChain X × ℝ≥0∞ => q.1 n) ((measurable_pi_apply n).comp measurable_fst) (c := fun _ => 0) measurable_const (f := fun x : (ℝ × X) × (RawChain X × ℝ≥0∞) => if ℓ x.1.2 = x.2.2 then (1 : ℝ≥0∞) else 0) ?_
    exact Measurable.ite (measurableSet_eq_fun (hℓ.comp measurable_fst.snd) measurable_snd.snd) measurable_const measurable_const
  refine Measurable.tsum fun n => ?_
  refine meas_elim (o := fun r : RawChain X => r n) (measurable_pi_apply n) (c := fun _ => 0) measurable_const (f := fun x : (ℝ × X) × RawChain X => if num ℓ x.2 (ℓ x.1.2) = 1 then (0 : ℝ≥0∞) else 1) ?_
  exact Measurable.ite (measurableSet_eq_fun (m1.comp (measurable_snd.prodMk (hℓ.comp measurable_fst.snd))) measurable_const) measurable_const measurable_const
end

/-! ## Good chains of surfaces -/

def dup (t : Side) : Chain (Bead 2) → ℝ≥0∞ := Quotient.lift (fun r : RawChain (Bead 2) => dupR (fun b => len 2 t (nrmB b)) r) fun _ _ h => dup_same _ h
theorem measurable_dupC (t : Side) : Measurable (dup t) := fun B hB =>
  (show MeasurableSet ((fun r : RawChain (Bead 2) => dupR (fun b => len 2 t (nrmB b)) r) ⁻¹' B) from
    measurable_dup ((P291.measurable_len t).comp measurable_nrmB) hB)

/-- Beads in `G0`, finite length, no two equal lengths. -/
def T0 (t : Side) : Set (Chain (Bead 2)) := {y | y ∈ P291.allIn G0 ∧ P291.tot inv_G0 t y < ⊤ ∧ dup t y = 0}
theorem meas_T0 (t : Side) : MeasurableSet (T0 t) :=
  (P291.measurable_allIn inv_G0).inter ((measurableSet_lt (P291.measurable_tot inv_G0 t) measurable_const).inter (measurable_dupC t (measurableSet_singleton _)))

theorem mem_T0 (t : Side) (r : RawChain HField) : plainBeads 2 r ∈ T0 t ↔ (∀ n p, r n = some p → p.2 ∈ G0) ∧ Tame (len 2 t) r := by
  have h1 := P291.mem_allIn inv_G0 r
  constructor
  · rintro ⟨a, b, c⟩
    have a' := h1.1 a
    rw [P291.tot_eq inv_G0 t a'] at b
    have c' : dupR (len 2 t) r = 0 := (dup_map (ℓ := len 2 t) (ℓ' := fun b => len 2 t (nrmB b)) (g := Bead.of 2) fun n p hp => len_nrm (a' n p hp) t).symm.trans c
    exact ⟨a', fun n p hp => ((fit (a' n p hp)).2 t).1, b, (dup_zero _).1 c'⟩
  · rintro ⟨a, b⟩
    refine ⟨h1.2 a, by rw [P291.tot_eq inv_G0 t a]; exact b.fin, ?_⟩
    exact (dup_map (ℓ := len 2 t) (ℓ' := fun b => len 2 t (nrmB b)) (g := Bead.of 2) fun n p hp => len_nrm (a n p hp) t).trans ((dup_zero _).2 b.inj)

/-- The lists of lengths. -/
abbrev Lns := ℕ → Option (ℝ × (ℝ × ℝ))
def totL (s : Side) (l : Lns) : ℝ≥0∞ := ∑' k, (l k).elim 0 fun p => ENNReal.ofReal (co s p.2)
theorem measurable_totL (s : Side) : Measurable (totL s) := Measurable.tsum fun k =>
  (S04J0.measurable_elim (0 : ℝ≥0∞) ((measurable_co s).comp measurable_snd).ennreal_ofReal).comp (measurable_pi_apply k)

theorem tot_can {t : Side} {r : RawChain HField} (h : plainBeads 2 r ∈ T0 t) (s : Side) : totL s (lns (can t (plainBeads 2 r))) = chainLen 2 s r := by
  obtain ⟨a, b⟩ := (mem_T0 t r).1 h
  rw [can_plain t a]
  have := P291.tsum_same (len 2 s) b.same_cl
  unfold chainLen; rw [this]
  refine tsum_congr fun k => ?_
  unfold lns
  rw [elim_map, elim_map]
  refine elim_congr fun q hq => ?_
  have hq' := cl_mem a hq
  show ENNReal.ofReal (co s (sideLens 2 (nrm q.2))) = _
  rw [sl_nrm hq', len_co hq' s]

/-! ## Tests of a list -/

def tst (f : ℕ → HField → ℝ≥0∞) (S : Finset ℕ) (y : RawChain HField) : ℝ≥0∞ := ∏ k ∈ S, (y k).elim 1 fun q => f k q.2
/-- Mean of the test of a bead over the beads with the same lengths. -/
def kf (W : ℝ) (f : ℕ → HField → ℝ≥0∞) (k : ℕ) (x : HField) : ℝ≥0∞ := ∫⁻ h, f k (nrm h) ∂kb W (sideLens 2 x)

theorem measurable_tst {f : ℕ → HField → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) (S : Finset ℕ) : Measurable (tst f S) :=
  Finset.measurable_fun_prod _ fun k _ => (S04J0.measurable_elim (1 : ℝ≥0∞) ((hf k).comp measurable_snd)).comp (measurable_pi_apply k)
theorem measurable_kf (W : ℝ) {f : ℕ → HField → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) (k : ℕ) : Measurable (kf W f k) :=
  ((Measure.measurable_lintegral ((hf k).comp measurable_nrm)).comp (kb W).measurable).comp measurable_sl

/-! ## The families -/

structure Fam (K : ℝ → Measure (RawChain HField)) (D : Measure (RawChain HField)) (s t : Side) (W : ℝ) : Prop where
  rep : ∃ (Q : Type) (_ : MeasurableSpace Q) (ν : Measure Q) (_ : SFinite ν) (σ : ℝ × Q → RawChain HField) (w : ℝ × Q → ℝ≥0∞), Measurable σ ∧ Measurable w ∧
    ∀ T, 0 < T → ∀ G : RawChain HField → ℝ≥0∞, Measurable G → ∫⁻ r, G r ∂K T = ∫⁻ q, w (T, q) * G (σ (T, q)) ∂ν
  sf : ∀ T, 0 < T → SFinite (K T)
  tl : P291.TrunkLen G0 s K
  dis : ∀ F : Chain (Bead 2) → ℝ≥0∞, Measurable F → ∫⁻ r, F (plainBeads 2 r) ∂D = ∫⁻ T in Ioi 0, ∫⁻ r, F (plainBeads 2 r) ∂K T
  good : ∀ᵐ r ∂D, plainBeads 2 r ∈ T0 t
  ci : ∀ H : Lns → ℝ≥0∞, Measurable H → ∀ (S : Finset ℕ) (f : ℕ → HField → ℝ≥0∞), (∀ k, Measurable (f k)) →
    ∫⁻ r, H (lns (can t (plainBeads 2 r))) * tst f S (can t (plainBeads 2 r)) ∂D = ∫⁻ r, H (lns (can t (plainBeads 2 r))) * tst (kf W f) S (can t (plainBeads 2 r)) ∂D

section
variable {K : ℝ → Measure (RawChain HField)} {D : Measure (RawChain HField)} {s t : Side} {W : ℝ}

/-- A Borel property of almost every chain holds at almost every length. -/
theorem Fam.ae_T (h : Fam K D s t W) {A : Set (Chain (Bead 2))} (hA : MeasurableSet A) (hD : ∀ᵐ r ∂D, plainBeads 2 r ∈ A) :
    ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ r ∂K T, plainBeads 2 r ∈ A := by
  have h1 := h.dis (Aᶜ.indicator 1) (measurable_one.indicator hA.compl)
  have h0 : ∫⁻ r, Aᶜ.indicator (1 : Chain (Bead 2) → ℝ≥0∞) (plainBeads 2 r) ∂D = 0 := by
    refine (lintegral_congr_ae (hD.mono fun r hr => ?_)).trans lintegral_zero
    exact indicator_of_notMem (notMem_compl_iff.2 hr) _
  rw [h0] at h1
  obtain ⟨Q, _, ν, _, σ, w, mσ, mw, hr⟩ := h.rep
  have mF : Measurable fun r : RawChain HField => Aᶜ.indicator (1 : Chain (Bead 2) → ℝ≥0∞) (plainBeads 2 r) := (measurable_one.indicator hA.compl).comp (measurable_plainBeads 2)
  have h2 : ∫⁻ T in Ioi (0 : ℝ), ∫⁻ q, w (T, q) * Aᶜ.indicator (1 : Chain (Bead 2) → ℝ≥0∞) (plainBeads 2 (σ (T, q))) ∂ν = 0 := by
    rw [h1]; exact setLIntegral_congr_fun measurableSet_Ioi fun T hT => (hr T hT _ mF).symm
  have h3 := (lintegral_eq_zero_iff (mw.mul (mF.comp mσ)).lintegral_prod_right').1 h2
  filter_upwards [h3, ae_restrict_mem measurableSet_Ioi] with T h4 hT
  have h5 : ∫⁻ r, Aᶜ.indicator (1 : Chain (Bead 2) → ℝ≥0∞) (plainBeads 2 r) ∂K T = 0 := (hr T hT _ mF).trans h4
  refine ((lintegral_eq_zero_iff mF).1 h5).mono fun r hr => ?_
  by_contra hn
  have : Aᶜ.indicator (1 : Chain (Bead 2) → ℝ≥0∞) (plainBeads 2 r) = 1 := indicator_of_mem hn _
  exact one_ne_zero (this.symm.trans hr)

/-- Independence of the pieces, with tests which see the length `T` too. -/
theorem Fam.ci_T (h : Fam K D s t W) {H : ℝ × Lns → ℝ≥0∞} (hH : Measurable H) (S : Finset ℕ) {f : ℕ → HField → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    ∫⁻ T in Ioi 0, ∫⁻ r, H (T, lns (can t (plainBeads 2 r))) * tst f S (can t (plainBeads 2 r)) ∂K T =
      ∫⁻ T in Ioi 0, ∫⁻ r, H (T, lns (can t (plainBeads 2 r))) * tst (kf W f) S (can t (plainBeads 2 r)) ∂K T := by
  let H' : Lns → ℝ≥0∞ := fun l => H ((totL s l).toReal, l)
  have mH' : Measurable H' := hH.comp ((measurable_totL s).ennreal_toReal.prodMk measurable_id)
  have key : ∀ g : ℕ → HField → ℝ≥0∞, (∀ k, Measurable (g k)) → ∫⁻ T in Ioi 0, ∫⁻ r, H (T, lns (can t (plainBeads 2 r))) * tst g S (can t (plainBeads 2 r)) ∂K T =
      ∫⁻ r, H' (lns (can t (plainBeads 2 r))) * tst g S (can t (plainBeads 2 r)) ∂D := fun g hg => by
    refine Eq.trans ?_ (h.dis (fun y => H' (lns (can t y)) * tst g S (can t y)) ((mH'.comp (measurable_lns.comp (measurable_can t))).mul
      ((measurable_tst hg S).comp (measurable_can t)))).symm
    refine lintegral_congr_ae ?_
    filter_upwards [h.ae_T (meas_T0 t) h.good, ae_restrict_mem measurableSet_Ioi] with T h1 hT
    refine lintegral_congr_ae ?_
    filter_upwards [h1, h.tl T hT] with r h2 h3
    have : (totL s (lns (can t (plainBeads 2 r)))).toReal = T := by rw [tot_can h2, h3.2, ENNReal.toReal_ofReal (le_of_lt hT)]
    show _ = H (_, _) * _
    rw [this]
  rw [key f hf, key _ (measurable_kf W hf), h.ci H' mH' S f hf]

variable {K' : ℝ → Measure (RawChain HField)} {D' : Measure (RawChain HField)} {s' t' : Side} {W' : ℝ}

/-- One side of the weld. -/
theorem weld_one (h : Fam K D s t W) (h' : Fam K' D' s' t' W') {g : Lns × Chain (Bead 2) → ℝ≥0∞} (hg : Measurable g)
    (S : Finset ℕ) {f : ℕ → HField → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    weldInt K K' (fun r r' => g (lns (can t (plainBeads 2 r)), plainBeads 2 r') * tst f S (can t (plainBeads 2 r))) =
      weldInt K K' (fun r r' => g (lns (can t (plainBeads 2 r)), plainBeads 2 r') * tst (kf W f) S (can t (plainBeads 2 r))) := by
  obtain ⟨Q, _, ν, _, σ, w, mσ, mw, hr⟩ := h'.rep
  let H : ℝ × Lns → ℝ≥0∞ := fun x => ∫⁻ q, w (x.1, q) * g (x.2, plainBeads 2 (σ (x.1, q))) ∂ν
  have mH : Measurable H := by
    have m1 : Measurable fun z : (ℝ × Lns) × Q => (z.1.1, z.2) := measurable_fst.fst.prodMk measurable_snd
    exact Measurable.lintegral_prod_right' (f := fun z : (ℝ × Lns) × Q => w (z.1.1, z.2) * g (z.1.2, plainBeads 2 (σ (z.1.1, z.2))))
      ((mw.comp m1).mul (hg.comp (measurable_fst.snd.prodMk ((measurable_plainBeads 2).comp (mσ.comp m1)))))
  have key : ∀ f' : ℕ → HField → ℝ≥0∞, weldInt K K' (fun r r' => g (lns (can t (plainBeads 2 r)), plainBeads 2 r') * tst f' S (can t (plainBeads 2 r))) =
      ∫⁻ T in Ioi 0, ∫⁻ r, H (T, lns (can t (plainBeads 2 r))) * tst f' S (can t (plainBeads 2 r)) ∂K T := fun f' => by
    refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => lintegral_congr fun r => ?_
    have m2 : Measurable fun r' : RawChain HField => g (lns (can t (plainBeads 2 r)), plainBeads 2 r') := hg.comp (measurable_const.prodMk (measurable_plainBeads 2))
    show ∫⁻ r', g (lns (can t (plainBeads 2 r)), plainBeads 2 r') * tst f' S (can t (plainBeads 2 r)) ∂K' T = _
    rw [lintegral_mul_const _ m2, hr T hT _ m2]
  rw [key, key, h.ci_T mH S hf]

theorem weld_swap (h : Fam K D s t W) (h' : Fam K' D' s' t' W') {F : RawChain HField × RawChain HField → ℝ≥0∞} (hF : Measurable F) :
    weldInt K K' (fun r r' => F (r, r')) = weldInt K' K fun r' r => F (r, r') := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  have := h.sf T hT; have := h'.sf T hT
  exact lintegral_lintegral_swap hF.aemeasurable

/-- **Both sides of a weld.** -/
theorem weld_ci (h : Fam K D s t W) (h' : Fam K' D' s' t' W') {g : Lns × Lns → ℝ≥0∞} (hg : Measurable g)
    (S S' : Finset ℕ) {f f' : ℕ → HField → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) (hf' : ∀ k, Measurable (f' k)) :
    weldInt K K' (fun r r' => g (lns (can t (plainBeads 2 r)), lns (can t' (plainBeads 2 r'))) *
        (tst f S (can t (plainBeads 2 r)) * tst f' S' (can t' (plainBeads 2 r')))) =
      weldInt K K' (fun r r' => g (lns (can t (plainBeads 2 r)), lns (can t' (plainBeads 2 r'))) *
        (tst (kf W f) S (can t (plainBeads 2 r)) * tst (kf W' f') S' (can t' (plainBeads 2 r')))) := by
  have mc : ∀ t, Measurable fun r : RawChain HField => can t (plainBeads 2 r) := fun t => (measurable_can t).comp (measurable_plainBeads 2)
  -- replace the left side
  have A := weld_one h h' (g := fun q => g (q.1, lns (can t' q.2)) * tst f' S' (can t' q.2))
    ((hg.comp (measurable_fst.prodMk (measurable_lns.comp ((measurable_can t').comp measurable_snd)))).mul ((measurable_tst hf' S').comp ((measurable_can t').comp measurable_snd))) S hf
  have mk := measurable_kf W hf
  -- a test of the lengths alone
  let e : Lns → ℝ≥0∞ := fun l => ∏ k ∈ S, (l k).elim 1 fun p => ∫⁻ h, f k (nrm h) ∂kb W p.2
  have me : Measurable e := Finset.measurable_fun_prod _ fun k _ => (S04J0.measurable_elim (1 : ℝ≥0∞)
    (((Measure.measurable_lintegral ((hf k).comp measurable_nrm)).comp (kb W).measurable).comp measurable_snd)).comp (measurable_pi_apply k)
  have he : ∀ y, tst (kf W f) S y = e (lns y) := fun y => Finset.prod_congr rfl fun k _ => by
    unfold lns; rw [elim_map]; rfl
  have B := weld_one h' h (g := fun q => g (lns (can t q.2), q.1) * e (lns (can t q.2)))
    ((hg.comp ((measurable_lns.comp ((measurable_can t).comp measurable_snd)).prodMk measurable_fst)).mul (me.comp (measurable_lns.comp ((measurable_can t).comp measurable_snd)))) S' hf'
  have mL : ∀ t, Measurable fun r : RawChain HField => lns (can t (plainBeads 2 r)) := fun t => measurable_lns.comp (mc t)
  have mF : ∀ v : ℕ → HField → ℝ≥0∞, (∀ k, Measurable (v k)) → Measurable fun q : RawChain HField × RawChain HField =>
      g (lns (can t (plainBeads 2 q.1)), lns (can t' (plainBeads 2 q.2))) * e (lns (can t (plainBeads 2 q.1))) * tst v S' (can t' (plainBeads 2 q.2)) := fun v hv =>
    ((hg.comp (((mL t).comp measurable_fst).prodMk ((mL t').comp measurable_snd))).mul (me.comp ((mL t).comp measurable_fst))).mul
      ((measurable_tst hv S').comp ((mc t').comp measurable_snd))
  have C := (weld_swap h h' (mF f' hf')).trans (B.trans (weld_swap h h' (mF _ (measurable_kf W' hf'))).symm)
  refine Eq.trans ?_ (A.trans (Eq.trans ?_ (C.trans ?_)))
  · congr 1; funext r r'; ring
  · congr 1; funext r r'; show _ * _ * tst (kf W f) S _ = _; rw [he]; ring
  · congr 1; funext r r'; show _ = _ * (tst (kf W f) S _ * _); rw [he]; ring

/-- **Both sides of a cut.** -/
theorem cut_ci {M : Measure HField} {μ : Measure Curve} (H : CutIdentity M μ K K') (h : Fam K D s t W) (h' : Fam K' D' s' t' W')
    {g : Lns × Lns → ℝ≥0∞} (hg : Measurable g) (S S' : Finset ℕ) {f f' : ℕ → HField → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) (hf' : ∀ k, Measurable (f' k)) :
    ∫⁻ p, g (lns (can t (Cut.sides 2 p).1), lns (can t' (Cut.sides 2 p).2)) * (tst f S (can t (Cut.sides 2 p).1) * tst f' S' (can t' (Cut.sides 2 p).2)) ∂M.prod μ =
      ∫⁻ p, g (lns (can t (Cut.sides 2 p).1), lns (can t' (Cut.sides 2 p).2)) *
        (tst (kf W f) S (can t (Cut.sides 2 p).1) * tst (kf W' f') S' (can t' (Cut.sides 2 p).2)) ∂M.prod μ := by
  obtain ⟨-, c, -, -, hc⟩ := H
  have m1 : Measurable fun q : Chain (Bead 2) × Chain (Bead 2) => can t q.1 := (measurable_can t).comp measurable_fst
  have m2 : Measurable fun q : Chain (Bead 2) × Chain (Bead 2) => can t' q.2 := (measurable_can t').comp measurable_snd
  have mg := hg.comp ((measurable_lns.comp m1).prodMk (measurable_lns.comp m2))
  have a := hc (fun q => g (lns (can t q.1), lns (can t' q.2)) * (tst f S (can t q.1) * tst f' S' (can t' q.2)))
    (mg.mul (((measurable_tst hf S).comp m1).mul ((measurable_tst hf' S').comp m2)))
  have b := hc (fun q => g (lns (can t q.1), lns (can t' q.2)) * (tst (kf W f) S (can t q.1) * tst (kf W' f') S' (can t' q.2)))
    (mg.mul (((measurable_tst (measurable_kf W hf) S).comp m1).mul ((measurable_tst (measurable_kf W' hf') S').comp m2)))
  exact a.trans ((congrArg _ (weld_ci h h' hg S S' hf hf')).trans b.symm)

/-- Both sides are good. -/
theorem cut_good {M : Measure HField} {μ : Measure Curve} (H : CutIdentity M μ K K') (h : Fam K D s t W) (h' : Fam K' D' s' t' W') :
    ∀ᵐ p ∂M.prod μ, (Cut.sides 2 p).1 ∈ T0 t ∧ (Cut.sides 2 p).2 ∈ T0 t' := by
  obtain ⟨h1, c, -, -, hc⟩ := H
  have mA : MeasurableSet (T0 t ×ˢ T0 t') := (meas_T0 t).prod (meas_T0 t')
  have h3 := hc ((T0 t ×ˢ T0 t')ᶜ.indicator 1) (measurable_one.indicator mA.compl)
  have h4 : weldInt K K' (fun r r' => (T0 t ×ˢ T0 t')ᶜ.indicator (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞) (plainBeads 2 r, plainBeads 2 r')) = 0 := by
    unfold weldInt
    rw [← lintegral_zero (μ := volume.restrict (Ioi (0 : ℝ)))]
    refine lintegral_congr_ae ?_
    filter_upwards [h.ae_T (meas_T0 t) h.good, h'.ae_T (meas_T0 t') h'.good] with T a b
    refine (lintegral_congr_ae (a.mono fun r hr => ?_)).trans lintegral_zero
    refine (lintegral_congr_ae (b.mono fun r' hr' => ?_)).trans lintegral_zero
    exact indicator_of_notMem (notMem_compl_iff.2 (mk_mem_prod hr hr')) _
  rw [h4, mul_zero] at h3
  have h5 := (lintegral_eq_zero_iff' ((measurable_one.indicator mA.compl).comp_aemeasurable h1)).1 h3
  refine h5.mono fun p hp => ?_
  by_contra hn
  have : (T0 t ×ˢ T0 t')ᶜ.indicator (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞) (Cut.sides 2 p) = 1 := indicator_of_mem hn _
  exact one_ne_zero (this.symm.trans hp)
end

end CriticalFK.P467
