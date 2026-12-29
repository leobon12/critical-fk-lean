import CriticalFK.P291Piece
import CriticalFK.S41StatementsFirst
import CriticalFK.S41StatementsBeads
import MoT.S13KG
import MoT.S13C0E
import MoT.S13R3J
import CriticalFK.P281Height

/-! P291, part 6: the transfer. Under an identity of laws `CutIdentity M μ K K'` whose chains have, for every `T`, the total length
`T` on the trunk and beads in an invariant Borel set `G`, almost surely every list of the pieces has its beads in `G`, and the total
lengths on the two sides of the trunk are equal and finite. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P291
open S41

theorem measurable_len (s : Side) : Measurable (len 2 s) :=
  (Measure.measurable_coe (measurableSet_lt measurable_const (measurable_const_mul _))).comp (P88.measurable_halfLength 2)

theorem img_ne (s : Side) {O : Set ℝ} (hO : O ⊆ Ioi 0) : (fun x => s.sign * x) '' O ⊆ ({0}ᶜ : Set ℝ) := by
  rintro _ ⟨x, hx, rfl⟩
  exact mul_ne_zero (sgn_ne s) (ne_of_gt (hO hx))

theorem unit_ne : unit ≠ 0 := (ENNReal.ofReal_pos.2 (P281.scale_pos P149.local_chaos)).ne'

/-- Full support of the length of a bank. -/
theorem bank_full {h : HField} (H : Nice h) (s : Side) {O : Set ℝ} (hO : IsOpen O) (hn : O.Nonempty) (h0 : O ⊆ Ioi 0) : 0 < bank 2 h s O := by
  rw [bank_apply _ _ h0 hO.measurableSet]
  exact ENNReal.mul_pos unit_ne (H.full _ ((rf s).isOpenMap O hO) (hn.image _) (img_ne s h0)).ne'

/-- The length of a bank has no atoms. -/
theorem bank_atom {h : HField} (H : Nice h) (s : Side) (x : ℝ) : bank 2 h s {x} = 0 := by
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [bank_apply _ _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton, H.atom, mul_zero]
  · unfold S41.bank
    rw [Measure.restrict_apply (measurableSet_singleton x), singleton_inter_eq_empty.2 hx, measure_empty]

/-- An invariant Borel set of fine fields. -/
structure Inv (G : Set HField) : Prop where
  meas : MeasurableSet G
  nice : ∀ h ∈ G, Nice h
  dil : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G
  shift : ∀ (c : ℝ) h, IGBlueprint.shift h c ∈ G ↔ h ∈ G

theorem len_dil {h : HField} (H : Nice h) (s : Side) {a : ℝ} (ha : 0 < a) : len 2 s (chg 2 hWin (mulChart a) h) = len 2 s h := by
  have hs : s.ray ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0 => by
    rw [mem_singleton_iff.1 h0] at hx
    have : 0 < s.sign * 0 := hx
    simp at this
  have hm : MeasurableSet s.ray := measurableSet_lt measurable_const (measurable_const_mul _)
  have e : (fun x : ℝ => a * x) '' s.ray = s.ray := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show 0 < s.sign * (a * x)
      have : 0 < s.sign * x := hx
      nlinarith [mul_pos ha this]
    · intro hy
      refine ⟨a⁻¹ * y, ?_, mul_inv_cancel_left₀ ha.ne' y⟩
      show 0 < s.sign * (a⁻¹ * y)
      have : 0 < s.sign * y := hy
      nlinarith [mul_pos (inv_pos.2 ha) this]
  unfold len
  rw [lenM_two, lenM_two, Measure.smul_apply, Measure.smul_apply, (cr_dil H.cg ha).2 _ hs hm, e]

variable {G : Set HField}

/-! ## Functions of surfaces and of chains -/

/-- The length of a bank as a function of the surface, zero outside of `G`. -/
def lenB (hG : Inv G) (s : Side) : Bead 2 → ℝ≥0∞ := Quot.lift (fun p : Dec hWin 0 => G.indicator (len 2 s) p.1) (by
  rintro p _ ⟨a, ha, rfl⟩
  show G.indicator (len 2 s) p.1 = G.indicator (len 2 s) (chg 2 hWin (mulChart a) p.1)
  by_cases h : p.1 ∈ G
  · rw [indicator_of_mem h, indicator_of_mem ((hG.dil a ha _).2 h), len_dil (hG.nice _ h) s ha]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((hG.dil a ha _).1 h')])

theorem lenB_of (hG : Inv G) (s : Side) {h : HField} (hh : h ∈ G) : lenB hG s (Bead.of 2 h) = len 2 s h :=
  indicator_of_mem (f := len 2 s) hh

theorem measurable_lenB (hG : Inv G) (s : Side) : Measurable (lenB hG s) := fun B hB =>
  (show MeasurableSet ((fun p : Dec hWin 0 => G.indicator (len 2 s) p.1) ⁻¹' B) from
    ((measurable_len s).indicator hG.meas).comp measurable_fst hB)

theorem tsum_same {X : Type} (g : X → ℝ≥0∞) {r r' : RawChain X} (h : SameChain r r') :
    ∑' n, (r n).elim 0 (fun p => g p.2) = ∑' n, (r' n).elim 0 fun p => g p.2 := by
  obtain ⟨e, h1, -⟩ := h
  have hs : ∀ t : RawChain X, ∑' n, (t n).elim 0 (fun p => g p.2) = ∑' n : {n // (t n).isSome}, g ((t n).get n.2).2 := fun t => by
    have h2 := tsum_subtype_eq_of_support_subset (s := {n | (t n).isSome}) (f := fun n => (t n).elim 0 fun p => g p.2) fun n hn => by
      show (t n).isSome
      cases h : t n with
      | none => exact absurd (by simp [h]) (Function.mem_support.1 hn)
      | some p => rfl
    rw [← h2]
    refine tsum_congr fun n => ?_
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (show (t n).isSome from n.2)
    have : (t n).get n.2 = p := Option.get_of_eq_some _ hp
    rw [this, hp]; rfl
  rw [hs, hs, ← e.tsum_eq fun n : {n // (r' n).isSome} => g ((r' n).get n.2).2]
  exact tsum_congr fun n => by rw [h1 n]

/-- The total length of a chain of surfaces. -/
def tot (hG : Inv G) (s : Side) : Chain (Bead 2) → ℝ≥0∞ :=
  Quotient.lift (fun r : RawChain (Bead 2) => ∑' n, (r n).elim 0 fun p => lenB hG s p.2) fun _ _ h => tsum_same _ h

theorem measurable_tot (hG : Inv G) (s : Side) : Measurable (tot hG s) := fun B hB => by
  show MeasurableSet ((fun r : RawChain (Bead 2) => ∑' n, (r n).elim 0 fun p => lenB hG s p.2) ⁻¹' B)
  refine (Measurable.tsum fun n => ?_) hB
  exact (S04J0.measurable_elim (0 : ℝ≥0∞) ((measurable_lenB hG s).comp measurable_snd)).comp (measurable_pi_apply n)

/-- All beads are in `G`. -/
def allIn (G : Set HField) : Set (Chain (Bead 2)) := (S13K.someEntry (S13K.coreBead 2 Gᶜ))ᶜ

theorem measurable_allIn (hG : Inv G) : MeasurableSet (allIn G) :=
  (S13K.measurableSet_someEntry (S13K.measurableSet_coreBead 2 hG.meas.compl)).compl

theorem mem_allIn (hG : Inv G) (r : RawChain HField) : plainBeads 2 r ∈ allIn G ↔ ∀ n p, r n = some p → p.2 ∈ G := by
  have hc : ∀ h : HField, Bead.of 2 h ∈ S13K.coreBead 2 Gᶜ ↔ h ∉ G := fun h =>
    S13K.core_iff (A := Gᶜ) fun t ht => not_congr (hG.dil t ht h)
  show ¬ (∃ n p, r.map (Bead.of 2) n = some p ∧ p.2 ∈ S13K.coreBead 2 Gᶜ) ↔ _
  constructor
  · intro H n p hp
    by_contra h
    exact H ⟨n, (p.1, Bead.of 2 p.2), by simp [RawChain.map, hp], (hc _).2 h⟩
  · rintro H ⟨n, q, hq, h⟩
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (show (r n).map (fun p => (p.1, Bead.of 2 p.2)) = some q from hq)
    exact (hc _).1 h (H n p hp)

theorem tot_eq (hG : Inv G) (s : Side) {r : RawChain HField} (h : ∀ n p, r n = some p → p.2 ∈ G) :
    tot hG s (plainBeads 2 r) = chainLen 2 s r := by
  show ∑' n, (r.map (Bead.of 2) n).elim 0 (fun p => lenB hG s p.2) = _
  unfold chainLen
  refine tsum_congr fun n => ?_
  cases e : r n with
  | none => simp [RawChain.map, e]
  | some p => simp only [RawChain.map, e, Option.map_some, Option.elim_some]; exact lenB_of hG s (h n p e)

/-- The good pairs of chains. -/
def ok (hG : Inv G) : Set (Chain (Bead 2) × Chain (Bead 2)) :=
  {q | q.1 ∈ allIn G ∧ q.2 ∈ allIn G ∧ tot hG .right q.1 = tot hG .left q.2 ∧ tot hG .right q.1 < ⊤}

theorem measurable_ok (hG : Inv G) : MeasurableSet (ok hG) := by
  have m1 : Measurable fun q : Chain (Bead 2) × Chain (Bead 2) => tot hG .right q.1 := (measurable_tot hG .right).comp measurable_fst
  have m2 : Measurable fun q : Chain (Bead 2) × Chain (Bead 2) => tot hG .left q.2 := (measurable_tot hG .left).comp measurable_snd
  exact (measurable_fst (measurable_allIn hG)).inter ((measurable_snd (measurable_allIn hG)).inter
    ((measurableSet_eq_fun m1 m2).inter (measurableSet_lt m1 measurable_const)))

/-- What the chains need: beads in `G`, and the length `T` on the trunk. -/
def TrunkLen (G : Set HField) (s : Side) (K : ℝ → Measure (RawChain HField)) : Prop :=
  ∀ T, 0 < T → ∀ᵐ r ∂K T, (∀ n p, r n = some p → p.2 ∈ G) ∧ chainLen 2 s r = ENNReal.ofReal T

/-- **The transfer to the cut**, for the chains of surfaces. -/
theorem sides_ok {M : Measure HField} {μ : Measure Curve} {K K' : ℝ → Measure (RawChain HField)} (hG : Inv G) (H : CutIdentity M μ K K')
    (hK : TrunkLen G .right K) (hK' : TrunkLen G .left K') : ∀ᵐ p ∂M.prod μ, Cut.sides 2 p ∈ ok hG := by
  obtain ⟨h1, c, -, -, h2⟩ := H
  have hm : Measurable ((ok hG)ᶜ.indicator (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞)) := measurable_one.indicator (measurable_ok hG).compl
  have h3 := h2 _ hm
  have h4 : weldInt K K' (fun r r' => (ok hG)ᶜ.indicator (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞) (plainBeads 2 r, plainBeads 2 r')) = 0 := by
    unfold weldInt
    rw [← lintegral_zero (μ := volume.restrict (Ioi (0 : ℝ)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
    refine (lintegral_congr_ae ((hK T hT).mono fun r hr => ?_)).trans lintegral_zero
    refine (lintegral_congr_ae ((hK' T hT).mono fun r' hr' => ?_)).trans lintegral_zero
    have hq : (plainBeads 2 r, plainBeads 2 r') ∈ ok hG := by
      refine ⟨(mem_allIn hG r).2 hr.1, (mem_allIn hG r').2 hr'.1, ?_, ?_⟩
      · show tot hG .right (plainBeads 2 r) = tot hG .left (plainBeads 2 r')
        rw [tot_eq hG _ hr.1, tot_eq hG _ hr'.1, hr.2, hr'.2]
      · show tot hG .right (plainBeads 2 r) < ⊤
        rw [tot_eq hG _ hr.1, hr.2]; exact ENNReal.ofReal_lt_top
    exact indicator_of_notMem (notMem_compl_iff.2 hq) _
  rw [h4, mul_zero] at h3
  filter_upwards [(lintegral_eq_zero_iff' (hm.comp_aemeasurable h1)).1 h3] with p hp
  by_contra h
  have : (ok hG)ᶜ.indicator (1 : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞) (Cut.sides 2 p) = 0 := hp
  rw [indicator_of_mem (mem_compl h)] at this
  exact one_ne_zero this

/-! ## Every list -/

/-- Every list of the pieces gives the chain `Cut.side`. -/
theorem side_eq {p : Cut} (hc : Good p.2) {d : Side → CutData} (hd : S41.IsCut 2 p.raw d) (s : Side) :
    p.side 2 s = plainBeads 2 (d s).out := by
  have H : ∃ e : CutData, e.Of 2 half (walls (sideOf s)) p.raw := ⟨d s, hd s⟩
  unfold Cut.side sector cut
  rw [dite_eq_left H]
  refine S13C0.list_unique (V := hWin) (fun z hz => ?_) (fun i l h c hi => ?_) H.choose_spec (hd s)
  · exact hz
  · have e : c = fun _ => p.2 := by
      unfold Cut.raw RawChain.single at hi
      split_ifs at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      exact hi.2.2.symm
    rw [e]; exact S13R3.wl_good hc s

/-- What holds almost surely for every list of the pieces. -/
def Even (G : Set HField) (p : Cut) : Prop := ∀ d, S41.IsCut 2 p.raw d →
  (∀ s n q, (d s).out n = some q → q.2 ∈ G) ∧ chainLen 2 .right (d .left).out = chainLen 2 .left (d .right).out ∧
    chainLen 2 .right (d .left).out < ⊤

theorem even_of (hG : Inv G) {p : Cut} (hc : Good p.2) (h : Cut.sides 2 p ∈ ok hG) : Even G p := fun d hd => by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Cut.sides] at h1 h2 h3 h4
  rw [side_eq hc hd] at h1 h3 h4
  rw [side_eq hc hd] at h2 h3
  have k1 := (mem_allIn hG _).1 h1
  have k2 := (mem_allIn hG _).1 h2
  rw [tot_eq hG _ k1] at h3 h4
  rw [tot_eq hG _ k2] at h3
  exact ⟨fun s => by cases s; exacts [k1, k2], h3, h4⟩

/-! ## The chains of weight 1 -/

theorem sigma_three : SigmaFinite (beadLaw 2 ((2 : ℝ) ^ 2 - 1)) := by
  have hc : 0 < wedgeDrift 2 ((2 : ℝ) ^ 2 - 1) := by norm_num [wedgeDrift]
  have h := SRO3.sigmaFinite_bead 2 hc
  have e : beadLaw 2 ((2 : ℝ) ^ 2 - 1) = (Real.toNNReal (wedgeDrift 2 ((2 : ℝ) ^ 2 - 1)))⁻¹ • beadMeasure 2 (wedgeDrift 2 ((2 : ℝ) ^ 2 - 1)) := by
    rw [show beadMeasure 2 (wedgeDrift 2 ((2 : ℝ) ^ 2 - 1)) = _ from diskField_eq hc.le]
    ext A _
    simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def]
    rw [← mul_assoc, ENNReal.coe_inv (Real.toNNReal_pos.2 hc).ne',
      show ((wedgeDrift 2 ((2 : ℝ) ^ 2 - 1)).toNNReal : ℝ≥0∞) = ENNReal.ofReal _ from rfl,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [e]; infer_instance

theorem measurable_param {X Y Z : Type} [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] [MeasurableSpace Z] {f : X × Y → Z}
    (hf : Measurable f) : Measurable fun q : Option X × Y => q.1.map fun x => f (x, q.2) := by
  have h1 : Measurable fun o : Option X => o.elim default id := S04J0.measurable_elim default measurable_id
  have h2 : Measurable fun o : Option X => o.elim False fun _ => True := S04J0.measurable_elim False measurable_const
  have h3 : MeasurableSet {q : Option X × Y | q.1.elim False fun _ => True} := measurableSet_setOfPred.2 (h2.comp measurable_fst)
  have e : (fun q : Option X × Y => q.1.map fun x => f (x, q.2)) =
      fun q => if q.1.elim False (fun _ => True) then some (f (q.1.elim default id, q.2)) else none := by
    funext ⟨o, y⟩
    cases o <;> simp
  rw [e]
  exact Measurable.ite h3 (measurable_some.comp (hf.comp ((h1.comp measurable_fst).prodMk measurable_snd))) measurable_const

theorem measurable_lab {X : Type} [MeasurableSpace X] (n : ℕ) : Measurable fun r : RawChain X => lab r n := by
  have e : (fun r : RawChain X => lab r n) = (fun o : Option (ℝ × X) => o.elim 0 Prod.fst) ∘ fun r => r n := by
    funext r; simp only [lab, Function.comp]; cases r n <;> rfl
  rw [e]
  exact (S04J0.measurable_elim (0 : ℝ) measurable_fst).comp (measurable_pi_apply n)

theorem measurable_chainLen (s : Side) : Measurable (chainLen 2 s) :=
  Measurable.tsum fun n => (S04J0.measurable_elim (0 : ℝ≥0∞) ((measurable_len s).comp measurable_snd)).comp (measurable_pi_apply n)

/-- The scaling of the chain is a measurable map. -/
theorem measurable_scaled (s : Side) (T : ℝ) : Measurable fun r : RawChain HField => setChainLen 2 s T (upTo 1 r) := by
  have h1 : Measurable fun r : RawChain HField => upTo 1 r :=
    measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_le (measurable_lab n) measurable_const) (measurable_pi_apply n) measurable_const
  have h2 : Measurable fun r : RawChain HField => 2 / 2 * Real.log (T / (chainLen 2 s r).toReal) :=
    measurable_const.mul (Real.measurable_log.comp (measurable_const.div (measurable_chainLen s).ennreal_toReal))
  have h3 : Measurable (setChainLen 2 s T) := measurable_pi_iff.2 fun n => by
    have h4 : Measurable fun q : (ℝ × HField) × ℝ => (q.1.1, IGBlueprint.shift q.1.2 q.2) :=
      measurable_fst.fst.prodMk (measurable_sh.comp (measurable_fst.snd.prodMk measurable_snd))
    exact (measurable_param h4).comp ((measurable_pi_apply n).prodMk h2)
  exact h3.comp h1

theorem near_two : Near 2 := ⟨by rw [Real.sqrt_lt' (by norm_num)]; norm_num, le_rfl⟩
theorem weight_two : chainWeight 2 = 1 := by norm_num [chainWeight]

/-- **The chains `D_1(·,T)`** have beads in `G` and the length `T`. -/
theorem trunk_one (h3 : Q3_chain) (hG : Inv G) (ha : ∀ᵐ h ∂beadLaw 2 3, h ∈ G) (s : Side) : TrunkLen G s (chainBy 2 1 s) := fun T hT => by
  have h1 := ((h3 2 near_two).2.2.1 s T hT).2.2
  rw [weight_two] at h1
  have h2 : ∀ᵐ r ∂chainBy 2 1 s T, ∀ n p, r n = some p → p.2 ∈ G := by
    have : SigmaFinite (beadLaw 2 ((2 : ℝ) ^ 2 - 1)) := sigma_three
    have h4 : ∀ᵐ r ∂chainLaw 2 1, ∀ n q, r n = some q → q.2 ∈ G := by
      unfold chainLaw
      refine S08L.ae_poissonSeq (Measure.quasiMeasurePreserving_snd.ae ?_)
      rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num]; exact ha
    unfold chainBy
    refine Measure.ae_smul_measure ?_ _
    have hS : MeasurableSet {r : RawChain HField | ∀ n p, r n = some p → p.2 ∈ G} := by
      have : {r : RawChain HField | ∀ n p, r n = some p → p.2 ∈ G} = plainBeads 2 ⁻¹' allIn G := by
        ext r; exact (mem_allIn hG r).symm
      rw [this]; exact measurable_plainBeads 2 (measurable_allIn hG)
    refine (ae_map_iff (measurable_scaled s T).aemeasurable hS).2 ((withDensity_absolutelyContinuous _ _).ae_le (h4.mono fun r hr n p hp => ?_))
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 (show ((upTo 1 r) n).map (fun q => (q.1, IGBlueprint.shift q.2 _)) = some p from hp)
    refine (hG.shift _ _).2 (hr n q ?_)
    unfold upTo at hq
    split_ifs at hq
    exact hq
  filter_upwards [h1, h2] with r k1 k2 using ⟨k2, k1.2⟩

end CriticalFK.P291
