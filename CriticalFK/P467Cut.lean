import CriticalFK.P467Row
import CriticalFK.P467CI
import CriticalFK.P286Scaling
import CriticalFK.P289Line
import MoT.S28C3A
import Mathlib.Probability.Independence.Integration
import IGBlueprint.Lib.N8_1FinMart

/-! P467, part 11: **one cut with the auxiliary field**. Given the lengths of all pieces of both sides, the pieces with the two fields in them are independent,
with the laws `kd W b`: bead of weight `W` with these lengths in the canonical chart, and an independent field with the data `b`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

/-- The law of a piece with the lengths `p`. -/
def kd (W : ℝ) (b : Steps) (p : ℝ × ℝ) : Measure Duo := ((kb W p).map nrm).prod b.law

/-- The auxiliary field in the pieces of the line `c`. -/
def PF (pd : Side → Steps) (c : Curve) (K : Measure HField) : Prop :=
  IsProbabilityMeasure K ∧ (∀ s p, PieceAt s c p → HasLawOn K (psiIn p) (pd s).law) ∧
  ∀ (n : ℕ) (s : Fin n → Side) (p : Fin n → Piece), (∀ i, PieceAt (s i) c (p i)) → Function.Injective (fun i => (p i).U) → iIndepFun (fun i => psiIn (p i)) K

/-- What one cut needs. -/
structure OneCut (M : Measure HField) (P : Measure HField) (L : HField → Curve) (pd : Side → Steps) (t : Side → Side) (W : Side → ℝ) : Prop where
  sf : SFinite M
  pr : IsProbabilityMeasure P
  mL : Measurable L
  gc : ∀ᵐ c ∂P.map L, c ∈ Gc
  cond : Conditional P L id (PF pd)
  bp : ∀ s, IsProbabilityMeasure (pd s).law
  cut : ∃ K K' D D', CutIdentity M (P.map L) K K' ∧ Fam K D .right (t .left) (W .left) ∧ Fam K' D' .left (t .right) (W .right)

/-- The lengths of a list of pairs. -/
def lnsD (r : RawChain Duo) : Lns := r.map fun y => sideLens 2 y.1
theorem measurable_lnsD : Measurable lnsD := RawChain.measurable_map (measurable_sl.comp measurable_fst)

variable {M : Measure HField} {P : Measure HField} {L : HField → Curve} {pd : Side → Steps} {t : Side → Side} {W : Side → ℝ}

/-- The lists of a pair `(h, ψ)`. -/
def rw' (L : HField → Curve) (t : Side → Side) (x : Duo) (s : Side) : RawChain Duo := row s (t s) (x, L x.2)

theorem sel_side {α : Type} (a : Side → α) (s : Side) : s.select (a .left) (a .right) = a s := by cases s <;> rfl

/-- Almost every line cuts well. -/
theorem OneCut.good (h : OneCut M P L pd t W) : ∀ᵐ q ∂M.prod (P.map L), q.2 ∈ Gc ∧ ∀ s, Cut.side 2 s q ∈ T0 (t s) := by
  obtain ⟨K, K', D, D', hc, f, f'⟩ := h.cut
  have := h.sf
  have := h.pr
  filter_upwards [cut_good hc f f', (Measure.quasiMeasurePreserving_snd (μ := M) (ν := P.map L)).ae h.gc] with q h1 h2
  refine ⟨h2, fun s => ?_⟩
  cases s
  exacts [h1.1, h1.2]

/-- The product over a set of pieces of both sides. -/
theorem prod_sides (S : Finset (Side × ℕ)) (a : Side × ℕ → ℝ≥0∞) : ∏ i ∈ S, a i = (∏ k ∈ (S.filter fun i => i.1 = .left).image Prod.snd, a (.left, k)) *
    ∏ k ∈ (S.filter fun i => i.1 = .right).image Prod.snd, a (.right, k) := by
  have key : ∀ s : Side, ∏ k ∈ (S.filter fun i => i.1 = s).image Prod.snd, a (s, k) = ∏ i ∈ S.filter (fun i => i.1 = s), a i := fun s => by
    rw [Finset.prod_image fun i hi j hj h => Prod.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm) h]
    exact Finset.prod_congr rfl fun i hi => by rw [← (Finset.mem_filter.1 hi).2]
  rw [key, key, ← Finset.prod_filter_mul_prod_filter_not S fun i => i.1 = .left]
  congr 1
  refine Finset.prod_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
  cases i.1 <;> simp

theorem side_uniq {c : Curve} (hc : Good c) {s s' : Side} {p q : Piece} (hp : PieceAt s c p) (hq : PieceAt s' c q) (hU : p.U = q.U) : s = s' := by
  obtain ⟨k, hk, -, e, -⟩ := P289.pocket_of_piece hc hp
  have h1 := (S28C3.outer_pocket hk).1 ((S28C3.outer_iff_piece hc).2 ⟨p, hp, e.symm⟩)
  have h2 := (S28C3.outer_pocket hk).1 ((S28C3.outer_iff_piece hc).2 ⟨q, hq, hU.symm.trans e.symm⟩)
  exact h1.symm.trans h2

/-- The integral over ψ for a fixed surface and a fixed line. -/
theorem fixed_cut {c : Curve} (hc : c ∈ Gc) {h : HField} (hT : ∀ s, Cut.side 2 s (h, c) ∈ T0 (t s))
    {K : Measure HField} (hK : PF pd c K) (S : Finset (Side × ℕ)) {F : Side × ℕ → Duo → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    ∫⁻ ψ, ∏ i ∈ S, (row i.1 (t i.1) ((h, ψ), c) i.2).elim 1 (fun q => F i q.2) ∂K =
      ∏ i ∈ S, (can (t i.1) (Cut.side 2 i.1 (h, c)) i.2).elim 1 fun q => ∫⁻ ψ, F i (q.2, ψ) ∂(pd i.1).law := by
  choose e e1 e2 e3 e4 e5 using fun s => row_spec (t := t s) hc (hT s)
  have := hK.1
  -- only the pieces which exist
  let S' := S.filter fun i => ((e i.1).out i.2).isSome
  have r1 : ∀ (a : Side × ℕ → ℝ≥0∞), (∀ i, ((e i.1).out i.2) = none → a i = 1) → ∏ i ∈ S, a i = ∏ i ∈ S', a i := fun a ha => by
    refine (Finset.prod_filter_of_ne fun i _ hi => ?_).symm
    cases ho : (e i.1).out i.2 with
    | none => exact absurd (ha i ho) hi
    | some _ => rfl
  let X : Side × ℕ → HField := fun i => fieldAt (e i.1).out i.2
  have xe : ∀ i ∈ S', ∃ l, (e i.1).out i.2 = some (l, X i) := fun i hi => by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hi).2
    exact ⟨q.1, by rw [hq]; simp [X, fieldAt, hq]⟩
  have l1 : ∀ ψ, ∏ i ∈ S, (row i.1 (t i.1) ((h, ψ), c) i.2).elim 1 (fun q => F i q.2) = ∏ i ∈ S', F i (X i, psiIn ((e i.1).piece i.2) ψ) := fun ψ => by
    rw [r1 _ fun i hi => by rw [e3]; simp [duos, hi]]
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨l, hl⟩ := xe i hi
    rw [e3]; simp [duos, hl]
  have l2 : ∏ i ∈ S, (can (t i.1) (Cut.side 2 i.1 (h, c)) i.2).elim 1 (fun q => ∫⁻ ψ, F i (q.2, ψ) ∂(pd i.1).law) = ∏ i ∈ S', ∫⁻ ψ, F i (X i, ψ) ∂(pd i.1).law := by
    rw [r1 _ fun i hi => by rw [e4, hi]; rfl]
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨l, hl⟩ := xe i hi
    rw [e4, hl]; rfl
  simp only [l1]
  rw [l2]
  have hp : ∀ i ∈ S', PieceAt i.1 c ((e i.1).piece i.2) := fun i hi => by
    obtain ⟨l, hl⟩ := xe i hi
    exact ((e1 i.1 0).entry hl).2.1
  -- the domains are different
  have hd : ∀ i ∈ S', ∀ j ∈ S', ((e i.1).piece i.2).U = ((e j.1).piece j.2).U → i = j := fun i hi j hj hU => by
    obtain ⟨l, hl⟩ := xe i hi
    obtain ⟨l', hl'⟩ := xe j hj
    have hs : i.1 = j.1 := by
      by_contra hs
      exact hs (side_uniq (good_Gc hc) (hp i hi) (hp j hj) hU)
    obtain ⟨s, k⟩ := i
    obtain ⟨s', k'⟩ := j
    obtain rfl : s = s' := hs
    exact Prod.ext rfl ((e1 s 0).inj hl hl' hU)
  let ε := S'.equivFin.symm
  have hi := hK.2.2 S'.card (fun j => (ε j).1.1) (fun j => (e (ε j).1.1).piece (ε j).1.2) (fun j => hp _ (ε j).2) fun j j' h =>
    ε.injective (Subtype.ext (hd _ (ε j).2 _ (ε j').2 h))
  have ml : ∀ j : Fin S'.card, HasLawOn K (psiIn ((e (ε j).1.1).piece (ε j).1.2)) (pd (ε j).1.1).law := fun j => hK.2.1 _ _ (hp _ (ε j).2)
  have mf : ∀ i, Measurable fun ψ : HField => F i (X i, ψ) := fun i => (hF i).comp (measurable_const.prodMk measurable_id)
  have q1 : ∀ a : Side × ℕ → ℝ≥0∞, ∏ i ∈ S', a i = ∏ j : Fin S'.card, a (ε j).1 := fun a => by
    rw [← Finset.prod_coe_sort S', ← ε.prod_comp fun i => a i.1]
  simp only [q1]
  have hi2 := hi.comp (fun j ψ => F (ε j).1 (X (ε j).1, ψ)) fun j => mf _
  have mp : ∀ j : Fin S'.card, Measurable (psiIn ((e (ε j).1.1).piece (ε j).1.2)) := fun j => by
    have := measurable_chg 0 (P286.conf_piece (hp _ (ε j).2))
    rwa [show (chg 0 hWin (localCoord ((e (ε j).1.1).piece (ε j).1.2).F) : HField → HField) = psiIn _ from funext fun ψ => chg_zero _ ψ] at this
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi2 fun j => (mf _).comp (mp j)).trans ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← (ml j).2, lintegral_map' (mf _).aemeasurable (ml j).1]; rfl

/-- A test of lists of surfaces, both sides. -/
def two (t : Side → Side) (g : (Side → Lns) → ℝ≥0∞) (S : Finset (Side × ℕ)) (f : Side × ℕ → HField → ℝ≥0∞) (q : Cut) : ℝ≥0∞ :=
  g (fun s => lns (can (t s) (Cut.side 2 s q))) * ∏ i ∈ S, (can (t i.1) (Cut.side 2 i.1 q) i.2).elim 1 fun p => f i p.2

theorem two_eq (g : (Side → Lns) → ℝ≥0∞) (S : Finset (Side × ℕ)) (f : Side × ℕ → HField → ℝ≥0∞) (q : Cut) : two t g S f q =
    (fun l : Lns × Lns => g fun s => s.select l.1 l.2) (lns (can (t .left) (Cut.sides 2 q).1), lns (can (t .right) (Cut.sides 2 q).2)) *
      (tst (fun k => f (.left, k)) ((S.filter fun i => i.1 = .left).image Prod.snd) (can (t .left) (Cut.sides 2 q).1) *
        tst (fun k => f (.right, k)) ((S.filter fun i => i.1 = .right).image Prod.snd) (can (t .right) (Cut.sides 2 q).2)) := by
  unfold two
  rw [prod_sides]
  congr 1
  refine congrArg g (funext fun s => ?_)
  cases s <;> rfl

theorem measurable_select : Measurable fun l : Lns × Lns => fun s : Side => s.select l.1 l.2 :=
  measurable_pi_iff.2 fun s => by cases s; exacts [measurable_fst, measurable_snd]

theorem mean_kd (W : ℝ) (b : Steps) [SFinite b.law] {F : Duo → ℝ≥0∞} (hF : Measurable F) (p : ℝ × ℝ) :
    ∫⁻ h, ∫⁻ ψ, F (nrm h, ψ) ∂b.law ∂kb W p = ∫⁻ y, F y ∂kd W b p := by
  unfold kd
  rw [lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' measurable_nrm]

theorem measurable_kd (W : ℝ) (b : Steps) [IsProbabilityMeasure b.law] : Measurable (kd W b) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have e : (fun p => kd W b p B) = fun p => ∫⁻ h, ∫⁻ ψ, B.indicator 1 (nrm h, ψ) ∂b.law ∂kb W p := funext fun p => by
    rw [mean_kd W b (measurable_one.indicator hB), lintegral_indicator_one hB]
  rw [e]
  exact (Measure.measurable_lintegral ((measurable_one.indicator hB).lintegral_prod_right'.comp measurable_nrm)).comp (kb W).measurable

instance (W : ℝ) (b : Steps) [IsProbabilityMeasure b.law] (p : ℝ × ℝ) : IsProbabilityMeasure (kd W b p) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := kb W p) measurable_nrm.aemeasurable).2 inferInstance
  unfold kd; infer_instance

/-- A test of the lists of pairs. -/
def tw (L : HField → Curve) (t : Side → Side) (g : (Side → Lns) → ℝ≥0∞) (S : Finset (Side × ℕ)) (F : Side × ℕ → Duo → ℝ≥0∞) (x : Duo) : ℝ≥0∞ :=
  g (fun s => lnsD (rw' L t x s)) * ∏ i ∈ S, (rw' L t x i.1 i.2).elim 1 fun p => F i p.2

/-- The same with the line as a second variable. -/
def twc (t : Side → Side) (g : (Side → Lns) → ℝ≥0∞) (S : Finset (Side × ℕ)) (F : Side × ℕ → Duo → ℝ≥0∞) (z : Duo × Curve) : ℝ≥0∞ :=
  g (fun s => lnsD (row s (t s) z)) * ∏ i ∈ S, (row i.1 (t i.1) z i.2).elim 1 fun p => F i p.2

section
attribute [local irreducible] row can lns lnsD

theorem measurable_twc (t : Side → Side) {g : (Side → Lns) → ℝ≥0∞} (hg : Measurable g) (S : Finset (Side × ℕ)) {F : Side × ℕ → Duo → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    Measurable (twc t g S F) := by
  have mr : ∀ s, Measurable fun x : Duo × Curve => row s (t s) x := fun s => measurable_row s (t s)
  have mΛ : Measurable fun x : Duo × Curve => (fun s => lnsD (row s (t s) x) : Side → Lns) := measurable_pi_iff.2 fun s => measurable_lnsD.comp (mr s)
  have m2 : ∀ i : Side × ℕ, Measurable fun x : Duo × Curve => (row i.1 (t i.1) x i.2).elim 1 fun p => F i p.2 := fun i =>
    (S04J0.measurable_elim (1 : ℝ≥0∞) ((hF i).comp measurable_snd)).comp ((measurable_pi_apply i.2).comp (mr i.1))
  exact (hg.comp mΛ).mul (Finset.measurable_fun_prod _ fun i _ => m2 i)

theorem OneCut.aem (h : OneCut M P L pd t W) {g : (Side → Lns) → ℝ≥0∞} (hg : Measurable g) (S : Finset (Side × ℕ)) {f : Side × ℕ → HField → ℝ≥0∞} (mf : ∀ i, Measurable (f i)) :
    AEMeasurable (two t g S f) (M.prod (P.map L)) := by
  obtain ⟨K, K', D, D', hc, -⟩ := h.cut
  have hc1 := hc.1
  rw [show two t g S f = _ from funext fun q => two_eq g S _ q]
  have m1 : AEMeasurable (fun q => can (t .left) (Cut.sides 2 q).1) (M.prod (P.map L)) := (measurable_can _).comp_aemeasurable (measurable_fst.comp_aemeasurable hc1)
  have m2 : AEMeasurable (fun q => can (t .right) (Cut.sides 2 q).2) (M.prod (P.map L)) := (measurable_can _).comp_aemeasurable (measurable_snd.comp_aemeasurable hc1)
  have a1 : AEMeasurable (fun q => (lns (can (t .left) (Cut.sides 2 q).1), lns (can (t .right) (Cut.sides 2 q).2))) (M.prod (P.map L)) :=
    (measurable_lns.comp_aemeasurable m1).prodMk (measurable_lns.comp_aemeasurable m2)
  have a2 := (hg.comp measurable_select).comp_aemeasurable a1
  have b1 := (measurable_tst (fun k => mf (.left, k)) ((S.filter fun i => i.1 = .left).image Prod.snd)).comp_aemeasurable m1
  have b2 := (measurable_tst (fun k => mf (.right, k)) ((S.filter fun i => i.1 = .right).image Prod.snd)).comp_aemeasurable m2
  exact a2.mul (b1.mul b2)

theorem lns_eq {e : CutData} (ψ : HField) : lnsD (duos e ψ) = lns e.out := by
  unfold lnsD lns
  funext m
  show ((e.out m).map _).map _ = (e.out m).map _
  cases e.out m <;> rfl

/-- For a fixed surface. -/
theorem fixed_all (h : OneCut M P L pd t W) {g : (Side → Lns) → ℝ≥0∞} (S : Finset (Side × ℕ)) {F : Side × ℕ → Duo → ℝ≥0∞} (hF : ∀ i, Measurable (F i))
    {c : Curve} (hc : c ∈ Gc) {y : HField} (hT : ∀ s, Cut.side 2 s (y, c) ∈ T0 (t s)) {K : Measure HField} (hK : PF pd c K) :
    ∫⁻ ψ, twc t g S F ((y, ψ), c) ∂K = two t g S (fun i h => ∫⁻ ψ, F i (h, ψ) ∂(pd i.1).law) (y, c) := by
  have h4 : ∀ ψ, g (fun s => lnsD (row s (t s) ((y, ψ), c))) = g fun s => lns (can (t s) (Cut.side 2 s (y, c))) := fun ψ => by
    refine congrArg g (funext fun s => ?_)
    obtain ⟨e, -, -, e3, e4, -⟩ := row_spec (t := t s) hc (hT s)
    rw [e3, e4, lns_eq]
  have m5 : Measurable fun ψ : HField => ∏ i ∈ S, (row i.1 (t i.1) ((y, ψ), c) i.2).elim 1 fun p => F i p.2 := by
    have := (measurable_twc t (g := fun _ => 1) measurable_const S hF).comp (show Measurable fun ψ : HField => ((y, ψ), c) from (measurable_const.prodMk measurable_id).prodMk measurable_const)
    have e : (twc t (fun _ => 1) S F ∘ fun ψ : HField => ((y, ψ), c)) = fun ψ => ∏ i ∈ S, (row i.1 (t i.1) ((y, ψ), c) i.2).elim 1 fun p => F i p.2 :=
      funext fun ψ => one_mul _
    rwa [e] at this
  unfold twc
  simp only [h4]
  rw [lintegral_const_mul _ m5, fixed_cut hc hT hK S hF]
  rfl

/-- The integral over the auxiliary field. -/
theorem OneCut.psi (h : OneCut M P L pd t W) {g : (Side → Lns) → ℝ≥0∞} (hg : Measurable g) (S : Finset (Side × ℕ)) {F : Side × ℕ → Duo → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    ∫⁻ x, tw L t g S F x ∂M.prod P = ∫⁻ q, two t g S (fun i h => ∫⁻ ψ, F i (h, ψ) ∂(pd i.1).law) q ∂M.prod (P.map L) := by
  have := h.sf
  have := h.pr
  have := h.bp
  have mL := h.mL
  have mΦ := measurable_twc t hg S hF
  have mx : Measurable fun x : Duo => (x, L x.2) := measurable_id.prodMk (mL.comp measurable_snd)
  have a1 := h.aem hg S (f := fun i h => ∫⁻ ψ, F i (h, ψ) ∂(pd i.1).law) fun i => (hF i).lintegral_prod_right'
  show ∫⁻ x : Duo, twc t g S F (x, L x.2) ∂M.prod P = _
  refine (lintegral_prod (fun x : Duo => twc t g S F (x, L x.2)) (mΦ.comp mx).aemeasurable).trans (Eq.trans ?_ (lintegral_prod _ a1).symm)
  obtain ⟨K, hK, hP⟩ := h.cond
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h.good, Measure.ae_ae_of_ae_prod a1.ae_eq_mk] with y hy a3
  have a2 : AEMeasurable (fun c => two t g S (fun i h => ∫⁻ ψ, F i (h, ψ) ∂(pd i.1).law) (y, c)) (P.map L) :=
    ⟨fun c => a1.mk _ (y, c), a1.measurable_mk.comp (measurable_const.prodMk measurable_id), a3⟩
  let Λ : Curve × HField → ℝ≥0∞ := fun z => twc t g S F ((y, z.2), z.1)
  have m3 : Measurable Λ := mΦ.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  have e := (Lib.N8_1Fin.given_lint hK (Λ := Λ) (m3.comp (mL.prodMk measurable_id)).aemeasurable).2.2
  refine e.symm.trans ?_
  rw [lintegral_map' a2 mL.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_of_ae_map mL.aemeasurable hP, ae_of_ae_map mL.aemeasurable hy] with ψ₀ h1 h2
  exact fixed_all h S hF h2.1 h2.2 h1

theorem OneCut.two_ci (h : OneCut M P L pd t W) {g : (Side → Lns) → ℝ≥0∞} (hg : Measurable g) (S : Finset (Side × ℕ)) {f : Side × ℕ → HField → ℝ≥0∞} (mf : ∀ i, Measurable (f i)) :
    ∫⁻ q, two t g S f q ∂M.prod (P.map L) = ∫⁻ q, two t g S (fun i y => ∫⁻ h, f i (nrm h) ∂kb (W i.1) (sideLens 2 y)) q ∂M.prod (P.map L) := by
  obtain ⟨K, K', D, D', hc, f₁, f'⟩ := h.cut
  have a := cut_ci hc f₁ f' (g := fun l : Lns × Lns => g fun s => s.select l.1 l.2) (hg.comp measurable_select)
    ((S.filter fun i => i.1 = .left).image Prod.snd) ((S.filter fun i => i.1 = .right).image Prod.snd) (f := fun k => f (.left, k)) (f' := fun k => f (.right, k)) (fun k => mf _) fun k => mf _
  refine (lintegral_congr fun q => two_eq g S f q).trans (a.trans (lintegral_congr fun q => ?_))
  exact (two_eq g S (fun i y => ∫⁻ h, f i (nrm h) ∂kb (W i.1) (sideLens 2 y)) q).symm

/-- **One cut**: given the lengths of all pieces they are independent with the laws `kd`. -/
theorem OneCut.test (h : OneCut M P L pd t W) {g : (Side → Lns) → ℝ≥0∞} (hg : Measurable g) (S : Finset (Side × ℕ)) {F : Side × ℕ → Duo → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    ∫⁻ x, tw L t g S F x ∂M.prod P = ∫⁻ x, tw L t g S (fun i y => ∫⁻ z, F i z ∂kd (W i.1) (pd i.1) (sideLens 2 y.1)) x ∂M.prod P := by
  have := h.bp
  have mk : ∀ i, Measurable fun y : Duo => ∫⁻ z, F i z ∂kd (W i.1) (pd i.1) (sideLens 2 y.1) := fun i =>
    ((Measure.measurable_lintegral (hF i)).comp (measurable_kd _ _)).comp (measurable_sl.comp measurable_fst)
  rw [h.psi hg S hF, h.psi hg S mk, h.two_ci hg S fun i => (hF i).lintegral_prod_right']
  refine lintegral_congr fun q => ?_
  have e : (fun (i : Side × ℕ) (y : HField) => ∫⁻ h, ∫⁻ ψ, F i (nrm h, ψ) ∂(pd i.1).law ∂kb (W i.1) (sideLens 2 y)) =
      fun i y => ∫⁻ _, ∫⁻ z, F i z ∂kd (W i.1) (pd i.1) (sideLens 2 y) ∂(pd i.1).law := funext fun i => funext fun y => by
    rw [mean_kd _ _ (hF i), lintegral_const, measure_univ, mul_one]
  exact congrArg (fun f => two t g S f q) e

end

end CriticalFK.P467
