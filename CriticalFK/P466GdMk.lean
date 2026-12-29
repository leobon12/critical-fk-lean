import CriticalFK.P466Rmap
import CriticalFK.P466Piece

/-!
# The structure `Gd` for one sample at a time without a loop
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint Metric
open scoped NNReal Classical
namespace CriticalFK.P466
open S44 S07 S05
open P110 (Mo Mi)
open P106 (Gen)
open InteractingSLE (IsLoewnerTrace)
open InteractingSLE.Ito (rpath)
open IGBlueprint.Lib.N29_8Fin (Run)

local notation "QH" => QuantumZipper.H

/-- The trunk run by its own capacity: `η r` is the point of the trunk at the time `κ r`. -/
structure Par (h : HField) (W : ℝ≥0 → ℝ) (η : ℝ≥0 → ℂ) (κ : ℝ≥0 → ℝ≥0) : Prop where
  hW : Continuous W
  hW0 : W 0 = 0
  hη : Continuous η
  tr : IsLoewnerTrace (rpath W) (fun r => η r.toNNReal)
  mono : StrictMono κ
  cont : Continuous κ
  onto : Function.Surjective κ
  val : ∀ r, η r = trunkAt h (κ r)

section Lift
variable {c : ℝ} {x y : ℂ} {J : Fld dWin} {g : Geometry} {s : ℝ≥0}

/-- The lift of the rest and what it does. -/
structure Lft (x y : ℂ) (g : Geometry) (s : ℝ≥0) (g₁ : Geometry) (ρ : ℝ) : Prop where
  gen : Gen g₁
  pos : 0 < ρ
  drv : ∀ t, g₁.driver t = g.driver (s + t) - g.driver s
  val : ∀ t, rmap x y g s (ρ * g₁.full t) = g.full (s + t)
  inv : ∀ z ∈ QH, rmap x y g s (ρ * z) = QuantumZipper.fwdMapInv (P106.drv g) s z
  disk : ∀ t, restChart x y g s (Mo (restTip x y g s) (P101.mid (restTip x y g s) (restEnd x y g s)) (ρ * g₁.full t)) =
      parentTrace (geometricMarks x y) g (s + t)

theorem exists_lft (hd : GoodMarks x y) (hg : Gen g) (s : ℝ≥0) : ∃ g₁ ρ, Lft x y g s g₁ ρ := by
  obtain ⟨g₁, ρ, h1, h2, h3, h4, h5, h6⟩ := rmap_lift hd hg s
  exact ⟨g₁, ρ, h1, h2, h3, h4, h5, h6⟩

/-- The rest in the disk chart. -/
def lft (x y : ℂ) (g : Geometry) (s : ℝ≥0) (g₁ : Geometry) (ρ : ℝ) (t : ℝ≥0) : ℂ :=
  Mo (restTip x y g s) (P101.mid (restTip x y g s) (restEnd x y g s)) (ρ * g₁.full t)

/-- The trunk of the rest, in the half-plane. -/
def zt (g : Geometry) (s : ℝ≥0) (g₁ : Geometry) (ρ : ℝ) (u : ℝ≥0) : ℂ := ρ * g₁.full (lst' (Rest.ck g.clock s) u)

variable {g₁ : Geometry} {ρ : ℝ} (S : Sam c x y J g) (L : Lft x y g s g₁ ρ)
include L

theorem Lft.im0 (t : ℝ≥0) : 0 ≤ ((ρ : ℂ) * g₁.full t).im := by
  rw [Complex.im_ofReal_mul]; exact mul_nonneg L.pos.le (L.gen.tame.2 t)

include S in
theorem Sam.rest_lft (h1 : ¬ InTour g s) (h2 : ¬ StartsTour g s) :
    Rest (parentTrace (geometricMarks x y) g) (tr c x y J) g.clock (fun a b => ∃ j, g.excursion j = some (a, b))
      (Loo x y (chordField c x y J)) (restChart x y g s) (lft x y g s g₁ ρ) s (targetComponent (geometricMarks x y) g s) := by
  have hr := (rest_marks S.hd S.gen s).1
  refine S.rest h1 h2 ?_ (fun t => mo_closed hr (L.im0 t)) L.disk
  exact (mo_cont' hr).comp_continuous (continuous_const.mul L.gen.tame.1) L.im0

omit L in
theorem tk_eq (u : ℝ≥0) : Rest.tk g.clock s (lft x y g s g₁ ρ) u =
    Mo (restTip x y g s) (P101.mid (restTip x y g s) (restEnd x y g s)) (zt g s g₁ ρ u) := rfl

theorem Lft.zt_im (u : ℝ≥0) : 0 ≤ (zt g s g₁ ρ u).im := L.im0 _

variable (h1 : ¬ InTour g s) (h2 : ¬ StartsTour g s)
include S h1 h2

/-- **The trunk of the rest**: continuous, injective, from `0`, and it is the trunk in the chart. -/
theorem zt_spec : Continuous (zt g s g₁ ρ) ∧ Function.Injective (zt g s g₁ ρ) ∧ zt g s g₁ ρ 0 = 0 ∧
    (∀ u, rmap x y g s (zt g s g₁ ρ u) = trunkAt (chordField c x y J) (g.clock s + u)) ∧
    ∀ R : ℝ, ∀ᶠ u in atTop, R < ‖zt g s g₁ ρ u‖ := by
  have hr := (rest_marks S.hd S.gen s).1
  have R := S.rest_lft L h1 h2
  have hv : ∀ u, rmap x y g s (zt g s g₁ ρ u) = trunkAt (chordField c x y J) (g.clock s + u) := fun u => by
    obtain ⟨k1, k2⟩ := rmap_spec S.hd S.gen s (L.zt_im u)
    refine mo_inj_iff S.hd k1 (S.im0 _) ?_
    rw [k2, ← tk_eq, R.trunk_val]; rfl
  refine ⟨clock_cont R.hck (continuous_const.mul L.gen.tame.1) fun u => ?_, fun u v e => R.trunk_inj ?_, ?_, hv, fun M => ?_⟩
  · exact mo_inj_iff hr (L.im0 _) (L.im0 _) (R.ends u).1
  · rw [tk_eq, tk_eq, e]
  · have e : lst' (Rest.ck g.clock s) 0 = 0 := by
      by_contra hn
      have h3 := R.moves (lt_add_of_pos_right s (pos_iff_ne_zero.2 hn))
      have h4 := lst'_eq R.hck 0
      have h5 := Rest.ck_add (s := s) R.W.clock.2.1 (lst' (Rest.ck g.clock s) 0)
      rw [h4, add_zero] at h5
      exact h3.ne h5
    unfold zt; rw [e, L.gen.full0, mul_zero]
  · have hK : IsCompact (closedBall (0 : ℂ) M ∩ {z | 0 ≤ z.im}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    obtain ⟨C, hC⟩ := (hK.image_of_continuousOn ((rmap_cont S.hd S.gen s).mono inter_subset_right)).isBounded.exists_norm_le
    have h6 : Tendsto g.full atTop (Bornology.cobounded ℂ) := by
      have h7 : Tendsto g.full atTop (comap pt (𝓝 pole)) := tendsto_comap_iff.2 S.tour.far
      have h8 : comap pt (𝓝 pole) = Bornology.cobounded ℂ := by
        rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
        exact OnePoint.comap_coe_nhds_infty
      rwa [h8] at h7
    have h9 : ∀ᶠ t in atTop, C < ‖g.full t‖ := (tendsto_norm_atTop_iff_cobounded.2 h6).eventually_gt_atTop C
    have h10 : Tendsto (fun u => s + lst' (Rest.ck g.clock s) u) atTop atTop := tendsto_atTop_mono (fun u => le_add_self) (lst'_tendsto R.hck)
    filter_upwards [h10.eventually h9] with u hu
    refine not_le.1 fun h => absurd (hC _ ⟨zt g s g₁ ρ u, ⟨mem_closedBall_zero_iff.2 h, L.zt_im u⟩, rfl⟩) (not_le.2 ?_)
    show C < ‖rmap x y g s (ρ * g₁.full _)‖
    rw [L.val]; exact hu

/-- **The trunk of the rest is in the open half-plane at a dense set of times.** -/
theorem zt_dense {u v : ℝ≥0} (huv : u < v) : ∃ w ∈ Ioo u v, zt g s g₁ ρ w ∈ QH := by
  by_contra hn
  push Not at hn
  obtain ⟨k1, k2, k3, k4, -⟩ := zt_spec S L h1 h2
  set h := chordField c x y J with hh
  set A : Option ℕ → Set ℝ≥0 := fun o => match o with
    | none => {w | (trunkAt h (g.clock s + w)).im = 0}
    | some n => {w | S10.CellIndex dWin (loopLayer h) n ∧ trunkAt h (g.clock s + w) ∈ ring h n} with hA
  have ct : Continuous fun w => trunkAt h (g.clock s + w) := S.cont.comp (continuous_const.add continuous_id)
  have hint : ∀ {B : Set ℝ≥0}, interior B = ∅ → interior {w | g.clock s + w ∈ B} = ∅ := fun {B} hB => by
    by_contra hne
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
    have h5 : g.clock s + (w + (ε / 2).toNNReal) ∈ interior B := by
      refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨ε / 2, half_pos hε, fun z hz => ?_⟩)
      rw [Metric.mem_ball, NNReal.dist_eq, abs_sub_lt_iff] at hz
      push_cast [Real.coe_toNNReal _ (half_pos hε).le] at hz
      have hz1 : g.clock s ≤ z := by rw [← NNReal.coe_le_coe]; have := w.coe_nonneg; linarith [hz.2]
      obtain ⟨z', rfl⟩ := exists_add_of_le hz1
      have h6 : z' ∈ {w | g.clock s + w ∈ B} := interior_subset (hb ?_)
      · exact h6
      push_cast at hz
      rw [Metric.mem_ball, NNReal.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hz.1, hz.2]
    rw [hB] at h5; exact h5
  have hcl : ∀ o, IsClosed (A o) := fun o => by
    cases o with
    | none => exact isClosed_eq (Complex.continuous_im.comp ct) continuous_const
    | some n =>
      by_cases hc : S10.CellIndex dWin (loopLayer h) n
      · simp only [hA, hc, true_and]; exact isClosed_frontier.preimage ct
      · simp only [hA, hc, false_and, ofPred_false]; exact isClosed_empty
  have hin : ∀ o, interior (A o) = ∅ := fun o => by
    cases o with
    | none => exact hint S.thinR
    | some n =>
      by_cases hc : S10.CellIndex dWin (loopLayer h) n
      · simp only [hA, hc, true_and]; exact hint (S.thinL n hc)
      · simp only [hA, hc, false_and, ofPred_false]; exact interior_empty
  have hd : Dense (⋂ o, (A o)ᶜ) := dense_iInter_of_isOpen (fun o => (hcl o).isOpen_compl) fun o =>
    interior_eq_empty_iff_dense_compl.1 (hin o)
  obtain ⟨w, hw, hwA⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 huv)
  have hw0 : 0 < w := (zero_le.trans_lt hwA.1)
  have hz : (zt g s g₁ ρ w).im = 0 := le_antisymm (not_lt.1 fun h => hn w hwA h) (L.zt_im w)
  have hz' : zt g s g₁ ρ w = ((zt g s g₁ ρ w).re : ℂ) := Complex.ext rfl (by rw [hz, Complex.ofReal_im])
  have hv := k4 w
  rw [hz'] at hv
  rcases rmap_bdry S.hd S.gen s (zt g s g₁ ρ w).re with k | ⟨r, hr, k⟩
  · exact mem_iInter.1 hw none (by show (trunkAt h _).im = 0; rw [← hv]; exact k)
  · rw [hv] at k
    by_cases hI : InTour g r
    · obtain ⟨j, a, b, hj, hI⟩ := hI
      obtain ⟨n, hn, hT⟩ := S.tour.tours j a b hj
      exact mem_iInter.1 hw (some n) ⟨hn.1, by rw [← k, ← hT.onto]; exact ⟨r, Ioo_subset_Icc_self hI, rfl⟩⟩
    · rw [(S.tour.off r hI).1, S.tour.trunk] at k
      have := S.inj k
      have h5 := S.tour.clock.2.1 hr.2
      rw [this] at h5
      exact absurd h5 (not_le.2 (lt_add_of_pos_right _ hw0))

/-- **The structure `Gd`.** -/
theorem gd_of {W : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} {κ : ℝ≥0 → ℝ≥0} (P : Par (chordField c x y J) W η κ) {T : ℝ≥0} (hT : κ T = g.clock s)
    {m : ℂ → ℝ} (hm : ∀ z ∈ P106.dom g s, m z = 0) :
    Gd (QH ∩ g.full '' Icc 0 s) m (rmap x y g s) T (fun r => zt g s g₁ ρ (κ r.toNNReal - κ T)) W η := by
  have hd := S.hd
  have hg := S.gen
  obtain ⟨k1, k2, k3, k4, k5⟩ := zt_spec S L h1 h2
  obtain ⟨f1, f2, f3⟩ := rmap_conf hd hg s
  have hκ : ∀ r : ℝ, (T : ℝ) < r → κ T < κ r.toNNReal := fun r hr => P.mono (Real.lt_toNNReal_iff_coe_lt.2 hr)
  have cκ : Continuous fun r : ℝ => κ r.toNNReal - κ T := (P.cont.comp continuous_real_toNNReal).sub continuous_const
  have hgen : ∀ a b : ℝ≥0, a < b → ∃ r ∈ Ioo a b, η r ∈ QH := fun a b hab => by
    by_contra hn
    push Not at hn
    have hs : Ioo (κ a) (κ b) ⊆ interior {u | (trunkAt (chordField c x y J) u).im = 0} := by
      refine interior_maximal (fun u hu => ?_) isOpen_Ioo
      obtain ⟨r, rfl⟩ := P.onto u
      have := hn r ⟨P.mono.lt_iff_lt.1 hu.1, P.mono.lt_iff_lt.1 hu.2⟩
      rw [P.val] at this
      exact le_antisymm (not_lt.1 this) (S.im0 _)
    rw [S.thinR] at hs
    obtain ⟨u, hu⟩ := nonempty_Ioo.2 (P.mono hab)
    exact hs hu
  refine ⟨P.hW, P.hW0, P.hη, fun a b e => ?_, P.tr, hgen, f1, ?_, f2, fun p a b => rmap_thin hd hg s p, ?_, fun u _ => ?_, rmap_log hd hg s,
    ?_, fun u => ?_, fun r hr => ?_, ?_, fun r hr => ?_, fun z hz => hm _ (f3 ▸ mem_image_of_mem _ hz)⟩
  · rw [P.val, P.val] at e; exact P.mono.injective (S.inj e)
  · exact rmap_cont hd hg s
  · obtain ⟨z₀, h3, h4⟩ := P106.dom_comp hg s
    have e : QH \ (QH ∩ g.full '' Icc 0 s) = QH \ g.full '' Icc 0 s := sdiff_self_inter
    refine ⟨z₀, ?_, by rw [f3, e, h4]⟩
    rw [e]; obtain ⟨a, b⟩ := dom_off hg s h3; exact ⟨a, b⟩
  · rcases rmap_bdry hd hg s u with h | h
    · exact Or.inr h
    · rcases (rmap_spec hd hg s (z := (u : ℂ)) (by simp)).1.eq_or_lt with h' | h'
      · exact Or.inr h'.symm
      · exact Or.inl ⟨h', h⟩
  · have := k4 0
    rw [k3, add_zero] at this
    rw [this, P.val, hT]
  · rw [f3]; exact rmap_off hd hg s u
  · rw [f3, P.val]
    intro h
    obtain ⟨-, h4⟩ := dom_off hg s h
    have h5 : κ r ≤ g.clock s := hT ▸ P.mono.monotone hr
    obtain ⟨r', hr', e⟩ := S.walk.trunk_mem h5
    refine h4 ⟨r', ⟨zero_le, hr'⟩, mo_inj_iff hd (hg.tame.2 _) (S.im0 _) ?_⟩
    exact (P112.trace_eq (d := geometricMarks x y) hd hg.tame r').symm.trans e
  · refine ⟨isOpen_Ioi, ⟨T + 1, by show (T : ℝ) < T + 1; linarith⟩, ordConnected_Ioi, (k1.comp cκ).continuousOn, fun r hr r' hr' e => ?_, fun ε hε => ?_, fun M => ?_,
      fun r hr => ⟨?_, ?_⟩, fun a b hab hI => ?_⟩
    · have h3 := k2 e
      have h4 : κ r.toNNReal = κ r'.toNNReal := by
        rw [← add_tsub_cancel_of_le (hκ r hr).le, h3, add_tsub_cancel_of_le (hκ r' hr').le]
      have h5 := P.mono.injective h4
      have p1 : 0 ≤ r := T.coe_nonneg.trans (le_of_lt hr)
      have p2 : 0 ≤ r' := T.coe_nonneg.trans (le_of_lt hr')
      exact (Real.toNNReal_eq_toNNReal_iff p1 p2).1 h5
    · have h3 : ContinuousAt (fun r : ℝ => zt g s g₁ ρ (κ r.toNNReal - κ T)) T := (k1.comp cκ).continuousAt
      obtain ⟨δ, hδ, h4⟩ := Metric.continuousAt_iff.1 h3 ε hε
      refine ⟨T + δ / 2, by show (T : ℝ) < _; linarith, fun t ht hts => ?_⟩
      have ht' : (T : ℝ) < t := ht
      have := h4 (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.toNNReal_coe, tsub_self, k3, dist_zero_right] at this
    · obtain ⟨N, hN⟩ := eventually_atTop.1 (k5 M)
      obtain ⟨q, hq⟩ := P.onto (κ T + N)
      refine ⟨max q (T + 1), lt_max_of_lt_right (lt_add_one (T : ℝ)), fun t ht hqt => hN _ ?_⟩
      have h3 : q ≤ t.toNNReal := NNReal.le_toNNReal_of_coe_le ((le_max_left _ _).trans hqt)
      have h4 := P.mono.monotone h3
      rw [hq] at h4
      exact le_tsub_of_add_le_left h4
    · have e : closure IGBlueprint.H = {z : ℂ | 0 ≤ z.im} := InteractingSLE.closure_H
      rw [e]; exact L.zt_im _
    · intro e
      have h3 : zt g s g₁ ρ (κ r.toNNReal - κ T) = zt g s g₁ ρ 0 := by rw [k3]; exact e
      exact (tsub_pos_of_lt (hκ r hr)).ne' (k2 h3)
    · have ha : (T : ℝ) < a := hI ⟨le_rfl, hab.le⟩
      have hab' : κ a.toNNReal - κ T < κ b.toNNReal - κ T :=
        (tsub_lt_tsub_iff_right (hκ a ha).le).2 (P.mono ((Real.toNNReal_lt_toNNReal_iff (T.coe_nonneg.trans_lt (ha.trans hab))).2 hab))
      obtain ⟨w, hw, hwH⟩ := zt_dense S L h1 h2 hab'
      obtain ⟨q, hq⟩ := P.onto (κ T + w)
      have h3 : κ q - κ T = w := by rw [hq, add_tsub_cancel_left]
      refine ⟨q, ⟨?_, ?_⟩, by simp only [Real.toNNReal_coe, h3]; exact hwH⟩
      · have : κ a.toNNReal < κ q := by
          rw [hq, ← add_tsub_cancel_of_le (hκ a ha).le]; gcongr; exact hw.1
        exact Real.toNNReal_lt_iff_lt_coe (T.coe_nonneg.trans ha.le) |>.1 (P.mono.lt_iff_lt.1 this)
      · have : κ q < κ b.toNNReal := by
          rw [hq, ← add_tsub_cancel_of_le (hκ b (ha.trans hab)).le]; gcongr; exact hw.2
        exact Real.lt_toNNReal_iff_coe_lt.1 (P.mono.lt_iff_lt.1 this)
  · have h3 := k4 (κ r.toNNReal - κ T)
    rw [← hT, add_tsub_cancel_of_le (hκ r hr).le, ← P.val] at h3
    exact h3

end Lift
end CriticalFK.P466
