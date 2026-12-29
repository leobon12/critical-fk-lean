import CriticalFK.P472Source
import CriticalFK.P472Protect
import CriticalFK.P114Restart

/-! P472, part 14: **two points of a swallowed interval are swallowed at one time**, for the critical exploration. Otherwise the trunk
would run along the old boundary for an interval of times, against the empty interior of its contacts (Baire). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P472
open CriticalFK.S05 S44
open P114 (Ma Alv sg tch tgt pp)
open P106 (drv)
open QuantumZipper (fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt)

/-- A simple curve which meets a continuous path at a dense set of parameters runs through all points between. -/
theorem between_mem {f : ℝ≥0 → ℂ} (hf : Continuous f) (hi : Function.Injective f) {F : ℝ → ℂ} {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    (hF : ContinuousOn F (Icc x₁ x₂)) {u : ℝ → ℝ≥0} {M : ℝ≥0} (hu : ∀ x ∈ Icc x₁ x₂, u x ≤ M ∧ f (u x) = F x) {v : ℝ≥0}
    (h1 : u x₁ < v) (h2 : v < u x₂) : ∃ x ∈ Icc x₁ x₂, f v = F x := by
  by_contra hno
  push Not at hno
  let A : Set (ℝ≥0 × ℝ) := (Icc 0 M ×ˢ Icc x₁ x₂) ∩ {p | f p.1 = F p.2}
  have hAc : IsCompact A := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ inter_subset_left
    have hF' : ContinuousOn (fun p : ℝ≥0 × ℝ => F p.2) (Icc (0 : ℝ≥0) M ×ˢ Icc x₁ x₂) := hF.comp continuousOn_snd fun p hp => hp.2
    exact ((hf.comp continuous_fst).continuousOn.prodMk hF').preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      (isClosed_eq continuous_fst continuous_snd)
  have k1 : IsClosed (Prod.snd '' (A ∩ {p | p.1 ≤ v})) :=
    ((hAc.inter_right (isClosed_le continuous_fst continuous_const)).image continuous_snd).isClosed
  have k2 : IsClosed (Prod.snd '' (A ∩ {p | v ≤ p.1})) :=
    ((hAc.inter_right (isClosed_le continuous_const continuous_fst)).image continuous_snd).isClosed
  have hmem : ∀ x ∈ Icc x₁ x₂, (u x, x) ∈ A := fun x hx => ⟨⟨⟨zero_le, (hu x hx).1⟩, hx⟩, (hu x hx).2⟩
  obtain ⟨x, hx, ⟨⟨a, b⟩, ⟨ha, hav⟩, rfl⟩, ⟨⟨c, e⟩, ⟨hc, hcv⟩, (rfl : e = b)⟩⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := x₁) (b := x₂)) _ _ k1 k2
    (fun x hx => (le_total (u x) v).imp (fun h => ⟨_, ⟨hmem x hx, h⟩, rfl⟩) fun h => ⟨_, ⟨hmem x hx, h⟩, rfl⟩)
    ⟨x₁, ⟨le_rfl, hx⟩, ⟨_, ⟨hmem x₁ ⟨le_rfl, hx⟩, h1.le⟩, rfl⟩⟩ ⟨x₂, ⟨hx, le_rfl⟩, ⟨_, ⟨hmem x₂ ⟨hx, le_rfl⟩, h2.le⟩, rfl⟩⟩
  have h3 : a = c := hi (ha.2.trans hc.2.symm)
  subst h3
  have h4 : a = v := le_antisymm hav hcv
  subst h4
  exact hno _ hx ha.2

variable {h : HField} {g : Geometry} {d : S05.MarkedD}

/-- Times at which the trunk is on the real line, or on a loop. -/
def Bad (h : HField) (o : Option ℕ) : Set ℝ≥0 :=
  o.elim {u | (trunkAt h u).im = 0} fun n => if S10.CellIndex dWin (loopLayer h) n then {u | trunkAt h u ∈ ring h n} else ∅

/-- The trunk does not stay on the old boundary. -/
theorem Crit.no_stay (C : Crit h g) (r : ℝ≥0) {u₁ u₂ : ℝ≥0} (hr : g.clock r ≤ u₁) (h12 : u₁ < u₂) :
    ∃ v ∈ Ioo u₁ u₂, (trunkAt h v).im ≠ 0 ∧ trunkAt h v ∉ g.full '' Icc 0 r := by
  by_contra hno
  push Not at hno
  let F : Option ℕ → Set ℝ≥0 := fun o => (Ioo u₁ u₂)ᶜ ∪ Bad h o
  have hcl : ∀ o, IsClosed (F o) := by
    intro o
    refine isOpen_Ioo.isClosed_compl.union ?_
    cases o with
    | none => exact isClosed_eq (Complex.continuous_im.comp C.t_cont) continuous_const
    | some n =>
      show IsClosed (ite _ _ _)
      split_ifs
      · exact isClosed_frontier.preimage C.t_cont
      · exact isClosed_empty
  have hU : ⋃ o, F o = univ := by
    refine eq_univ_of_forall fun v => mem_iUnion.2 ?_
    by_cases hv : v ∈ Ioo u₁ u₂
    swap
    · exact ⟨none, Or.inl hv⟩
    by_cases h0 : (trunkAt h v).im = 0
    · exact ⟨none, Or.inr h0⟩
    obtain ⟨s, hs, e⟩ := hno v hv h0
    by_cases ht : InTour g s
    · obtain ⟨j, a, b, he, hab⟩ := ht
      obtain ⟨n, hn, T⟩ := C.tour.tours j a b he
      refine ⟨some n, Or.inr ?_⟩
      show v ∈ ite _ _ _
      rw [ite_eq_left hn.1]
      show trunkAt h v ∈ ring h n
      rw [← e]; exact T.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hab)
    · rw [(C.tour.off s ht).1, C.tour.trunk] at e
      have h1 := C.t_inj e
      exact absurd (h1 ▸ (C.tour.clock.2.1 hs.2).trans hr) (not_le.2 hv.1)
  have hne : (Ioo u₁ u₂).Nonempty := nonempty_Ioo.2 h12
  obtain ⟨v, hvo, hvI⟩ := (dense_iUnion_interior_of_closed hcl hU).exists_mem_open isOpen_Ioo hne
  obtain ⟨o, hvo⟩ := mem_iUnion.1 hvo
  have hsub : interior (F o) ∩ Ioo u₁ u₂ ⊆ interior (Bad h o) :=
    interior_maximal (fun w hw => (interior_subset hw.1).resolve_left fun k => k hw.2) (isOpen_interior.inter isOpen_Ioo)
  have h1 := hsub ⟨hvo, hvI⟩
  cases o with
  | none => change v ∈ interior {u | (trunkAt h u).im = 0} at h1; rw [C.t_real] at h1; exact h1
  | some n =>
    change v ∈ interior (ite _ _ _) at h1
    split_ifs at h1 with hn
    · rw [C.thin n hn] at h1; exact h1
    · rw [interior_empty] at h1; exact h1

/-- A point of the path on the old boundary is no inner point of a tour. -/
theorem Crit.not_inTour (C : Crit h g) {r u : ℝ≥0} (hr : r < u) (hb : (g.full u).im = 0 ∨ g.full u ∈ g.full '' Icc 0 r) : ¬ InTour g u := by
  rintro ⟨j, a, b, he, hab⟩
  obtain ⟨n, hn, T⟩ := C.tour.tours j a b he
  rcases hb with k | ⟨s, hs, k⟩
  · have h1 : g.full u ∈ ring h n := T.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hab)
    exact (C.fill_half hn.1 (C.ring_sub hn.1 h1)).ne' k
  · exact C.fresh_in hn he T (hs.2.trans_lt hr) ⟨hab.1.le, hab.2⟩ k

/-- **A swallowed interval contains two points swallowed at one time.** -/
theorem Crit.pair (C : Crit h g) (hd : P112.Marks d) (i : Bool) (r T : ℝ≥0) {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁) (h12 : y₁ < y₂)
    (hdead : ∀ y ∈ Ioo y₁ y₂, ¬ Alv (shiftDrive (drv g) r) (sg i * y) T) :
    ∃ q q' : ℝ, ∃ ρ : ℝ≥0, y₁ < q ∧ q < q' ∧ q' < y₂ ∧ ρ ≤ T ∧ RealSwallowAt (shiftDrive (drv g) r) (sg i * q) ρ ∧
      RealSwallowAt (shiftDrive (drv g) r) (sg i * q') ρ := by
  by_contra hn
  push Not at hn
  have hg := C.gen
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont r
  have hS0 : shiftDrive (drv g) r 0 = 0 := by simp [shiftDrive]
  have key : ∀ y ∈ Ioo y₁ y₂, ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ T ∧ RealSwallowAt (shiftDrive (drv g) r) (sg i * y) ρ := fun y hy => by
    obtain ⟨σ, hσ, s1⟩ := P114.exists_swallow hS hS0 i (h0.trans_lt hy.1) T.coe_nonneg (hdead y hy)
    exact ⟨⟨σ, hσ.1.le⟩, NNReal.coe_pos.1 hσ.1, by exact_mod_cast hσ.2, s1⟩
  choose! R hR0 hRT hR using key
  have hmono : ∀ y ∈ Ioo y₁ y₂, ∀ y' ∈ Ioo y₁ y₂, y < y' → R y < R y' := fun y hy y' hy' hlt => by
    by_contra k
    rcases (not_lt.1 k).eq_or_lt with k | k
    · exact hn y y' (R y) hy.1 hlt hy'.2 (hRT y hy) (hR y hy) (k ▸ hR y' hy')
    · exact (hR y' hy').2.2 (P114.alv_mono hS hS0 i (R y').coe_nonneg (h0.trans_lt hy.1) hlt.le
        ((hR y hy).2.1 (R y') ⟨(R y').coe_nonneg, by exact_mod_cast k⟩))
  -- the restarted path is at `y` at the time `R y`
  obtain ⟨g', hg', hdr, hfull⟩ := P114.restart hg r
  have hal : ∀ y t : ℝ, Alv (shiftDrive (drv g) r) y t ↔ Alv (drv g') y t := fun y t =>
    exists_congr fun v => InteractingSLE.isForwardSol_congr_drive hdr
  have hvis : ∀ y ∈ Ioo y₁ y₂, g'.full (R y) = ((sg i * y : ℝ) : ℂ) := fun y hy => by
    have h1 := hR y hy
    refine P114.last_visit hg' i (h0.trans_lt hy.1) ⟨h1.1, fun s hs => (hal _ _).1 (h1.2.1 s hs), fun k => h1.2.2 ((hal _ _).2 k)⟩ fun z hz => ?_
    obtain ⟨z', hz1, hz2⟩ := exists_between (lt_min hz hy.2)
    have hz' : z' ∈ Ioo y₁ y₂ := ⟨hy.1.trans hz1, hz2.trans_le (min_le_right _ _)⟩
    refine (hal _ _).1 (P114.alv_mono hS hS0 i (R y).coe_nonneg (h0.trans_lt hz'.1) (hz2.trans_le (min_le_left _ _)).le ?_)
    exact (hR z' hz').2.1 (R y) ⟨(R y).coe_nonneg, by exact_mod_cast hmono y hy z' hz' hz1⟩
  obtain ⟨a, b, hA⟩ := P114.exists_aff hd hg r
  have htg := (P114.tgt_spec hd hg.tame hg.full0 r).1
  let F : ℝ → ℂ := fun y => tch d g r (pp (tgt d g r) (a * (sg i * y) + b))
  have hFc : Continuous F := by
    have h1 := (P114.tch_cht hd hg.tame hg.full0 r).cont
    have h2 : Continuous fun y : ℝ => pp (tgt d g r) (a * (sg i * y) + b) := by
      unfold pp
      refine continuous_const.mul (continuous_iff_continuousAt.2 fun y => ?_)
      exact (P114.cayley_at _).comp (f := fun y : ℝ => ((a * (sg i * y) + b : ℝ) : ℂ)) (by fun_prop)
    exact h1.comp_continuous h2 fun y => by rw [mem_closedBall_zero_iff]; exact (P114.pp_norm htg _).le
  have hF1 : ∀ y ∈ Ioo y₁ y₂, Ma d (g.full (r + R y)) = F y := fun y hy => by
    rw [hfull, hvis y hy]; exact (P114.tch_real hd hg hA _).symm
  have hrim : ∀ y z, 0 ≤ z.im → Ma d z = F y → z.im = 0 ∨ z ∈ g.full '' Icc 0 r := fun y z hz e => by
    have h1 := (P114.tch_cht hd hg.tame hg.full0 r).onRim (P114.trk hg.tame r) (P112.target_spec hd hg.tame r).1
      (P114.pp_norm htg (a * (sg i * y) + b))
    change F y ∈ _ at h1
    rw [← e] at h1
    rcases h1 with h1 | ⟨s, hs, h1⟩
    · left
      by_contra k
      have := (P114.ma_bij hd).mapsTo (show z ∈ QuantumZipper.H from lt_of_le_of_ne hz (Ne.symm k))
      rw [mem_ball_zero_iff] at this
      exact this.ne (mem_sphere_zero_iff_norm.1 h1)
    · right
      rw [P114.ma_trace hd hg.tame] at h1
      exact ⟨s, hs, P114.ma_inj hd (hg.tame.2 s) hz h1⟩
  have hpos : ∀ y ∈ Ioo y₁ y₂, r < r + R y := fun y hy => lt_add_of_pos_right r (hR0 y hy)
  have hout : ∀ y ∈ Ioo y₁ y₂, ¬ InTour g (r + R y) := fun y hy =>
    C.not_inTour (hpos y hy) (hrim y _ (hg.tame.2 _) (hF1 y hy))
  let u : ℝ → ℝ≥0 := fun y => g.clock (r + R y)
  have hum : ∀ y ∈ Ioo y₁ y₂, ∀ y' ∈ Ioo y₁ y₂, y < y' → u y < u y' := fun y hy y' hy' hlt => by
    refine lt_of_le_of_ne (C.tour.clock.2.1 (by gcongr; exact (hmono y hy y' hy' hlt).le)) fun k => ?_
    obtain ⟨j, a', b', e, i1, i2⟩ := C.tour.pause _ _ (add_lt_add_right (hmono y hy y' hy' hlt) r) k
    obtain ⟨z, hz1, hz2⟩ := exists_between hlt
    have hz : z ∈ Ioo y₁ y₂ := ⟨hy.1.trans hz1, hz2.trans hy'.2⟩
    exact hout z hz ⟨j, a', b', e, i1.trans_lt (add_lt_add_right (hmono y hy z hz hz1) r), (add_lt_add_right (hmono z hz y' hy' hz2) r).trans_le i2⟩
  obtain ⟨x₁, hx1, hx1'⟩ := exists_between h12
  obtain ⟨x₂, hx2, hx2'⟩ := exists_between hx1'
  have m1 : x₁ ∈ Ioo y₁ y₂ := ⟨hx1, hx1'⟩
  have m2 : x₂ ∈ Ioo y₁ y₂ := ⟨hx1.trans hx2, hx2'⟩
  obtain ⟨v, hv, hv1, hv2⟩ := C.no_stay r (C.tour.clock.2.1 (hpos x₁ m1).le) (hum x₁ m1 x₂ m2 hx2)
  have hMt : Continuous fun w => Ma d (trunkAt h w) := continuous_iff_continuousAt.2 fun w =>
    (P114.ma_diff hd (C.t_half w)).continuousAt.comp C.t_cont.continuousAt
  have hMi : Function.Injective fun w => Ma d (trunkAt h w) := fun w w' e => C.t_inj (P114.ma_inj hd (C.t_half w) (C.t_half w') e)
  obtain ⟨x, -, hx⟩ := between_mem hMt hMi (F := F) hx2.le hFc.continuousOn (u := u) (M := u x₂) (fun y hy => by
    have hy' : y ∈ Ioo y₁ y₂ := ⟨m1.1.trans_le hy.1, hy.2.trans_lt m2.2⟩
    refine ⟨hy.2.eq_or_lt.elim (fun k => k ▸ le_rfl) fun k => (hum y hy' x₂ m2 k).le, ?_⟩
    rw [← hF1 y hy', (C.tour.off _ (hout y hy')).1, C.tour.trunk]) hv.1 hv.2
  exact (hrim x _ (C.t_half v) hx).elim hv1 hv2

namespace Smp
variable (S : Smp h d g)
include S

/-- **The geometry of one good sample.** -/
theorem sound : Sound4 d g where
  marks := S.marks
  gen := S.crit.gen
  pair := fun i r T _ _ h0 h12 hdead => S.crit.pair S.marks i r T h0 h12 hdead
  clock := S.clockOK
  comp := fun _ _ hx _ => S.back_at hx
  uniq := fun _ _ _ _ hx hy _ e => S.one hx hy e.symm

end Smp
end CriticalFK.P472
