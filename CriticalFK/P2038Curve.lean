import CriticalFK.P1552Defs
import CriticalFK.P1862Defs
import CriticalFK.P476Arc
import IGBlueprint.Lib.N27_3_SlitCaps
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N78_MemberStraight
import CriticalFK.P212Tame

/-! P2038, part 1 (deterministic): **the trunk of one branch, read in an injective chart, is a simple curve, and it runs through its points in the order of the level
line `S11.fanPortion`**. The representative of a curve given by an injective path is the path up to a strictly increasing change of time (`N27_3.run_ofRaw_inj`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2038
open K13 (Data Visit)
open P1552 (life track Before FanBefore)

/-- The clause of `P1552.Level` for one caller. -/
structure LevelOn (D : Data) (n : ℕ) : Prop where
  cont : ∀ j, ContinuousOn (track D n j) {u | (u : ℝ≥0∞) < life D n j}
  inj : ∀ j, InjOn (track D n j) {u | (u : ℝ≥0∞) < life D n j}
  line : ∀ j x y, Before D n j x y ↔ FanBefore D n j x y

/-- What is used of one branch b of a disk and its level line p. -/
structure Straight (b : S07.CriticalBranch) (p : Curve) : Prop where
  born : 0 < b.exploration.lifetime
  dies : b.exploration.lifetime < ⊤
  trunk : S07.CompletedSimpleTrunk b
  line : p = Curve.ofFun fun u => pt (S07.completedTrunk b (u.toNNReal * b.exploration.lifetime.toNNReal))
  inside : p.trace ⊆ closure disc

variable {b : S07.CriticalBranch} {p : Curve}

theorem Straight.raw (h : Straight b p) : p = Curve.ofRaw (P476.trunkRaw b h.trunk) := h.line.trans (P476.trunkRaw_eq h.trunk)

theorem Straight.on (h : Straight b p) (u : unitInterval) : P476.trunkRaw b h.trunk u ∈ p.trace := by
  have e : p.trace = range (P476.trunkRaw b h.trunk) := (congrArg Curve.trace h.raw).trans (N4_7Dim.trace_ofRaw _)
  rw [e]; exact mem_range_self u

/-- The trunk stays in the closed disk. -/
theorem Straight.mem (h : Straight b p) {t : ℝ≥0} (ht : t ≤ b.exploration.lifetime.toNNReal) : S07.completedTrunk b t ∈ closure IGBlueprint.D := by
  have hL : 0 < b.exploration.lifetime.toNNReal := ENNReal.toNNReal_pos h.born.ne' h.dies.ne
  have hu : (t / b.exploration.lifetime.toNNReal : ℝ≥0) ≤ 1 := (div_le_one hL).2 ht
  have h1 : P476.trunkRaw b h.trunk ⟨(t / b.exploration.lifetime.toNNReal : ℝ≥0), NNReal.coe_nonneg _, by exact_mod_cast hu⟩ ∈ p.trace := h.on _
  have e : P476.trunkRaw b h.trunk ⟨(t / b.exploration.lifetime.toNNReal : ℝ≥0), NNReal.coe_nonneg _, by exact_mod_cast hu⟩ = pt (S07.completedTrunk b t) := by
    show pt (S07.completedTrunk b (Real.toNNReal ((t / b.exploration.lifetime.toNNReal : ℝ≥0) : ℝ) * _)) = _
    rw [Real.toNNReal_coe, div_mul_cancel₀ _ hL.ne']
  rw [e] at h1
  obtain ⟨z, hz, he⟩ := N78Ray.closure_disc.subset (h.inside h1)
  rw [← P202.pt_inj he, P212.closure_discT]
  exact hz

theorem sphereMap_cont (Q : S11.QuantumChart) : ContinuousOn Q.sphereMap (closure disc) := by
  intro x hx
  obtain ⟨z, -, rfl⟩ := N78Ray.closure_disc.subset hx
  refine ContinuousAt.continuousWithinAt ?_
  rw [show (pt z : Sph) = ((z : ℂ) : OnePoint ℂ) from rfl, OnePoint.continuousAt_coe]
  exact Q.continuous_embed.continuousAt

/-- **One branch**: b read in the chart Q against the image of its line. -/
theorem Straight.order (h : Straight b p) {Q : S11.QuantumChart} (hQ : InjOn Q.embed (closure IGBlueprint.D)) :
    let f := fun u : ℝ≥0 => Q.embed (b.exploration.geometry.trunk u)
    let S := {u : ℝ≥0 | (u : ℝ≥0∞) < b.exploration.lifetime}
    ContinuousOn f S ∧ InjOn f S ∧ ∀ x y, (∃ u u' : ℝ≥0, u ≤ u' ∧ u' ∈ S ∧ f u = x ∧ f u' = y) ↔
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ (p.map Q.sphereMap).run s = x ∧ (p.map Q.sphereMap).run t = y ∧ y ≠ (p.map Q.sphereMap).finish := by
  intro f S
  set L := b.exploration.lifetime.toNNReal with hLd
  have hL : 0 < L := ENNReal.toNNReal_pos h.born.ne' h.dies.ne
  have hS : ∀ u : ℝ≥0, u ∈ S ↔ u < L := fun u => by
    show (u : ℝ≥0∞) < _ ↔ _
    rw [← ENNReal.coe_toNNReal h.dies.ne, ENNReal.coe_lt_coe]
  let F := fun u : ℝ≥0 => Q.embed (S07.completedTrunk b u)
  have hF : ∀ u ∈ S, F u = f u := fun u hu => congrArg Q.embed (S07.completedTrunk_before b u hu)
  have hSI : S ⊆ Icc 0 L := fun u hu => ⟨zero_le, ((hS u).1 hu).le⟩
  have cF : ContinuousOn F (Icc 0 L) := Q.continuous_embed.comp_continuousOn h.trunk.1
  have iF : InjOn F (Icc 0 L) := fun u hu v hv e => h.trunk.2 hu hv (hQ (h.mem hu.2) (h.mem hv.2) e)
  refine ⟨(cF.mono hSI).congr fun u hu => (hF u hu).symm, fun u hu v hv e => iF (hSI hu) (hSI hv) (by rw [hF u hu, hF v hv]; exact e), ?_⟩
  -- the image as a raw curve
  have hK : IsCompact (closure disc) := isClosed_closure.isCompact
  have hin : ∀ u, P476.trunkRaw b h.trunk u ∈ closure disc := fun u => h.inside (h.on u)
  let P : RawCurve := N17_2Chart.comp Q.sphereMap (P476.trunkRaw b h.trunk) (sphereMap_cont Q) hin
  have eP : p.map Q.sphereMap = Curve.ofRaw P := by
    refine (congrArg (fun c : Curve => c.map Q.sphereMap) h.raw).trans ?_
    exact N17_2Chart.map_ofRaw hK hin (sphereMap_cont Q)
  have vP : ∀ u : unitInterval, P u = F ((u : ℝ).toNNReal * L) := fun u => rfl
  have hle : ∀ u : unitInterval, (u : ℝ).toNNReal * L ∈ Icc 0 L := fun u =>
    ⟨zero_le, mul_le_of_le_one_left' (by rw [Real.toNNReal_le_one]; exact u.2.2)⟩
  have hmono : ∀ {u v : unitInterval}, u ≤ v → (u : ℝ).toNNReal * L ≤ (v : ℝ).toNNReal * L := fun h => by
    have := Real.toNNReal_le_toNNReal (show (_ : ℝ) ≤ _ from h); gcongr
  have iP : Function.Injective P := fun u v e => by
    rw [vP, vP] at e
    have := mul_right_cancel₀ hL.ne' (iF (hle u) (hle v) e)
    exact Subtype.ext ((Real.toNNReal_eq_toNNReal_iff u.2.1 v.2.1).1 this)
  obtain ⟨φ, -, φm, -, φ1, φs, hφ⟩ := N27_3.run_ofRaw_inj iP
  have hfin : (Curve.ofRaw P).finish = P 1 := by
    show (Curve.ofRaw P).run ((1 : unitInterval) : ℝ) = _
    rw [hφ, φ1]
  have v1 : P 1 = F L := by rw [vP]; simp
  -- the parameter of a time
  have par : ∀ u : ℝ≥0, u ≤ L → ∃ s : unitInterval, (φ s : ℝ) = u / L ∧ (Curve.ofRaw P).run s = F u := fun u hu => by
    have hu1 : (u / L : ℝ≥0) ≤ 1 := (div_le_one hL).2 hu
    obtain ⟨s, hs⟩ := φs ⟨(u / L : ℝ≥0), NNReal.coe_nonneg _, by exact_mod_cast hu1⟩
    refine ⟨s, by rw [hs]; exact NNReal.coe_div u L, ?_⟩
    rw [hφ, hs, vP]
    show F (Real.toNNReal ((u / L : ℝ≥0) : ℝ) * L) = _
    rw [Real.toNNReal_coe, div_mul_cancel₀ _ hL.ne']
  intro x y
  rw [eP, hfin, v1]
  constructor
  · rintro ⟨u, u', huu, hu', rfl, rfl⟩
    have hu : u ∈ S := (hS u).2 (huu.trans_lt ((hS u').1 hu'))
    obtain ⟨s, s1, s2⟩ := par u (hSI hu).2
    obtain ⟨t, t1, t2⟩ := par u' (hSI hu').2
    refine ⟨s, t, s.2.1, ?_, t.2.2, by rw [s2, hF u hu], by rw [t2, hF u' hu'], fun e => ?_⟩
    · refine φm.le_iff_le.1 (Subtype.coe_le_coe.1 ?_)
      rw [s1, t1]
      have : (u : ℝ) ≤ u' := huu
      gcongr
    · rw [← hF u' hu'] at e
      exact ((hS u').1 hu').ne (iF (hSI hu') ⟨zero_le, le_rfl⟩ e)
  · rintro ⟨s, t, hs, hst, ht, rfl, rfl, hne⟩
    let s' : unitInterval := ⟨s, hs, hst.trans ht⟩
    let t' : unitInterval := ⟨t, hs.trans hst, ht⟩
    have es : (Curve.ofRaw P).run s = F ((φ s' : ℝ).toNNReal * L) := (hφ s').trans (vP _)
    have et : (Curve.ofRaw P).run t = F ((φ t' : ℝ).toNNReal * L) := (hφ t').trans (vP _)
    have hle' : (φ s' : ℝ).toNNReal * L ≤ (φ t' : ℝ).toNNReal * L := hmono (φm.monotone (show s' ≤ t' from hst))
    have hlt : (φ t' : ℝ).toNNReal * L < L := lt_of_le_of_ne (hle _).2 fun e => hne (by rw [et, e])
    refine ⟨_, _, hle', (hS _).2 hlt, ?_, ?_⟩
    · rw [es, hF _ ((hS _).2 (hle'.trans_lt hlt))]
    · rw [et, hF _ ((hS _).2 hlt)]

/-- **One caller**: all its branches are straight, the chart is injective, and the targets lie on the closed disk. -/
theorem levelOn_of {r : P1832.Tour} {n : ℕ} (hQ : InjOn (K13.quantum r.2.1 n).embed (closure IGBlueprint.D))
    (ht : ∀ j, K13.target r.2.1 n j ∈ closure IGBlueprint.D)
    (h : ∀ j, Straight (P1862.br (P1862.marks r n) (P1862.height r n) (P1862.filling r n) j)
      (S10.branch dWin (P1862.height r n) (pt (P1862.marks r n).2.1) (pt ((P1862.marks r n).2.2 j)) (P1862.filling r n))) : LevelOn r.2 n := by
  have key := fun j => (h j).order hQ
  have e : ∀ j, S11.fanPortion K13.depth (K13.alone r.2.1) 0 n (S11.targetPoint (K13.alone r.2.1) 0 n j) =
      (S10.branch dWin (P1862.height r n) (pt (P1862.marks r n).2.1) (pt ((P1862.marks r n).2.2 j)) (P1862.filling r n)).map
        (K13.quantum r.2.1 n).sphereMap := fun j => by
    have h1 : (K13.quantum r.2.1 n).inverse (S11.targetPoint (K13.alone r.2.1) 0 n j) = K13.target r.2.1 n j :=
      S11.QuantumChart.inverse_embed _ hQ (ht j)
    show (S10.branch dWin _ _ (pt ((K13.quantum r.2.1 n).inverse _)) _).map _ = _
    rw [h1]; rfl
  refine ⟨fun j => (key j).1, fun j => (key j).2.1, fun j x y => ?_⟩
  unfold FanBefore
  rw [e]
  exact (key j).2.2 x y

end CriticalFK.P2038
