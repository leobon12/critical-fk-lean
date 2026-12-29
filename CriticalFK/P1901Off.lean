import CriticalFK.P1901Shift

/-! P1901, the layer of a node misses the sides inside, for every caller which a tour can visit (`off_ae`). A live node: `live_off`. A terminal node is
the side of a wall, hence the node of a caller of kind 0; the two fields and the two means differ by the same whole periods, so the full layers are equal. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1901
open S10 S11 P223 P227 P1864 K13 P1832 P1853 P214
open P231 (swp Fair)

/-- What is used of one tour. -/
structure Facts (r : Tour) : Prop where
  fair : Fair (signs r)
  lift : ∀ W, Occurs (walls false (signs r)) W → LiftAtWall (signs r) W (liftAtWall (signs r) W)
  own : ∀ n, Met r.2.1 n → ∃ t a V, CallerAt K13.depth (signs r) ((baseOf r.2).roots 0) (callerIndex n).1 t a V ∧
    caller r.2.1 n = callerFrom K13.depth (signs r) ((baseOf r.2).roots 0) (callerIndex n).1 t a
  fits : ∀ n, Met r.2.1 n → Fits (quantum r.2.1 n) (caller r.2.1 n).node.domain
  slot : ∀ n, Met r.2.1 n → ∀ W, comparisonWalls (signs r) (callerIndex n).1 = some W →
    (P231.SideFine (caller r.2.1 n).node.domain ((caller r.2.1 n).node.mean * heightGap)
        (restrictField (caller r.2.1 n).node.domain (liftAtWall (signs r) W)) ∧
      Stable (caller r.2.1 n).node.domain (caller r.2.1 n).node.mean (liftAtWall (signs r) W)) ∧
    (caller r.2.1 n).node.field = restrictField (caller r.2.1 n).node.domain (liftAtWall (signs r) W)
  read : ∀ n, Met r.2.1 n → (quantum r.2.1 n).Pulls 0 (caller r.2.1 n).node.field (unitScalar K13.depth (baseOf r.2) 0 n) ∧
    P231.Tr (shift (unitScalar K13.depth (baseOf r.2) 0 n) (-((caller r.2.1 n).node.mean * heightGap)))

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

theorem facts_ae (hC : S02.CLE4SphereLaw) (h6 : P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), Facts r := by
  have h1 : U6_1a := P201.U6_1a_new
  have hb := h6.1
  have hh := h6.2.1
  obtain ⟨L, hL, hLg⟩ := exists_liftFamily hb hh (P1628.U6_1f_measurability_of hb)
  have hG := field_ae hC h6 ((ae_goodJ h1 hb hh).and hLg) hΛ hq
  have hf := field_ae hC h6 (P231.ae_fair h1 hb hh) hΛ hq
  have hl := field_ae hC h6 (P208.selected_liftAtWall_of hb hh false) hΛ hq
  have hs := slots_ae (G := fun D m g => P231.SideFine D (m * heightGap) (restrictField D g) ∧ Stable D m g)
    (((P231.measurable_sideFine h1).preimage (measurable_fst.prodMk ((measurable_snd.fst.mul_const heightGap).prodMk measurable_snd.snd))).inter
      measurable_stable)
    (fun x D hD m => (sideFine_tame hD m).and (stable_ae (tame_dirichlet hD) m) |>.mono fun T h g e => ⟨h.1 g e, h.2 g e⟩) hC h6 hΛ hq
  have hr : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → (quantum r.2.1 n).Pulls 0 (caller r.2.1 n).node.field (unitScalar K13.depth (baseOf r.2) 0 n) ∧
      P231.Tr (shift (unitScalar K13.depth (baseOf r.2) 0 n) (-((caller r.2.1 n).node.mean * heightGap))) := by
    have mb : Measurable fun r : Input × Data => baseOf r.2 := alone_measurable.comp measurable_snd
    refine ae_all_iff.2 fun n => ?_
    by_cases hk : ∀ b, (slotCaller K13.depth b 0 n).kind ≠ 1
    · have h := ae_imp_of_ae_restrict (P231.ae_reading (birth_of (birth_tour hq n) hk))
      exact (ae_of_ae_map mb.aemeasurable h).mono fun r hr hn => hr hn.1
    · push Not at hk
      obtain ⟨b, hb⟩ := hk
      exact ae_of_all _ fun r hn => absurd ((kind_const n _ b).trans hb) hn.2
  filter_upwards [hG, hf, hl, hs, hr, tame_met hC h6 hΛ hq] with r a1 a2 a3 a4 a5 a6
  refine ⟨a2, a3, fun n hn => ?_, fun n hn => (a6 n hn).fits, a4, a5⟩
  have hB : GoodB L (baseOf r.2) := ⟨fun _ => a1.1, fun _ => a1.2⟩
  obtain ⟨c1, c2, c3, c4⟩ := (cand_iff (d := K13.depth) hB (0, n)).1 hn.1.1
  obtain ⟨V, hV⟩ := Option.ne_none_iff_exists'.1 c1
  have e : cwall ((baseOf r.2).scalar 0) (callerIndex n).1 = V := by simp only [cwall, selectedWall]; rw [hV]; rfl
  rw [e] at c2 c3
  have em := model_eq (J := (baseOf r.2).scalar 0) K13.depth a1.2 hV ((baseOf r.2).roots 0)
    (if (callerIndex n).2.1 then Side.left else Side.right) (callerIndex n).2.2
  exact ⟨_, _, V, ⟨hV, c2, c3, (congrArg (fun C : UnroutedCaller => C.node.present) em).symm.trans c4⟩, rfl⟩

/-- Two callers with one domain have one full layer. -/
theorem same_layer {r : Tour} (h : Facts r) {n k : ℕ} (hn : Met r.2.1 n) (hk : Met r.2.1 k)
    (he : (caller r.2.1 k).node.domain = (caller r.2.1 n).node.domain) : (P1864.nodeLayer r k).trace = (P1864.nodeLayer r n).trace := by
  obtain ⟨t, a, V, hC, -⟩ := h.own n hn
  obtain ⟨t', a', V', hC', -⟩ := h.own k hk
  obtain ⟨⟨-, s1⟩, s2⟩ := h.slot n hn V hC.wall
  obtain ⟨-, s3⟩ := h.slot k hk V' hC'.wall
  have l := h.lift V (P231.occurs_of h.fair hC.wall hC.parity)
  have l' := h.lift V' (P231.occurs_of h.fair hC'.wall hC'.parity)
  obtain ⟨p, t⟩ := h.read n hn
  obtain ⟨p', t'⟩ := h.read k hk
  have f := h.fits n hn
  have f' := h.fits k hk
  unfold P1864.nodeLayer
  revert s1 s2 s3 p t p' t' f f' he
  generalize (caller r.2.1 n).node = N
  generalize (caller r.2.1 k).node = M
  rcases N with ⟨D, m, g, _, _⟩
  rcases M with ⟨D', m', g', _, _⟩
  intro he s2 s1 s3 p t p' t' f f'
  dsimp only at *
  subst he s2 s3
  obtain ⟨j, hj⟩ := P231.lifts_on (U := ⊤) (D := D') le_top (J := signs r) (J' := signs r) rfl l.1 l'.1
  have hm := mean_shift f f' p p' hj t t'
  have hg := heightGap_pos.ne'
  have e1 : m' = m + 4 * j := by
    have : m' * heightGap = (m + 4 * j) * heightGap := by rw [hm]; unfold commonPeriod; ring
    exact mul_right_cancel₀ hg this
  have e2 : (j : ℝ) * commonPeriod = 4 * j * heightGap := by unfold commonPeriod; ring
  rw [← s1 j, e1, hj, e2, IGBlueprint.Lib.N21_2.restrict_shift le_top]

/-- **The layer of a node misses the sides of walls which lie properly inside.** -/
theorem off {r : Tour} (h : Facts r) {n : ℕ} (hn : Met r.2.1 n) {X : S10.Wall} (hX : Occurs (walls false (signs r)) X) {u : Side} {R : Set Sph}
    (hR : IsOpen R) (hRD : pt ⁻¹' R = points (caller r.2.1 n).node.domain) (hI : X.side u ⊆ R) (hne : X.side u ≠ R) :
    Disjoint (points (sideWindow X u)) (P1864.nodeLayer r n).trace := by
  have hXv := P202.valid_of (h.fair.good.valid false) hX
  have hin : points (sideWindow X u) ⊆ pt ⁻¹' R := by
    rw [P209.points_sideWindow hXv]; exact preimage_mono hI
  have live : ∀ k, Met r.2.1 k → pt ⁻¹' R = points (caller r.2.1 k).node.domain → Live (caller r.2.1 k).node →
      Disjoint (points (sideWindow X u)) (P1864.nodeLayer r k).trace := fun k hk hRk hl => by
    obtain ⟨t, a, V, hC, e⟩ := h.own k hk
    obtain ⟨⟨s1, -⟩, s2⟩ := h.slot k hk V hC.wall
    have hkd := hk.2
    have oV := P231.occurs_of h.fair hC.wall hC.parity
    have hEv : Even a.length := by
      rw [e, P231.caller_kind] at hkd
      by_contra ho
      have : a ≠ [] := fun h0 => ho (by rw [h0]; simp)
      exact hkd (by rw [ite_eq_right this, ite_eq_right ho])
    unfold P1864.nodeLayer
    rw [← s2] at s1
    rw [e, P231.caller_node hC.wall] at s1 hl hRk ⊢
    obtain ⟨g1, g2⟩ := side_in h.fair oV hX (s := t) (u := u) hR (hRk ▸ P231.swp_le _ V t a) hI hne
    exact live_off h.fair oV hX g2 g1 hl hEv s1 (hRk ▸ hin)
  by_cases hl : Live (caller r.2.1 n).node
  · exact live n hn hRD hl
  obtain ⟨t, a, V, hC, e⟩ := h.own n hn
  have oV := P231.occurs_of h.fair hC.wall hC.parity
  have hp := hC.present
  have hnode : (caller r.2.1 n).node = swp (signs r) V t a := by rw [e, P231.caller_node hC.wall]
  rw [P231.caller_node hC.wall] at hp
  rw [hnode] at hl
  obtain ⟨Y, v, hY, hYs, hYE⟩ := P231.terminal_wall h.fair oV hp hl
  obtain ⟨m, hm⟩ := id hY
  have hw : comparisonWalls (signs r) (2 * m + 1) = some Y := (P220.comparisonWalls_odd _ _).trans hm
  have hV := P202.valid_of (h.fair.good.valid false) oV
  have hroot : Disjoint (wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0)) (Y.side v) := by
    rcases hC.root with h0 | h0
    · have : wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0) = V.loop.trace := by
        rw [← h0]; simp only [wallTrace, hC.wall]
      rw [this]; exact ((P202.side_disj hV t).mono_left hYs).symm
    · exact h0.mono_right hYs
  have hw0 : comparisonWalls ((baseOf r.2).scalar 0) (2 * m + 1) = some Y := hw
  have hD : CallerAt K13.depth ((baseOf r.2).scalar 0) ((baseOf r.2).roots 0) (2 * m + 1) v [] Y :=
    ⟨hw, ((h.fair.good.valid false).1 _ hY).2.1, Or.inr hroot, by rw [P231.caller_node hw0]; rfl⟩
  obtain ⟨k, hk, hs1, -, hs3, -⟩ := P231.exists_slot hD
  have hkind : (caller r.2.1 k).kind = 0 := hs3.symm.trans rfl
  have hMk : Met r.2.1 k := ⟨hk, by rw [hkind]; decide⟩
  have hdom : (caller r.2.1 k).node.domain = (caller r.2.1 n).node.domain := by
    refine Eq.trans hs1.symm ?_
    rw [P231.caller_node hw0, hnode]
    exact TopologicalSpace.Opens.ext hYE
  have hlk : Live (caller r.2.1 k).node := by
    obtain ⟨t', a', V', hC', e'⟩ := h.own k hMk
    rw [e', P231.caller_kind] at hkind
    have : a' = [] := by
      by_contra h0
      rw [ite_eq_right h0] at hkind
      split_ifs at hkind <;> exact absurd hkind (by decide)
    subst this
    rw [e', P231.caller_node hC'.wall]; exact ⟨rfl, rfl⟩
  rw [← same_layer h hn hMk hdom]
  exact live k hMk (hRD.trans (congrArg points hdom.symm)) hlk

end CriticalFK.P1901
