import CriticalFK.P1895Defs
import CriticalFK.P1197
import CriticalFK.P1243Count
import CriticalFK.P1084Measurable
import CriticalFK.P365Hull

/-! P1895: the signed count as a sum over loops; for tests of mass in 4ℤ it depends, modulo 2π, only on the walls inside a ball which is surrounded by a wall. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1895
open S10 P1166 P203

/-- The contribution of the wall of S along the loop L (0 if there is none). -/
def val (χ : ℂ → ℝ) (S : WallSystem) (L : ST3.Loop) : ℝ :=
  if h : ∃ W, Occurs S W ∧ W.loop = L then term χ h.choose else 0

variable {p q : Bool} {S T : WallSystem} {χ : ℂ → ℝ} {ε : ℝ}

theorem wall_unique (hS : ValidSystem p S) {W V : S10.Wall} (hW : Occurs S W) (hV : Occurs S V) (h : W.loop = V.loop) : W = V := by
  obtain ⟨n, hn⟩ := hW
  obtain ⟨m, hm⟩ := hV
  have := hS.2.1 n m W V hn hm h
  subst this
  exact Option.some.inj (hn.symm.trans hm)

theorem val_eq (hS : ValidSystem p S) {W : S10.Wall} (hW : Occurs S W) : val χ S W.loop = term χ W := by
  have h : ∃ V, Occurs S V ∧ V.loop = W.loop := ⟨W, hW, rfl⟩
  rw [val, dite_eq_left h, wall_unique hS h.choose_spec.1 hW h.choose_spec.2]

theorem val_none {L : ST3.Loop} (h : ¬ ∃ W, Occurs S W ∧ W.loop = L) : val χ S L = 0 := dite_eq_right h

theorem term_same {W V : S10.Wall} (h : SameWall W V) : term χ W = term χ V := by
  rw [term, term, leftSign, leftSign, h.1, h.2.1]

theorem val_same (hS : ValidSystem p S) (hT : ValidSystem q T) (h : SameSystem S T) (L : ST3.Loop) : val χ S L = val χ T L := by
  by_cases h1 : ∃ W, Occurs S W ∧ W.loop = L
  · obtain ⟨W, hW, rfl⟩ := h1
    obtain ⟨V, hV, e⟩ := h.1 W hW
    rw [val_eq hS hW, term_same e, e.1, val_eq hT hV]
  · have h2 : ¬ ∃ W, Occurs T W ∧ W.loop = L := by
      rintro ⟨V, hV, rfl⟩
      obtain ⟨W, hW, e⟩ := h.2 V hV
      exact h1 ⟨W, hW, e.1⟩
    rw [val_none h1, val_none h2]

/-- The loops of S of diameter at least ε. -/
def bigL (ε : ℝ) (S : WallSystem) : Set ST3.Loop := {L | (∃ W, Occurs S W ∧ W.loop = L) ∧ ε ≤ L.diameter}

theorem bigL_finite (hS : ValidSystem p S) (hε : 0 < ε) : (bigL ε S).Finite := by
  refine ((hS.2.2.1 ε hε).image fun n => (selectedWall S n).loop).subset ?_
  rintro _ ⟨⟨W, ⟨n, hn⟩, rfl⟩, h⟩
  exact ⟨n, ⟨W, hn, h⟩, by simp [selectedWall, hn]⟩

theorem cut_loops (hS : ValidSystem p S) (χ : ℂ → ℝ) (ε : ℝ) :
    cut χ ε S = ∑' L : ST3.Loop, if ε ≤ L.diameter then val χ S L else 0 := by
  let e : {n : ℕ | (S n).isSome} → {L : ST3.Loop | ∃ W, Occurs S W ∧ W.loop = L} := fun n =>
    ⟨(selectedWall S n).loop, _, ⟨n, occupied_selectedWall n.2⟩, rfl⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      exact Subtype.ext (hS.2.1 a b _ _ (occupied_selectedWall a.2) (occupied_selectedWall b.2) (congrArg Subtype.val h))
    · rintro ⟨_, W, ⟨n, hn⟩, rfl⟩
      exact ⟨⟨n, by simp [hn]⟩, Subtype.ext (by simp [e, selectedWall, hn])⟩
  let f : ST3.Loop → ℝ := fun L => if ε ≤ L.diameter then val χ S L else 0
  have h1 : cut χ ε S = ∑' n : {n : ℕ | (S n).isSome}, f (e n) := by
    let g : ℕ → ℝ := fun n => f (selectedWall S n).loop
    refine Eq.trans ?_ (tsum_subtype {n : ℕ | (S n).isSome} g).symm
    refine tsum_congr fun n => ?_
    by_cases hn : (S n).isSome
    · rw [indicator_of_mem (by exact hn)]
      simp only [hn, true_and, g, f]
      rw [val_eq hS ⟨n, occupied_selectedWall hn⟩]
    · rw [indicator_of_notMem (by exact hn), ite_eq_right (fun h => hn h.1)]
  have h2 : (∑' L : {L : ST3.Loop | ∃ W, Occurs S W ∧ W.loop = L}, f L) = ∑' L, f L := by
    refine (tsum_subtype _ f).trans (tsum_congr fun L => ?_)
    by_cases h : ∃ W, Occurs S W ∧ W.loop = L
    · rw [indicator_of_mem (by exact h)]
    · rw [indicator_of_notMem (by exact h)]; simp only [f, val_none h, ite_self]
  rw [h1]
  refine Eq.trans ?_ h2
  exact (Equiv.ofBijective e he).tsum_eq fun L : {L : ST3.Loop | ∃ W, Occurs S W ∧ W.loop = L} => f L

/-- As a finite sum, over any finite set which contains the big loops. -/
theorem cut_sum (hS : ValidSystem p S) (χ : ℂ → ℝ) (ε : ℝ) (F : Finset ST3.Loop) (hF : bigL ε S ⊆ F) :
    cut χ ε S = ∑ L ∈ F, if ε ≤ L.diameter then val χ S L else 0 := by
  rw [cut_loops hS]
  refine tsum_eq_sum fun L hL => ?_
  split_ifs with h
  · exact val_none fun h2 => hL (hF ⟨h2, h⟩)
  · rfl

theorem cut_same (hS : ValidSystem p S) (hT : ValidSystem q T) (h : SameSystem S T) (χ : ℂ → ℝ) (ε : ℝ) : cut χ ε S = cut χ ε T := by
  rw [cut_loops hS, cut_loops hT]
  exact tsum_congr fun L => by rw [val_same hS hT h]

/-- The integer multiples of 2π. -/
abbrev turns : AddSubgroup ℝ := AddSubgroup.zmultiples (2 * Real.pi)

theorem cis_turns {x : ℝ} (h : x ∈ turns) : cis x = 1 := by
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  rw [cis]
  refine Complex.exp_eq_one_iff.2 ⟨n, ?_⟩
  push_cast [zsmul_eq_mul]; ring

theorem cis_shift {x y : ℝ} (h : x - y ∈ turns) : cis x = cis y := by
  have : x = (x - y) + y := by ring
  rw [this, P201.cis_add, cis_turns h, one_mul]

/-- A connected set which contains the test and misses the loop: the loop counts a multiple of 2π. -/
theorem term_turns {W : S10.Wall} {K : Set ℂ} (hK : IsPreconnected (pt '' K)) (hχ : tsupport χ ⊆ K) (hd : Disjoint (pt '' K) W.loop.trace)
    {k : ℤ} (hm : ∫ z, χ z = 4 * k) : term χ W ∈ turns := by
  have key : ∃ j : ℤ, inMass χ W.loop = 4 * j := by
    unfold inMass awayMass
    split_ifs
    · exact ⟨0, by simp⟩
    · by_cases h : ∃ z ∈ K, pt z ∈ awayRegion W.loop poleLoop
      · obtain ⟨z, hz, h1, h2⟩ := h
        refine ⟨k, ?_⟩
        rw [← hm]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => image_eq_zero_of_notMem_tsupport fun hw2 => hw ?_
        have hwK : pt w ∈ pt '' K := mem_image_of_mem _ (hχ hw2)
        have hc : pt w ∈ connectedComponentIn W.loop.traceᶜ (pt z) :=
          hK.subset_connectedComponentIn (mem_image_of_mem _ hz) (fun x hx hx2 => hd.le_bot ⟨hx, hx2⟩) hwK
        exact ⟨fun h5 => hd.le_bot ⟨hwK, h5⟩, by rw [← connectedComponentIn_eq hc]; exact h2⟩
      · refine ⟨0, ?_⟩
        push_cast; rw [mul_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun w hw => image_eq_zero_of_notMem_tsupport fun hw2 => h ⟨w, hχ hw2, hw⟩
  obtain ⟨j, hj⟩ := key
  rw [term, hj, heightGap]
  unfold leftSign
  split_ifs
  · exact AddSubgroup.mem_zmultiples_iff.2 ⟨2 * j, by rw [zsmul_eq_mul]; push_cast; ring⟩
  · exact AddSubgroup.mem_zmultiples_iff.2 ⟨-(2 * j), by rw [zsmul_eq_mul]; push_cast; ring⟩

theorem outside_connected {ρ : ℝ} (hρ : 0 < ρ) : IsPreconnected (S43.disk ρ)ᶜ := by
  have h1 : IsPreconnected (pt '' (Metric.closedBall (0:ℂ) ρ)ᶜ) :=
    (P365.compl_closedBall 0 hρ.le).image _ OnePoint.continuous_coe.continuousOn
  refine h1.subset_closure ?_ fun x hx => ?_
  · rintro _ ⟨w, hw, rfl⟩ ⟨u, hu, he⟩
    exact hw (OnePoint.coe_injective he ▸ Metric.ball_subset_closedBall hu)
  · induction x using OnePoint.rec with
    | infty =>
      rw [_root_.mem_closure_iff]
      intro V hV hxV
      have hC : IsClosed (pt '' Metric.closedBall (0:ℂ) ρ) := ((isCompact_closedBall (0:ℂ) ρ).image OnePoint.continuous_coe).isClosed
      obtain ⟨w, hw⟩ := (OnePoint.denseRange_coe (X := ℂ)).exists_mem_open (hV.inter hC.isOpen_compl)
        ⟨_, hxV, by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz⟩
      exact ⟨_, hw.1, w, fun h => hw.2 ⟨w, h, rfl⟩, rfl⟩
    | coe z =>
      refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ ?_)
      rw [closure_compl, interior_closedBall _ hρ.ne']
      exact fun h => hx (mem_image_of_mem _ h)

/-- A wall which leaves a surrounded ball misses the inner ball. -/
theorem misses (hS : ValidSystem p S) {n : ℕ} {r : ℝ} (hs : P1197.Surrounds n r S) {W : S10.Wall} (hW : Occurs S W)
    (ho : ¬ W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) : Disjoint (pt '' Metric.closedBall 0 r) W.loop.trace := by
  obtain ⟨V, s, hV, ht, hp, hb⟩ := hs
  have hne : V.loop ≠ W.loop := fun h => ho (h ▸ ht)
  have hd := hS.2.2.2 V W hV hW hne
  have hv := (hS.1 V hV).1
  have h2 := P209.sides hv s
  have hdisk : pole ∉ S43.disk ((n : ℝ) + 1) := by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have hpt : pole ∈ V.side s.opp := by
    have : pole ∈ V.side s ∪ V.side s.opp := by rw [h2.union]; exact fun h => hdisk (ht h)
    exact this.resolve_left hp
  have hcomp : (S43.disk ((n : ℝ) + 1))ᶜ ⊆ V.side s.opp := by
    have hc : IsPreconnected (S43.disk ((n : ℝ) + 1))ᶜ := outside_connected (by positivity)
    rw [← h2.symm.compA hpt]
    exact hc.subset_connectedComponentIn hdisk fun x hx hx2 => hx (ht hx2)
  have hW2 : W.loop.trace ⊆ V.side s.opp := by
    obtain ⟨x, hx, hx2⟩ := not_subset.1 ho
    have h3 := hcomp hx2
    rw [← h2.symm.compA h3]
    exact (P209.isPreconnected_trace _).subset_connectedComponentIn hx fun y hy hy2 => hd.le_bot ⟨hy2, hy⟩
  exact (h2.disj.mono_left hb).mono_right hW2

/-- **Locality of the signed count modulo 2π.** -/
theorem cut_agree (hS : ValidSystem p S) (hT : ValidSystem p T) {n : ℕ} (h : P1243.Agree n S T) {r : ℝ} (hr : 0 ≤ r) (hs : P1197.Surrounds n r S)
    (hχ : tsupport χ ⊆ Metric.closedBall 0 r) {k : ℤ} (hm : ∫ z, χ z = 4 * k) (hε : 0 < ε) : cis (cut χ ε S) = cis (cut χ ε T) := by
  have hsT : P1197.Surrounds n r T := by
    obtain ⟨V, s, hV, ht, h'⟩ := hs
    exact ⟨V, s, (h V ht).1 hV, ht, h'⟩
  have hK : IsPreconnected (pt '' Metric.closedBall (0:ℂ) r) := (convex_closedBall _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  let F := (bigL_finite hS hε).toFinset ∪ (bigL_finite hT hε).toFinset
  rw [cut_sum hS χ ε F (by intro L hL; simp [F, hL]), cut_sum hT χ ε F (by intro L hL; simp [F, hL])]
  refine cis_shift ?_
  rw [← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun L _ => ?_
  split_ifs with hL
  swap; · simp
  by_cases hd : L.trace ⊆ S43.disk ((n : ℝ) + 1)
  · have e : val χ S L = val χ T L := by
      by_cases h1 : ∃ W, Occurs S W ∧ W.loop = L
      · obtain ⟨W, hW, rfl⟩ := h1
        rw [val_eq hS hW, val_eq hT ((h W hd).1 hW)]
      · have h2 : ¬ ∃ W, Occurs T W ∧ W.loop = L := by
          rintro ⟨V, hV, rfl⟩
          exact h1 ⟨V, (h V hd).2 hV, rfl⟩
        rw [val_none h1, val_none h2]
    rw [e, sub_self]; exact zero_mem _
  · have h0 : ∀ {R : WallSystem}, ValidSystem p R → P1197.Surrounds n r R → val χ R L ∈ turns := by
      intro R hR hsR
      by_cases h1 : ∃ W, Occurs R W ∧ W.loop = L
      · obtain ⟨W, hW, rfl⟩ := h1
        rw [val_eq hR hW]
        exact term_turns hK hχ (misses hR hsR hW hd) hm
      · rw [val_none h1]; exact zero_mem _
    exact sub_mem (h0 hS hs) (h0 hT hsT)

theorem measurable_term (χ : PlaneTest) : Measurable fun W : S10.Wall => term χ W := by
  have h1 : Measurable fun W : S10.Wall => leftSign W := by
    exact Measurable.ite P1084.measurableSet_pole_left measurable_const measurable_const
  exact (h1.const_mul _).mul ((measurable_inMass χ).comp P206.measurable_wallCode.fst)

theorem measurable_cut (χ : PlaneTest) (ε : ℝ) : Measurable fun S : WallSystem => cut χ ε S := by
  refine Measurable.tsum fun n => Measurable.ite ?_ ((measurable_term χ).comp (measurable_selectedWall n)) measurable_const
  exact (measurableSet_wallSlot n).inter (((P38.measurable_loopDiameter).comp (P206.measurable_wallCode.fst.comp (measurable_selectedWall n))) measurableSet_Ici)

end CriticalFK.P1895
