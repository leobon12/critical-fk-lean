import CriticalFK.P2063Plan
import CriticalFK.P1233Path
import CriticalFK.P1380
import CriticalFK.P910Regular

/-! P2107: `P2063.Gap2`. The words of the root caller are near to the limit path and have no unbalanced ring, so `P1233.good_of` gives a near step for
every jump, and every other piece is small. The child of rank `i` is not small, hence it is detached by the near step of some large jump; only the
jump of rank `i` has the right size. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2107
open I01 P579 P1491 P2011 S48 P2063

theorem jumps_finite {v : S07.CornerPath} (ht : v.1 < ⊤) {ε : ℝ} (hε : 0 < ε) :
    {m | (S07.jumpEnumeration v m).isSome ∧ ε ≤ S07.jumpSize v m}.Finite := by
  refine Finite.of_finite_image ((P488.big_finite v v.1.toNNReal hε).subset ?_) (f := fun m => (S07.jumpEnumeration v m).getD (0, .left)) ?_
  · rintro _ ⟨m, ⟨hs, hm⟩, rfl⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hs
    have hJ := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩
    simp only [hj, Option.getD_some]
    refine ⟨hJ.1, ?_, ?_⟩
    · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ht.ne]; exact hJ.2.1.le
    · rw [← P660.jumpSize_eq hj]; exact hm
  · intro m hm m' hm' he
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hm.1
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 hm'.1
    simp only [hj, hj', Option.getD_some] at he
    subst he
    exact (P142.isJumpEnumeration.2 v).2 m m' j hj hj'

theorem detached_disk {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) :
    (detachedCaller x c e).disk = e.child := by
  unfold detachedCaller
  split
  · rfl
  · dsimp only; split_ifs <;> rfl

/-- The perimeter of a detached disk in the list of the word. -/
theorem child_perimeter {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {s : ℕ} {e}
    (h : (callerTrace x c)[s]? = some e) : (S08.childPerimeters (callerSplit x c) (callerSteps x c))[s]? = some e.child.filling.1 := by
  have ht : (c.target x).isSome := by
    by_contra hn
    rw [P910.trace_nil (Option.not_isSome_iff_eq_none.1 hn)] at h
    simp at h
  obtain ⟨r, hr⟩ := P910.caller_perimeters c ht
  rw [hr, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 h).1), List.getElem?_map, h]
  rfl

section Fan
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)}

/-- The child of rank `i` comes from a step, and its size. -/
theorem kid_step (S : Coupled Φ q) (red : Bool) (hq : P1178.RegularPair Φ q) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ c, IsRoot (S.x j) red c → ∃ (s : ℕ) (ev : PeelEvent (ST1.representative (S.x j).2.1.1.1)) (d : FanCaller (ST1.representative (S.x j).2.1.1.1)), (callerTrace (S.x j).2.1 c)[s]? = some ev ∧ IsKid (S.x j) red i d ∧ d.disk = ev.child ∧
      |(ev.child.filling.1 : ℝ) / c.disk.filling.1 - S07.jumpSize (stepOf Φ q red).path (bySize (stepOf Φ q red).path i)| < ε := by
  have hr := S.run.pos
  have hA := P660.perAt_tendsto S.run.placed red []
  have hB := P660.perAt_tendsto S.run.placed red [i]
  have e0 : Φ.size (q.2 red) [] = 1 := rfl
  have e1 : Φ.size (q.2 red) [i] = S07.jumpSize (stepOf Φ q red).path (bySize (stepOf Φ q red).path i) := by
    change S07.jumpSize _ (bySize _ i) * 1 = _
    rw [mul_one]; rfl
  have hJ := P660.size_pos (hq red).2.1 [i] []
  change 0 < Φ.size (q.2 red) [i] at hJ
  rw [e1] at hB hJ
  rw [e0, mul_one] at hA
  set J := S07.jumpSize (stepOf Φ q red).path (bySize (stepOf Φ q red).path i)
  have hR := hB.div hA hr.ne'
  rw [mul_div_cancel_left₀ _ hr.ne'] at hR
  have hreg := (hq red).1.regular []
  have hlife : 0 < (Φ.path (q.2 red) []).1.toReal := ENNReal.toReal_pos hreg.1.ne' hreg.2.1.ne
  obtain ⟨i', hi'⟩ : ∃ i', sideAddress red [i] = P873.child (sideAddress red []) i' := by
    cases red
    · exact ⟨i, by simp [sideAddress, P873.child]⟩
    · exact ⟨i, by simp [sideAddress, P873.child]⟩
  filter_upwards [(S.run.placed (min (Φ.path (q.2 red) []).1.toReal (J / 2)) (by positivity)).2 red [], (S.run.placed 1 one_pos).2 red [i],
    Metric.tendsto_nhds.1 hR (min ε (J / 2)) (by positivity), hA.eventually_const_lt hr] with j ⟨c', hc', hnear⟩ ⟨d, hd, _⟩ h3 h4 c hc
  obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
  simp only [Pi.div_apply] at h3
  rw [div_div_div_cancel_right₀ (S.pos j).ne', P660.perAt_eq hc', P660.perAt_eq hd, Real.dist_eq] at h3
  rw [P660.perAt_eq hc'] at h4
  have hK : (0:ℝ) < c'.disk.filling.1 := by
    have := mul_pos h4 (S.pos j)
    rwa [div_mul_cancel₀ _ (S.pos j).ne'] at this
  have hd' := hd
  rw [hi'] at hd'
  obtain ⟨s, e, c'', g1, g2, g3⟩ := P1380.from_trace hc' hd' fun ht => by
    have h5 := P1380.terminal_small (hnear.2.2.2.2.2.2.2.2.2 trivial) (min_le_left _ _) ht
    rw [← div_lt_iff₀ hK] at h5
    have h6 := (abs_lt.1 (h3.trans_le (min_le_right _ _))).1
    linarith [min_le_right (Φ.path (q.2 red) []).1.toReal (J / 2)]
  obtain rfl : c'' = c' := Option.some.inj (g2.symm.trans hc')
  have hde : d.disk = e.child := by
    rw [hd'] at g3
    rw [Option.some.inj g3, detached_disk]
  refine ⟨s, e, d, by simpa [requestTrace, hc'] using g1, hd, hde, ?_⟩
  rw [← hde]
  exact h3.trans_le (min_le_left _ _)

/-- Number and word of the root caller; harmless values if there is none. -/
def K (S : Coupled Φ q) (red : Bool) (j : ℕ) : ℕ := (finiteCaller (S.x j) (sideAddress red [])).elim j fun c => c.disk.filling.1
def W (S : Coupled Φ q) (red : Bool) (j : ℕ) : P488.Word :=
  (finiteCaller (S.x j) (sideAddress red [])).elim (⟨0, 0⟩, []) fun c => (callerSplit (S.x j).2.1 c, callerSteps (S.x j).2.1 c)

variable {S : Coupled Φ q} {red : Bool}

theorem K_eq {j : ℕ} {c} (h : IsRoot (S.x j) red c) : K S red j = c.disk.filling.1 := by
  unfold K; rw [show finiteCaller (S.x j) (sideAddress red []) = some c from h]; rfl
theorem W_eq {j : ℕ} {c} (h : IsRoot (S.x j) red c) : W S red j = (callerSplit (S.x j).2.1 c, callerSteps (S.x j).2.1 c) := by
  unfold W; rw [show finiteCaller (S.x j) (sideAddress red []) = some c from h]; rfl

theorem root_ev (S : Coupled Φ q) (red : Bool) : ∀ᶠ j in atTop, ∃ c, IsRoot (S.x j) red c :=
  ((S.run.placed 1 one_pos).2 red []).mono fun _ ⟨c, h, _⟩ => ⟨c, h⟩

theorem ratio (S : Coupled Φ q) (red : Bool) : Tendsto (fun j => (K S red j : ℝ) / S.P j) atTop (𝓝 q.1) :=
  Metric.tendsto_nhds.2 fun ε hε => ((S.run.placed ε hε).2 red []).mono fun j ⟨c, h1, h2⟩ => by
    have := h2.1
    rw [show Φ.size (q.2 red) [] = 1 from rfl, mul_one] at this
    rw [K_eq h1]; exact this

theorem K_top (S : Coupled Φ q) (red : Bool) : Tendsto (K S red) atTop atTop := by
  refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
  exact ((ratio S red).pos_mul_atTop S.run.pos S.scale).congr fun j => div_mul_cancel₀ _ (S.pos j).ne'

theorem valid (S : Coupled Φ q) (red : Bool) (j : ℕ) : (S08.runLengths (W S red j).1 (W S red j).2).isSome := by
  unfold W
  cases h : finiteCaller (S.x j) (sideAddress red []) with
  | none => rfl
  | some c =>
    have := P661.callerSides_run (S.x j).2.1 c (callerSteps (S.x j).2.1 c).length
    rw [List.take_length] at this
    simp [this]

theorem words_near (S : Coupled Φ q) (red : Bool) : P1233.NearWords (K S red) (W S red) (stepOf Φ q red).path := by
  intro ε hε
  filter_upwards [(S.run.placed ε hε).2 red []] with j ⟨c, h1, h2⟩
  rw [K_eq h1, W_eq h1]
  exact h2.2.2.2.2.2.2.2.2.2 trivial

theorem words_calm (hS : S.Slices red) : P1233.CalmWords (K S red) (W S red) := by
  intro δ hδ ε hε
  have hr := S.run.pos
  obtain ⟨η, hη, e1, e2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ q.1 / 2 * (δ / 2) ∧ η ≤ q.1 / 2 * (ε * (δ / 2)) :=
    ⟨min (q.1 / 2 * (δ / 2)) (q.1 / 2 * (ε * (δ / 2))), by positivity, min_le_left _ _, min_le_right _ _⟩
  filter_upwards [hS η hη, root_ev S red, (ratio S red).eventually_const_lt (half_lt_self hr)] with j h1 ⟨c, hc⟩ h2 s runs hm hbig
  rw [W_eq hc] at hm
  obtain ⟨u, hu⟩ := List.getElem?_of_mem hm
  have h3 := h1 c hc u s runs hu
  have hP := S.pos j
  rw [lt_div_iff₀ hP] at h2
  have hK : (0:ℝ) < K S red j := lt_trans (by positivity) h2
  have b1 : η * S.P j ≤ δ / 2 * K S red j := by
    calc _ ≤ q.1 / 2 * (δ / 2) * S.P j := by gcongr
      _ = δ / 2 * (q.1 / 2 * S.P j) := by ring
      _ ≤ _ := by gcongr
  have b2 : η * S.P j ≤ ε * (δ / 2 * K S red j) := by
    calc _ ≤ q.1 / 2 * (ε * (δ / 2)) * S.P j := by gcongr
      _ = ε * (δ / 2 * (q.1 / 2 * S.P j)) := by ring
      _ ≤ _ := by gcongr
  have hlen : δ / 2 * K S red j ≤ runs.length := by
    rcases hbig with h4 | h4
    · nlinarith [mul_pos hδ hK]
    · have h5 := h3 0 runs.length (Nat.zero_le _) le_rfl
      simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero, List.take_length] at h5
      linarith [(abs_lt.1 h5).2]
  have hl0 : (0:ℝ) < runs.length := lt_of_lt_of_le (by positivity) hlen
  rintro ⟨i, hi, hbad⟩
  have h5 := h3 0 i (Nat.zero_le _) hi
  simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at h5
  rw [← sub_div, abs_div, abs_of_pos hl0, gt_iff_lt, lt_div_iff₀ hl0] at hbad
  have h6 : ε * (δ / 2 * K S red j) ≤ ε * runs.length := by gcongr
  linarith

/-- **One sample.** -/
theorem step_at (hq : P1178.RegularPair Φ q) (hN : Nice Φ q) (hS : S.Slices red) {i : ℕ} {c' : S05.PinchDisk S05.D}
    (hc : (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c') : ∃ σ, S.StepAt red i c' σ := by
  set v := (stepOf Φ q red).path with hv
  set n := bySize v i with hn
  have hreg : S07.CornerRegular v := (hq red).1.regular []
  have hR : v ∈ P660.RankSet := (hq red).2.2 []
  obtain ⟨a, hja, hJ⟩ := P489.exists_isJ (hN.step red []) hc
  change S07.jumpEnumeration v n = some (c'.time, a) at hja
  have hns : (S07.jumpEnumeration v n).isSome := by rw [hja]; rfl
  have hJp := P660.jump_pos hns
  obtain ⟨σ, hG⟩ := P1233.good_of (K_top S red) (valid S red) ⟨hreg.1, hreg.2.1, hreg.2.2.1⟩ (words_near S red) (words_calm hS)
  set J := S07.jumpSize v n with hJd
  -- the near step of a jump of another size detaches a disk of another size
  have hother : ∀ᶠ j in atTop, ∀ m ∈ {m | (S07.jumpEnumeration v m).isSome ∧ J / 4 ≤ S07.jumpSize v m}, m ≠ n →
      |(P488.childAt (W S red j) (σ j m (W S red j, v)) : ℝ) / K S red j - S07.jumpSize v m| < |S07.jumpSize v m - J| / 2 := by
    refine (eventually_all_finite (jumps_finite hreg.2.1 (by positivity))).2 fun m hm => ?_
    by_cases hmn : m = n
    · exact .of_forall fun _ h => absurd hmn h
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hm.1
      have h0 : 0 < |S07.jumpSize v m - J| := abs_pos.2 (sub_ne_zero.2 fun he => hmn (hR.1 m n hm.1 hns he))
      filter_upwards [hG.near m b hb _ (half_pos h0)] with j hj _
      rw [P660.jumpSize_eq hb] at hj ⊢
      exact P488.near_child (valid S red j) hj
  have hsize : ∀ᶠ j in atTop, ∀ c, IsRoot (S.x j) red c → ∃ (s : ℕ) (ev : PeelEvent (ST1.representative (S.x j).2.1.1.1)) (d : FanCaller (ST1.representative (S.x j).2.1.1.1)), (callerTrace (S.x j).2.1 c)[s]? = some ev ∧ IsKid (S.x j) red i d ∧
      d.disk = ev.child ∧ |(ev.child.filling.1 : ℝ) / c.disk.filling.1 - J| < J / 4 ∧
      ∀ m ∈ {m | (S07.jumpEnumeration v m).isSome ∧ J / 4 ≤ S07.jumpSize v m}, m ≠ n →
        |(ev.child.filling.1 : ℝ) / c.disk.filling.1 - J| < |S07.jumpSize v m - J| / 2 := by
    have hF := jumps_finite hreg.2.1 (show 0 < J / 4 by positivity)
    obtain ⟨ε, h1, h2, h3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ J / 4 ∧
        ∀ m ∈ {m | (S07.jumpEnumeration v m).isSome ∧ J / 4 ≤ S07.jumpSize v m}, m ≠ n → ε ≤ |S07.jumpSize v m - J| / 2 := by
      have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ m ∈ {m | (S07.jumpEnumeration v m).isSome ∧ J / 4 ≤ S07.jumpSize v m}, m ≠ n →
          ε ≤ |S07.jumpSize v m - J| / 2 := by
        refine (eventually_all_finite hF).2 fun m hm => ?_
        by_cases hmn : m = n
        · exact .of_forall fun _ h => absurd hmn h
        · have h0 : 0 < |S07.jumpSize v m - J| := abs_pos.2 (sub_ne_zero.2 fun he => hmn (hR.1 m n hm.1 hns he))
          have h6 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ |S07.jumpSize v m - J| / 2 := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (half_pos h0))
          exact h6.mono fun _ h _ => h
      have h5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ J / 4 := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by positivity))
      obtain ⟨ε, ⟨a1, a2⟩, a3⟩ := ((h4.and h5).and self_mem_nhdsWithin).exists
      exact ⟨ε, a3, a2, a1⟩
    filter_upwards [kid_step S red hq i h1] with j hj c hc
    obtain ⟨s, ev, d, g1, g2, g3, g4⟩ := hj c hc
    exact ⟨s, ev, d, g1, g2, g3, g4.trans_le h2, fun m hm hmn => g4.trans_le (h3 m hm hmn)⟩
  refine ⟨fun j => σ j n (W S red j, v), fun ε hε => ?_⟩
  filter_upwards [hG.near n _ hja ε hε, hG.late (J / 4) (by positivity), hother, hsize, (K_top S red).eventually_gt_atTop 0]
    with j h1 h2 h3 h4 h5 c hc
  obtain ⟨s, ev, d, g1, g2, g3, g4, g5⟩ := h4 c hc
  have hK : (0:ℝ) < c.disk.filling.1 := by rw [← K_eq hc]; exact_mod_cast h5
  have hp : (S08.childPerimeters (W S red j).1 (W S red j).2)[s]? = some ev.child.filling.1 := by
    rw [W_eq hc]; exact child_perimeter g1
  obtain ⟨m, b, k1, k2, k3⟩ := h2 s _ hp (by
    rw [K_eq hc]
    have := (abs_lt.1 g4).1
    have h6 : J / 2 < (ev.child.filling.1 : ℝ) / c.disk.filling.1 := by linarith
    rw [lt_div_iff₀ hK] at h6
    linarith)
  have hm : m ∈ {m | (S07.jumpEnumeration v m).isSome ∧ J / 4 ≤ S07.jumpSize v m} :=
    ⟨by rw [k1]; rfl, by rw [P660.jumpSize_eq k1]; exact k2⟩
  have hmn : m = n := by
    by_contra hmn
    have a1 := h3 m hm hmn
    have a2 := g5 m hm hmn
    rw [k3, show P488.childAt (W S red j) s = ev.child.filling.1 by unfold P488.childAt; rw [hp]; rfl, K_eq hc] at a1
    have a3 := abs_sub_le (S07.jumpSize v m) ((ev.child.filling.1 : ℝ) / c.disk.filling.1) J
    rw [abs_sub_comm (S07.jumpSize v m) ((ev.child.filling.1 : ℝ) / c.disk.filling.1)] at a3
    linarith
  subst hmn
  refine ⟨⟨ev, d, by rw [k3]; exact g1, g2, g3⟩, a, hJ.side, ?_⟩
  generalize σ j n (W S red j, v) = u at h1 ⊢
  rw [K_eq hc, W_eq hc] at h1
  obtain ⟨y, e, l1, l2, l3, l4, l5, l6, l7, l8, -⟩ := h1
  exact ⟨y, e, l1, l2, l3, l4, l5, l6, l7, l8⟩
end Fan

/-- **The step of a fixed jump.** -/
theorem Gap2_of : CriticalFK.P2063.Gap2 := by
  intro Ω Z _ _ _ _ T Φ hΦ _
  filter_upwards [nice_ae hΦ, P1178.regularPair_ae hΦ] with q h1 h2 S red hS i c' hc
  exact step_at h2 h1.1 hS hc

end CriticalFK.P2107
#print axioms CriticalFK.P2107.Gap2_of
