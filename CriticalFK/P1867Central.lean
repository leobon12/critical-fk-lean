import CriticalFK.P1867Face
import CriticalFK.P874Central
import CriticalFK.P1312Step

/-! P1867: the central ring at one good sample is a `RingRun` over the blue root. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1867
open I01 S03 P1823 P1377
open P560 (labelAt)
open P1480 (turnTo)

theorem outer_blue {x : PalmSample} {pair} (hp : embeddedCut (markedLoop x) = some pair) : (centralPanel x).outer = palmBlue x := by
  unfold embeddedCut at hp
  dsimp only at hp
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at hp; simp only [Bind.bind, Option.bind] at hp; contradiction
  | some c =>
    rw [hq] at hp
    simp only [Bind.bind, Option.bind] at hp
    split at hp
    case isFalse => contradiction
    case isTrue h =>
    have hpanel : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
        (fun i => ((List.ofFn c.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (h.choose.symm (.inr (i,c.1.val i)))),
        (fun i => (ringBase c.1 c.2.1 c.2.2 i).map (fun a => sideNumber (h.choose.symm a))),
        c.1.val⟩ := by
      unfold centralPanel palmBlue palmRed
      dsimp only
      rw [hq]
      exact dite_eq_left h
    rw [hpanel]

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- **The central ring.** -/
theorem Seen.central_run (S : Seen p ω) :
    RingRun p ω [] false ((p.limit ω).perimeter []) fun j => centralPanel (p.finite j ω) := by
  have hP := S.typ.base.scale
  have hroot : ∀ᶠ j in atTop, ∃ pair, embeddedCut (markedLoop (p.finite j ω)) = some pair ∧
      finiteCaller (p.finite j ω) [] = some (freshCaller (p.finite j ω).2.1 pair.1 true) := by
    filter_upwards [S.typ.conv.caller []] with j ⟨c, hc, _⟩
    have h := hc
    unfold finiteCaller at h
    obtain ⟨pair, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨pair, h1, hc.trans (congrArg some (Option.some.inj h2).symm)⟩
  have hR : Tendsto (fun j => ((centralPanel (p.finite j ω)).outer : ℝ) / p.scale j) atTop (𝓝 ((p.limit ω).perimeter [])) :=
    S.typ.base.blue.congr' (hroot.mono fun j ⟨pair, h, _⟩ => by dsimp only; rw [outer_blue h])
  have hr := hR.eventually_const_lt S.typ.base.len
  have hpos : ∀ᶠ j in atTop, 0 < (centralPanel (p.finite j ω)).outer := by
    filter_upwards [hr, hP.eventually_gt_atTop 0] with j h1 h2
    rw [lt_div_iff₀ h2, zero_mul] at h1
    exact_mod_cast h1
  refine ⟨hP, S.typ.base.len, hR, ?_, fun ε hε => (S.mesh ε hε).1, fun n hn δ hδ => ?_, S.dense ?_, .inl rfl⟩
  · filter_upwards [hroot, hpos] with j ⟨pair, h1, _⟩ h2
    obtain ⟨_, _, -, -, -, -, h, -⟩ := P1646.central_ring h1
    rw [outer_blue h1] at h2 ⊢
    exact fun i => h i h2
  · filter_upwards [hroot, hpos, S.place hn (half_pos hδ)] with j ⟨pair, h1, h2⟩ h3 h4
    obtain ⟨t, t1, t2, t3⟩ := h4 _ h2
    have hf : pair.1.filling.1 = palmBlue (p.finite j ω) := P1178.blue_perimeter h2
    change |((pair.1.boundary.idxOf t : ℕ) : ℝ) / pair.1.filling.1 - _| ≤ _ at t3
    change t ∈ pair.1.boundary at t2
    have hi : pair.1.boundary.idxOf t < palmBlue (p.finite j ω) := by
      rw [← hf, ← P656.boundary_length]; exact List.idxOf_lt_length_iff.2 t2
    obtain ⟨R, _, H, -, b1, -, -, b2, -⟩ := P1646.central_ring h1
    obtain ⟨i, i1, i2⟩ := H.surj _ hi
    have b3 := b2 i i1
    rw [i2, List.getElem?_idxOf t2, Option.getD_some] at b3
    have b4 := b1 i i1
    rw [i2] at b4
    simp only [Bool.false_eq_true, ite_false] at b4
    have hl := P1312.central_label (p.finite j ω) (lo := pair.1.boundary.idxOf t) (hi := pair.1.boundary.idxOf t + 1) (i := i)
      (by rw [b4]) (by rw [b4]; exact Nat.lt_succ_self _) b3
    have hcell : listEdge (p.finite j ω) [] n = targetEdge (p.finite j ω).2.1 (freshCaller (p.finite j ω).2.1 pair.1 true) n := by
      unfold listEdge; rw [h2]; ext y; simp
    rw [hcell]
    refine ⟨pair.1.boundary.idxOf t, by rw [outer_blue h1]; exact hi, ?_, ?_, ?_⟩
    · rw [outer_blue h1, ← hf]
      exact t3.trans_lt (half_lt_self hδ)
    · intro w hw
      simp only [targetEdge, mem_iUnion] at hw
      obtain ⟨t', ht', a, ha, hw⟩ := hw
      cases Option.some.inj (t1.symm.trans ht')
      exact hl _ ha hw
    · obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 t2
      refine ⟨sideOrigin _ (pair.1.dart d), ?_⟩
      simp only [targetEdge, mem_iUnion]
      exact ⟨t, t1, d, hd, P506.sideOrigin_mem_trace _ _⟩
  · filter_upwards [hroot] with j ⟨pair, _, h2⟩ using ⟨_, h2, rfl⟩

end CriticalFK.P1867
#print axioms CriticalFK.P1867.Seen.central_run
