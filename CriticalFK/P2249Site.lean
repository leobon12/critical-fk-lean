import CriticalFK.P2249
import CriticalFK.P2249Runs
import CriticalFK.P2223
import CriticalFK.P2232
import CriticalFK.P2222

/-! P2249, part 3: the ring of a picked child at one good sample, for all large sizes, without an exploration (`chunk_ring`); limits of the cuts of a slice (`Cuts`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2249
open S08 I01 P1153 P1374 P1514
open P965 (innerBefore)
open P2036 (nd)
open P1995 (TreeName Picks)
open P1481 (FaceLike)
open P2177 (Site)
open P1867 (panelAt RingRun)
open P2223 (near_of over_scale face_port face_row)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks}

theorem picks_sign {v : SurfaceInput} {a : S12.Address} {κ : ℝ} {r n : ℕ} (h : Picks v a true κ r n) : P1823.SignAt v.1 (P598.kid a n) ∧ ∃ k τ, P598.BornAt v a n k τ := by
  obtain ⟨τ, ⟨k, c, h1, h2, h3, -⟩, -⟩ := h
  refine ⟨?_, k, τ, h1⟩
  unfold P1823.SignAt
  rw [P2036.nodeAt_inr h2]; exact h3

/-- What one size knows of the ring of a slice of the child n of b, exposed by the step I. -/
structure Step (y : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) (h i : ℕ) (b : S12.Address) (n : ℕ) (t t' : MosaicTime) (δ : Bool) (E : ℝ) (j I : ℕ) (r : RingPanel (ST1.representative (y.primary.finite j ω).2.1.1.1))
    (z : PeelState (ST1.representative (y.primary.finite j ω).2.1.1.1)) (e : PeelEvent (ST1.representative (y.primary.finite j ω).2.1.1.1)) (s : F14.Side) (runs : List ℕ) (c : FanCaller (ST1.representative (y.primary.finite j ω).2.1.1.1)) : Prop where
  panel : r = facePanel (y.primary.finite j ω).2.1 z e
  event : IsPeelEvent (y.primary.finite j ω).2.1 z e
  exact : P872.Exact z.disk
  step : e.step = .face s runs
  even : ∀ o ≤ runs.length, |((runs.take o).sum : ℝ) - o| ≤ E
  side : 0 < e.child.filling.1 → decide (s = .left) = δ
  outer : chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (i, true, 0) = ((facePanel (y.primary.finite j ω).2.1 z e).interface ⌊(runs.length : ℝ) * mosaicTime u t⌋₊ ⌊(runs.length : ℝ) * mosaicTime u t'⌋₊ true).filter (fun a => a.1 ∈ e.after.disk.boundary)
  inner : chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (i, true, 1) = (facePanel (y.primary.finite j ω).2.1 z e).interface ⌊(runs.length : ℝ) * mosaicTime u t⌋₊ ⌊(runs.length : ℝ) * mosaicTime u t'⌋₊ false
  caller : finiteCaller (y.primary.finite j ω) b = some c
  trace : (requestTrace (y.primary.finite j ω) b)[I]? = some e
  state : requestState (y.primary.finite j ω) b (I + 1) = some e.after
  child : finiteCaller (y.primary.finite j ω) (P598.kid b n) = some (detachedCaller (y.primary.finite j ω).2.1 c e)

/-- **The ring of a picked child.** -/
theorem chunk_ring (S : Site y ω u) {h i : ℕ} (hl : P1311.Legal y.primary ω u h) {A b : S12.Address} {ε : ℚ} {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.chunk A ε t t')) (hb : TreeName (surfaceInput y ω) A b)
    {n : ℕ} (hn : Picks (surfaceInput y ω) b true ε (u.2[i]?.getD 0) n) :
    RingRun y.primary ω (P598.kid b n) (P2067.turned (surfaceInput y ω) (P598.kid b n)) (P598.perimOf (nd (surfaceInput y ω) (P598.kid b n))) (panelAt y.primary ω u h i (.chunk A ε t t')) ∧
      ∃ I : ℕ → ℕ, ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ j in atTop, ∃ z e s runs c, Step y ω u h i b n t t' (!(nd (surfaceInput y ω) (P598.kid b n)).2.2.1) (ε₀ * y.primary.scale j) j (I j) (panelAt y.primary ω u h i (.chunk A ε t t') j) z e s runs c := by
  have hF : FaceLike (.chunk A ε t t') A ε := .inr ⟨t, t', rfl⟩
  have F := P2066.facts_of S.fit
  have hf : P873.Follows y.primary ω A b := P2135.follows_of S.fit hl hr hb
  have hε : 0 < ε := P1311.Positive.asks (b := A) (f := true) hl.positive (List.mem_of_getElem? hr) rfl
  have ek : P598.kid b n = P873.child b n := P1860.kid_child b n
  have des : ∀ᶠ j in atTop, ∃ f, designatedStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u A i = some f ∧ (jumpIndices (y.primary.finite j ω) b (y.primary.scale j) ε true)[u.2[i]?.getD 0]? = some f := by
    filter_upwards [hl.at hr, hf] with j j1 j2
    obtain ⟨z, e, s, runs, f, f1, -⟩ := face_port hr rfl j1
    refine ⟨f, f1, ?_⟩
    have f1' : designatedStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u A i = some f := f1
    unfold designatedStep at f1'
    rw [hr] at f1'
    rw [← P1374.jumps_same j2]
    simpa using f1'
  obtain ⟨I, τ, n', hI, hk1, hk2, hp, hn'⟩ := P2066.select S.fit b hε (cut := (ε : ℝ)) (by exact_mod_cast hε.le) (fun _ _ => Iff.rfl) (f := true) (r := u.2[i]?.getD 0) (des.mono fun j ⟨f, _, h2⟩ => by rw [h2]; rfl).frequently
  obtain rfl := P2067.picks_unique (P2135.tree_fine S.fit) (by exact_mod_cast hε) hn' hn
  have h0 : G (path (nd (surfaceInput y ω) b)) τ ≠ 0 := by
    obtain ⟨-, k, σ, hB⟩ := picks_sign hn
    obtain ⟨g1, g2⟩ := F.jump_of hB
    exact abs_pos.1 (hp ▸ (g2.symm ▸ abs_pos.2 g1 : 0 < P594.perimOf ((surfaceInput y ω).1 (P873.child b n'))))
  have hv : (y.primary.limit ω).tree b = .inr (nd (surfaceInput y ω) b) := F.tree.node b
  have run := (P2137.step_run (h := h) (i := i) (u := u) S.fit S.seen hF hf hv hI h0 (hk1.and hk2)).1
  have ep : P598.perimOf (nd (surfaceInput y ω) (P598.kid b n')) = |G (path (nd (surfaceInput y ω) b)) τ| := by rw [F.perim, ek]; exact hp
  rw [← ep] at run
  refine ⟨run, I, fun ε₀ hε₀ => ?_⟩
  obtain ⟨w, hw, hbit⟩ := S.seen.bits (P598.kid b n')
  have hw' : (y.primary.limit ω).tree (P598.kid b n') = .inr (nd (surfaceInput y ω) (P598.kid b n')) := F.tree.node _
  cases Sum.inr.inj (hw'.symm.trans hw)
  filter_upwards [hl.at hr, hf, des, hk1, hk2, hbit, (S.seen.slice ε₀ hε₀).2 b] with j j1 j2 ⟨f', d1, d2⟩ j3 ⟨e', c, g1, g2, g3⟩ ⟨c', c1, _, c3⟩ j5
  obtain ⟨z, e, s, runs, f, f1, f2, f3, f4, f5, f6, f7, f8⟩ := face_port hr rfl j1
  have hfI : f = I j := Option.some.inj ((f1.symm.trans d1).trans (d2.symm.trans j3))
  subst hfI
  obtain ⟨d, hd⟩ := P1118.caller_of_trace f3
  obtain ⟨z', z1, z2, z3, -⟩ := P872.step_data hd f3
  cases f2.symm.trans z1
  have f3' : (requestTrace (y.primary.finite j ω) b)[I j]? = some e := by rw [← P1374.trace_same j2]; exact f3
  obtain rfl : e' = e := Option.some.inj (g1.symm.trans f3')
  refine ⟨z, e', s, runs, c, f5, z2, z3, f4, fun o ho => ?_, fun h0 => ?_, f7, f8, g2, f3', P1798.state_next f3', by rw [ek]; exact g3⟩
  · have := j5 e' (List.mem_of_getElem? f3') s runs f4 0 o (Nat.zero_le _) ho
    simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at this
    exact this.le
  · have hdet : detachedCaller (y.primary.finite j ω).2.1 c e' = freshCaller (y.primary.finite j ω).2.1 e'.child true := by simp [detachedCaller, f4]
    rw [ek, g3, hdet] at c1
    cases c1
    change (true && physicalDirection (y.primary.finite j ω).2.1 e'.child.outerFlag) = _ at c3
    rw [P1480.face_side z3 z2 f4 h0, ← c3]
    generalize physicalDirection (y.primary.finite j ω).2.1 e'.child.outerFlag = β
    cases β <;> rfl

/-! ### Cuts of a slice -/

/-- Limits of the outer and inner numbers of the cuts of a slice. -/
structure Cuts (y : RawSurfaceData Ω) (ω : Ω) (R : ∀ j, RingPanel (ST1.representative (y.primary.finite j ω).2.1.1.1)) (ρ α β : ℝ) (lo hi : ℕ → ℕ) : Prop where
  le : ∀ j, lo j ≤ hi j
  top : ∀ j, hi j ≤ (R j).outer
  low : Tendsto (fun j => (lo j : ℝ) / y.primary.scale j) atTop (𝓝 (α * ρ))
  high : Tendsto (fun j => (hi j : ℝ) / y.primary.scale j) atTop (𝓝 (β * ρ))
  inLow : Tendsto (fun j => (innerBefore (R j) (lo j) : ℝ) / y.primary.scale j) atTop (𝓝 (α * ρ))
  inHigh : Tendsto (fun j => (innerBefore (R j) (hi j) : ℝ) / y.primary.scale j) atTop (𝓝 (β * ρ))
  inAll : Tendsto (fun j => (innerBefore (R j) (R j).outer : ℝ) / y.primary.scale j) atTop (𝓝 ρ)
  size : Tendsto (fun j => ((hi j - lo j : ℕ) : ℝ) / y.primary.scale j) atTop (𝓝 (β * ρ - α * ρ))
  inSize : Tendsto (fun j => ((innerBefore (R j) (hi j) - innerBefore (R j) (lo j) : ℕ) : ℝ) / y.primary.scale j) atTop (𝓝 (β * ρ - α * ρ))

theorem sub_limit {P : ℕ → ℝ} {f g : ℕ → ℕ} {a b : ℝ} (hle : ∀ j, f j ≤ g j) (hf : Tendsto (fun j => (f j : ℝ) / P j) atTop (𝓝 a)) (hg : Tendsto (fun j => (g j : ℝ) / P j) atTop (𝓝 b)) :
    Tendsto (fun j => ((g j - f j : ℕ) : ℝ) / P j) atTop (𝓝 (b - a)) :=
  (hg.sub hf).congr fun j => by rw [Nat.cast_sub (hle j), sub_div]

theorem cuts_of {R : ∀ j, RingPanel (ST1.representative (y.primary.finite j ω).2.1.1.1)} {b : S12.Address} {left : Bool} {ρ α β : ℝ} (H : RingRun y.primary ω b left ρ R) (B : Balanced y ω R) (h0 : 0 ≤ α) (h1 : α ≤ β) (h2 : β ≤ 1) :
    Cuts y ω R ρ α β (fun j => ⌊((R j).outer : ℝ) * α⌋₊) (fun j => ⌊((R j).outer : ℝ) * β⌋₊) := by
  have le : ∀ j, ⌊((R j).outer : ℝ) * α⌋₊ ≤ ⌊((R j).outer : ℝ) * β⌋₊ := fun j => Nat.floor_le_floor (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
  have top : ∀ j, ⌊((R j).outer : ℝ) * β⌋₊ ≤ (R j).outer := fun j => by
    have := Nat.floor_le_floor (mul_le_of_le_one_right (Nat.cast_nonneg (R j).outer) h2)
    rwa [Nat.floor_natCast] at this
  have l1 := over_scale H (P2137.floor_end H.outer_top h0)
  have l2 := over_scale H (P2137.floor_end H.outer_top (h0.trans h1))
  have i1 := inner_limit H.scale B (.of_forall fun j => (le j).trans (top j)) l1
  have i2 := inner_limit H.scale B (.of_forall top) l2
  exact ⟨le, top, l1, l2, i1, i2, inner_limit H.scale B (.of_forall fun _ => le_rfl) H.outer, sub_limit le l1 l2, sub_limit (fun j => P1648.inner_mono _ (le j)) i1 i2⟩

/-- An interface has the length of its count. -/
theorem reach_of {F : ℕ → List (ℕ × ℕ)} {M : ℕ → ℕ} {P : ℕ → ℝ} {L : ℝ} (hP : Tendsto P atTop atTop) (hM : Tendsto (fun j => (M j : ℝ) / P j) atTop (𝓝 L)) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |((F j).length : ℝ) - M j| ≤ ε * P j) :
    Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 L) := by
  refine P1311.tendsto_of_close fun ε hε => ?_
  filter_upwards [h (ε / 2) (half_pos hε), near_of hP hM (half_pos hε), hP.eventually_gt_atTop 0] with j h1 h3 h4
  have e : ((F j).length : ℝ) / P j - L = (((F j).length : ℝ) - L * P j) / P j := by field_simp
  rw [e, abs_div, abs_of_pos h4, div_le_iff₀ h4]
  rw [abs_le] at h1 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- A number which is off by one has the same limit. -/
theorem pred_limit {P : ℕ → ℝ} {f : ℕ → ℕ} {a : ℝ} (hP : Tendsto P atTop atTop) (hf : Tendsto (fun j => (f j : ℝ) / P j) atTop (𝓝 a)) : Tendsto (fun j => (((f j : ℤ) - 1 : ℤ) : ℝ) / P j) atTop (𝓝 a) := by
  have h := hf.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP)
  rw [sub_zero] at h
  exact h.congr fun j => by push_cast; rw [sub_div]

end CriticalFK.P2249
#print axioms CriticalFK.P2249.chunk_ring
#print axioms CriticalFK.P2249.cuts_of
