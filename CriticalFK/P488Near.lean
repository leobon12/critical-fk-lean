import CriticalFK.S48StatementsStep
import CriticalFK.P488Children
import CriticalFK.P488Jumps

/-! P488: nearness to depth `d` is monotone in `ε` at samples where every node is regular; the kernels for the pieces. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

lemma InsideOne.mono {ε ε' : ℝ} (h : ε ≤ ε') {𝒦 : Set (Set ℂ)} {S : Set ST3.Sphere} (H : InsideOne ε 𝒦 S) :
    InsideOne ε' 𝒦 S := by
  obtain ⟨K, hK, h1⟩ := H
  exact ⟨K, hK, fun z hz => (h1 z hz).imp fun u hu => ⟨hu.1, hu.2.trans_le h⟩⟩

lemma SpatialNear.mono {ε ε' : ℝ} (h : ε ≤ ε') {𝒦 : Set (Set ℂ)} {D : S08.Filling} {F : Frame D} {y : LoopDisk}
    (H : SpatialNear ε 𝒦 F y) : SpatialNear ε' 𝒦 F y := by
  obtain ⟨h1, h2, A, B, e, h3, h4, h5, h6⟩ := H
  refine ⟨fun i s t hf p hp => (h1 i s t hf p hp).trans_le h, fun t => ?_, A, B, e, h3, fun i => ?_, fun i hi hc => ?_, fun j hj => ?_⟩
  · exact (h2 t).imp (fun h3 p q hp hq => (h3 p q hp hq).trans_le h) (InsideOne.mono h)
  · exact ⟨(h4 i).1.trans_le h, (h4 i).2.1.trans_le h, (h4 i).2.2.trans_le h⟩
  · exact (h5 i hi hc).imp (fun h7 => h7.trans_le h) (InsideOne.mono h)
  · exact (h6 j hj).imp (fun h7 => h7.trans_le h) (InsideOne.mono h)

lemma PathNear.mono {ε ε' : ℝ} (h : ε ≤ ε') {k : ℕ} {b : S08.SideLengths} {w : List F14.Step} {v : S07.CornerPath}
    (H : PathNear ε k b w v) : PathNear ε' k b w v := by
  obtain ⟨t, h1, h2, h3, l, h4⟩ := H
  exact ⟨t, h1, h2.trans_le h, h3.trans_le h, l, fun s hs => ⟨(h4 s hs).1.trans_le h, (h4 s hs).2.trans_le h⟩⟩

/-- The piece of a jump: its time, side and perimeter. -/
lemma piece_spec {S : StepData} (hS : StepGeometry S) {m : ℕ} {c : S05.PinchDisk S05.D} (hc : S.piece m = some c) :
    ∃ j, S07.jumpEnumeration S.path m = some j ∧ c.time = j.1 ∧ c.side = S07.toBool j.2 ∧
      c.perimeter = |S07.sideJump S.path j.2 j.1| := by
  have hM : S07.MatchedJumps S.branch := hS.2.2.2.2.2.2.1
  unfold StepData.piece at hc
  cases hj : S07.jumpEnumeration S.path m with
  | none => rw [hj] at hc; exact absurd hc (by simp)
  | some j =>
    rw [hj] at hc
    simp only [S07.jumpComponent] at hc
    split_ifs at hc with h
    obtain ⟨c', h1, h2, h3⟩ := Nat.find_spec h
    obtain rfl : c' = c := Option.some.inj (h1.symm.trans hc)
    obtain ⟨a, h4, -, h5, -⟩ := hM.1 _ _ h1
    have ha : a = j.2 := by
      rw [h3] at h4; revert h4; cases a <;> cases j.2 <;> simp [S07.toBool]
    exact ⟨j, rfl, h2, h3, by rw [h5, ha, h2]; rfl⟩

/-- Every node up to depth `d` has a regular step. -/
def Regular (T : TreeSpace Ω) : ℕ → Ω → Prop
  | 0, ω => StepGeometry (T.step ω)
  | d + 1, ω => StepGeometry (T.step ω) ∧ ∀ n, Regular T d (T.shift n ω)

lemma shift_ae (hT : IsDiskTree T) {P : Ω → Prop} (h : ∀ᵐ ω ∂T.law, P ω) : ∀ᵐ ω ∂T.law, ∀ n, P (T.shift n ω) := by
  refine ae_all_iff.2 fun n => ?_
  have h' := h
  rw [← shift_law hT n] at h'
  exact ae_of_ae_map (hT.2.2.2.1 n).aemeasurable h'

lemma regular_ae (hT : IsDiskTree T) (d : ℕ) : ∀ᵐ ω ∂T.law, Regular T d ω := by
  have h := hT.2.2.2.2.2.2.2
  induction d with
  | zero => exact h
  | succ d ih => filter_upwards [h, shift_ae hT ih] with ω h1 h2 using ⟨h1, h2⟩

lemma piece_child {x : FDisk} {b : S08.SideLengths} {w : List F14.Step} {l : List (Piece x.1)} (h : Explores x b w l)
    {i : ℕ} {P : Piece x.1} (hP : l[i]? = some P) : (S08.childPerimeters b w)[i]? = some P.filling.1 := by
  rw [← run_perimeters h.2.2.1, List.getElem?_map, hP]; rfl

lemma run_valid {D : S08.Filling} {E : Piece D} {b : S08.SideLengths} {w : List F14.Step} {l : List (Piece D)}
    (h : Run D E b w l) : ∃ c, S08.runLengths b w = some c := by
  induction h with
  | stop E b h => exact ⟨b, rfl⟩
  | step E b c a w l C E' h1 h2 h3 h4 h5 ih =>
    obtain ⟨c', hc⟩ := ih
    exact ⟨c', by simp [S08.runLengths, h2, hc]⟩

theorem TreeNear.mono {ε ε' : ℝ} (h : ε ≤ ε') : ∀ (d : ℕ) (x : FDisk) (cell : S03.DiskDart x.1.2 → Set ST3.Sphere)
    (ω : Ω) (view : ℂ → ℂ), Regular T d ω → TreeNear T ε d x cell ω view → TreeNear T ε' d x cell ω view
  | 0, x, cell, ω, view, _, H => ⟨H.1.trans_le h, fun a z hz => (H.2 a z hz).imp fun u hu => ⟨hu.1, hu.2.trans_le h⟩⟩
  | d + 1, x, cell, ω, view, hr, H => by
    obtain ⟨⟨h1, h2⟩, b, w, l, h3, h4, m, h5, h6, h7, h8⟩ := H
    refine ⟨⟨h1.trans_le h, fun a z hz => (h2 a z hz).imp fun u hu => ⟨hu.1, hu.2.trans_le h⟩⟩, b, w, l, h3,
      PathNear.mono h h4, ?_⟩
    let g : {n : ℕ // ∃ c, T.piece ω n = some c ∧ ε' ≤ c.perimeter} → {n : ℕ // ∃ c, T.piece ω n = some c ∧ ε ≤ c.perimeter} :=
      fun n => ⟨n.1, n.2.imp fun c hc => ⟨hc.1, h.trans hc.2⟩⟩
    refine ⟨fun n => m (g n), fun n n' hn => Subtype.ext (by
      have := congrArg Subtype.val (h5 hn); exact this), fun n c hc => ?_, fun i p hp hi => ?_, fun n => ?_⟩
    · obtain ⟨a, ha, hn⟩ := h6 (g n) c hc
      exact ⟨a, ha, JumpNear.mono h hn⟩
    · by_cases hex : ∃ n, m n = i
      · obtain ⟨⟨n, c, hc, hce⟩, hn⟩ := hex
        have hlt : c.perimeter < ε' := by
          by_contra hle
          exact hi ⟨n, c, hc, not_lt.1 hle⟩ hn
        obtain ⟨j, hj, e1, e2, e3⟩ := piece_spec hr.1 hc
        obtain ⟨a, ha, y, c', g1, -, -, -, -, -, g2, -⟩ := h6 ⟨n, c, hc, hce⟩ c hc
        have haj : a = j.2 := by
          rw [e2] at ha; revert ha; cases a <;> cases j.2 <;> simp [S07.toBool]
        rw [hn] at g1
        obtain ⟨c₀, hc₀⟩ := run_valid h3.2.2.1
        have g3 := children_step hc₀ g1
        rw [piece_child h3 hp] at g3
        obtain g4 := Option.some.inj g3
        rw [← g4, haj, e1] at g2
        change c.perimeter = |S07.sideJump (T.path ω) j.2 j.1| at e3
        rw [← e3] at g2
        have := (abs_lt.1 g2).2
        linarith
      · push Not at hex
        have := h7 i p hp hex
        linarith
    · obtain ⟨p, hp, hq, H⟩ := h8 (g n)
      exact ⟨p, hp, fun c hc => (hq c hc).trans_le h, TreeNear.mono h d _ _ _ _ (hr.2 n.1) H⟩

theorem Near.mono {ε ε' : ℝ} (h : ε ≤ ε') {d : ℕ} {x : FDisk} {ω : Ω} (hr : Regular T d ω) (H : Near T d ε x ω) :
    Near T d ε' x ω := by
  obtain ⟨F, h1, h2⟩ := H
  exact ⟨F, SpatialNear.mono h h1, TreeNear.mono h d _ _ _ _ hr h2⟩

end CriticalFK.P488
#print axioms CriticalFK.P488.Near.mono
