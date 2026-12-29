import CriticalFK.P231Node
import CriticalFK.S44StatementsNodes

/-! P231, part (4), deterministic half: the whole tree. If all nodes of the jump trees of two inputs are good and the inputs differ by an
automorphism of the disk, then the uncharted trees agree at every node, with the same fractions. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S05
open S04 (DiskAut autMap CircleLength)
open S07 (LaunchState Node freshMarked)
open S11 (unchartedLaunch)

/-! ## The tree over the exploration of S44 (words of `S11.jumpDescend`, `S11.jumpStates`) -/

abbrev launchDescend := S44.launchDescend

def launchStates (d : S05.D) (c : ℝ) (J : Fld dWin) (u : Node → ℝ) : Node → Option LaunchState :=
  launchDescend u [] (some (S44.initialLaunch (freshMarked d (u [])) c J))

/-- The input of a launch is good. -/
def GoodState (st : LaunchState) : Prop :=
  GoodNode st.constant (st.branch.parent.disk, st.branch.parent.target) st.auxiliary

/-- All nodes from `s` on are good. -/
def GoodBelow (u : Node → ℝ) (v : Node) (s : LaunchState) : Prop :=
  ∀ w st, launchDescend u v (some s) w = some st → GoodState st

theorem GoodBelow.child {u : Node → ℝ} {v : Node} {s : LaunchState} (h : GoodBelow u v s) {k : ℕ} {ch : PinchDisk S05.D}
    (hk : S11.jumpChild s.branch k = some ch) : GoodBelow u (v ++ [k]) (S44.childLaunch s ch (u (v ++ [k]))) := by
  intro w st hw
  refine h (k :: w) st ?_
  simp only [launchDescend, S44.launchDescend, hk]
  exact hw

/-- A launch with a given chart into the ancestor. -/
abbrev lau (c : ℝ) (d : MarkedD) (J : Fld dWin) (F : ℂ → ℂ) : LaunchState := ⟨S44.branchInField d c J, J, c, F⟩

theorem lau_child (c : ℝ) (d : MarkedD) (J : Fld dWin) (F : ℂ → ℂ) (ch : PinchDisk S05.D) (r : ℝ) :
    S44.childLaunch (lau c d J F) ch r = lau (S44.inheritedConstant (S44.initialLaunch d c J) ch) (freshMarked ch.disk r)
      (pullAdd dWin ch.chart (fun _ => 0) J) (F ∘ ch.chart) := rfl

section
variable {c : ℝ} {A : DiskAut} {d d' : MarkedD} {J J' : Fld dWin}

/-- **One node.** -/
theorem Match.uncharted (h : GoodNode c d J) (h' : GoodNode c d' J') (m : Match A d d' J J') {F F' : ℂ → ℂ} {e e' : ℂ → Sph}
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, e' (F' z) = e (F (autMap A z))) :
    unchartedLaunch e (lau c d J F) = unchartedLaunch e' (lau c d' J' F') := by
  obtain ⟨l1, l2⟩ := m.branch h h' (f := e ∘ F) (f' := e' ∘ F') hf
  have hb : ∀ z : ℂ, ‖z‖ = 1 → z ∈ Metric.closedBall (0 : ℂ) 1 := fun z hz => mem_closedBall_zero_iff.2 hz.le
  have x1 : ‖d'.1.2‖ = 1 := h'.marks.1
  have x2 : ‖d'.2‖ = 1 := h'.marks.2.1
  unfold unchartedLaunch
  simp only [S11.UnchartedLaunch.mk.injEq]
  refine ⟨?_, ?_, ?_, l1, ?_, ?_, ?_⟩
  · show (fun z => e (F z)) '' IGBlueprint.D = (fun z => e' (F' z)) '' IGBlueprint.D
    conv_lhs => rw [← P100.aut_image_D A, image_image]
    refine image_congr fun z hz => (hf z ?_).symm
    exact mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz).le
  · show e (F d.1.2) = e' (F' d'.1.2)
    rw [hf _ (hb _ x1), m.source]
  · show e (F d.2) = e' (F' d'.2)
    rw [hf _ (hb _ x2), m.target]
  · funext t
    by_cases ht : (t : ℝ≥0∞) < (S44.branchInField d c J).exploration.lifetime
    · have ht' := ht; rw [l1] at ht'
      simp only [ht, ht', ite_true, (l2 t ht).1]
    · have ht' := ht; rw [l1] at ht'
      simp only [ht, ht', ite_false]
  · funext t
    by_cases ht : (t : ℝ≥0∞) < (S44.branchInField d c J).exploration.lifetime
    · have ht' := ht; rw [l1] at ht'
      simp only [ht, ht', ite_true]
      exact congrArg some (l2 t ht).2.1
    · have ht' := ht; rw [l1] at ht'
      simp only [ht, ht', ite_false]
  · funext t
    by_cases ht : (t : ℝ≥0∞) < (S44.branchInField d c J).exploration.lifetime
    · have ht' := ht; rw [l1] at ht'
      simp only [ht, ht', ite_true]
      exact congrArg some (l2 t ht).2.2
    · have ht' := ht; rw [l1] at ht'
      simp only [ht, ht', ite_false]

end

/-- **All nodes below.** -/
theorem descend_same {u : Node → ℝ} (hu : ∀ v, u v ∈ Ioo (0 : ℝ) 1) {e e' : ℂ → Sph} (w : Node) :
    ∀ (v : Node) (c : ℝ) (A : DiskAut) (d d' : MarkedD) (J J' : Fld dWin) (F F' : ℂ → ℂ), Match A d d' J J' →
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, e' (F' z) = e (F (autMap A z))) →
      GoodBelow u v (lau c d J F) → GoodBelow u v (lau c d' J' F') →
      (launchDescend u v (some (lau c d J F)) w).map (unchartedLaunch e) =
        (launchDescend u v (some (lau c d' J' F')) w).map (unchartedLaunch e') := by
  induction w with
  | nil =>
    intro v c A d d' J J' F F' m hf g g'
    have h : GoodNode c d J := g [] _ rfl
    have h' : GoodNode c d' J' := g' [] _ rfl
    exact congrArg some (m.uncharted h h' hf)
  | cons k w ih =>
    intro v c A d d' J J' F F' m hf g g'
    have h : GoodNode c d J := g [] _ rfl
    have h' : GoodNode c d' J' := g' [] _ rfl
    rcases m.jumpChild h h' k with ⟨h1, h2⟩ | ⟨ch, ch', h1, h2, M⟩
    · simp only [launchDescend, S44.launchDescend, h1, h2]; rfl
    · have b := g.child (k := k) h1
      have b' := g'.child (k := k) h2
      obtain ⟨j, n, -, a1, -, -⟩ := (jumpChild_iff h.matched).1 h1
      obtain ⟨j', n', -, a1', -, -⟩ := (jumpChild_iff h'.matched).1 h2
      have ec : S44.inheritedConstant (S44.initialLaunch d c J) ch = S44.inheritedConstant (S44.initialLaunch d' c J') ch' := by
        rw [h.const n ch a1, h'.const n' ch' a1']
        unfold S44.cutConst; rw [M.positive, M.side]
      rw [lau_child] at b b'
      rw [← ec] at b'
      have q : GoodNode _ (freshMarked ch.disk (u (v ++ [k]))) _ := b [] _ rfl
      have q' : GoodNode _ (freshMarked ch'.disk (u (v ++ [k]))) _ := b' [] _ rfl
      obtain ⟨θ, t1, m2⟩ := M.next m.scalar (hu (v ++ [k])) q.len q'.len
      have := ih (v ++ [k]) _ θ _ _ _ _ (F ∘ ch.chart) (F' ∘ ch'.chart) m2 (fun z hz => by
        have hz := mem_closedBall_zero_iff.1 hz
        show e' (F' (ch'.chart z)) = e (F (ch.chart (autMap θ z)))
        rw [hf _ (mem_closedBall_zero_iff.2 (M.closed' z hz)), t1 z hz]) b b'
      simp only [launchDescend, S44.launchDescend, h1, h2, lau_child, ← ec]
      exact this

/-- **Two inputs of a root which differ by an automorphism have the same uncharted tree.** -/
theorem states_same {u : Node → ℝ} (hu : ∀ v, u v ∈ Ioo (0 : ℝ) 1) {c : ℝ} {x x' : S05.D × Fld dWin} {A : DiskAut}
    (hf : S05.unitField 2 x'.1.1 = MoT.chg 2 dWin (autMap A) (S05.unitField 2 x.1.1))
    (hb : (x.1.1.2.2 : Measure ℂ) = (x'.1.1.2.2 : Measure ℂ).map (autMap A)) (hs : x'.2 = mv A x.2)
    (hx : autMap A x'.1.2 = x.1.2) {e e' : ℂ → Sph} (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, e' z = e (autMap A z))
    (g : ∀ a st, launchStates x.1 c x.2 u a = some st → GoodState st)
    (g' : ∀ a st, launchStates x'.1 c x'.2 u a = some st → GoodState st) (a : Node) :
    (launchStates x.1 c x.2 u a).map (unchartedLaunch e) = (launchStates x'.1 c x'.2 u a).map (unchartedLaunch e') := by
  have q : GoodNode c (freshMarked x.1 (u [])) x.2 := g [] _ rfl
  have q' : GoodNode c (freshMarked x'.1 (u [])) x'.2 := g' [] _ rfl
  obtain ⟨s, h1, H⟩ : ∃ s, 0 < s ∧ CircleLength (x.1.1.2.2 : Measure ℂ) s := q.len
  obtain ⟨s', h1', H'⟩ : ∃ s, 0 < s ∧ CircleLength (x'.1.1.2.2 : Measure ℂ) s := q'.len
  have hc : ‖x'.1.2‖ = 1 := q'.marks.1
  refine descend_same hu a [] c A _ _ _ _ id id ⟨hf, hs, hx, ?_⟩ he g g'
  show autMap A (S04.boundaryLabel x'.1.1.2.2 x'.1.2 (u [])) = S04.boundaryLabel x.1.1.2.2 x.1.2 (u [])
  rw [label_move A h1 H h1' H' hb hc (hu []), hx]

end CriticalFK.P231
