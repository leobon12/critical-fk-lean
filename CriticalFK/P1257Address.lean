import CriticalFK.P1257Roots
import CriticalFK.P1257Nodes
import CriticalFK.P1259

/-! P1257: every code of the sphere recursion (central start of P1259) is a node of the code of one
of the two roots; and crossings of the barrier read on codes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1257
open I01 S19 F14

theorem node_address (fuel : ℕ) (d e : DiskCode) (h : e ∈ P1259.codeNodes fuel d) :
    ∃ a, codeAt a d = some e := by
  induction fuel generalizing d with
  | zero => simp [P1259.codeNodes] at h
  | succ fuel ih =>
    rw [P1259.codeNodes, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨c, hc, h⟩
    · exact ⟨[], rfl⟩
    · obtain ⟨a, ha⟩ := ih c h
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
      exact ⟨i :: a, by simp [codeAt, hi, ha]⟩

theorem sphere_address {n : ℕ} (x : I01.FiniteSample n) {z}
    (hz : z ∈ P1259.sphereBalancedCodes x) :
    P1253.Good z ∧ 0 < z.1.perimeter ∧
      ∃ j a, codeAt a (rootCode j x.1.1 x.2) = some z.1 := by
  refine ⟨(P1259.sphere_good x z hz).1, (P1259.sphere_good x z hz).2, ?_⟩
  have hb := P1259.centralStart_false x
  obtain ⟨pair, hp⟩ := P505.embeddedCut_exists P505.ring_law
    (markedLoop ⟨n, x, P1259.centralStart x⟩) hb
  have he : P1259.rootBalancedCodes x =
      [(diskCode pair.1.filling.2 (P1259.tape true x.2), pair.1),
        (diskCode pair.2.filling.2 (P1259.tape false x.2), pair.2)] := by
    unfold P1259.rootBalancedCodes; dsimp only; rw [hp]; rfl
  have hp' : embeddedCut (P1259.loopOf x.1.1 (P1259.startOf x.1.1 x.2)) = some pair := hp
  have s1 : P1259.side true (P1259.loopOf x.1.1 (P1259.startOf x.1.1 x.2)) = pair.1.filling := by
    simp [P1259.side, hp']
  have s2 : P1259.side false (P1259.loopOf x.1.1 (P1259.startOf x.1.1 x.2)) = pair.2.filling := by
    simp [P1259.side, hp']
  obtain ⟨r, hr, hzr⟩ := List.mem_flatMap.1 hz
  obtain ⟨hzr, hpos⟩ := List.mem_filter.1 hzr
  have hg := (P1259.roots_good x).2 r hr
  have hq : 0 < z.1.perimeter := by simpa using hpos
  have hr0 : 0 < r.1.perimeter := by
    by_contra hc
    exact absurd (P1253.nodes_zero _ r hg.wf (by omega) z hzr) hq.ne'
  have hm : z.1 ∈ P1259.codeNodes (r.1.nodes+1) r.1 := by
    rw [← P1259.nodes_codes _ r hg hr0]; exact List.mem_map_of_mem hzr
  obtain ⟨a, ha⟩ := node_address _ _ _ hm
  rw [he] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨true, a, by unfold rootCode; rw [s1]; exact ha⟩
  · obtain rfl := List.mem_singleton.1 hr
    exact ⟨false, a, by unfold rootCode; rw [s2]; exact ha⟩

/-- Codes with a node above the barrier. -/
def CrossCode (P : ℝ) : Set DiskCode := {d | ∃ a e, codeAt a d = some e ∧ P < e.perimeter}

theorem cross_bound (h : S19.CrossingTight) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {η : ℝ}
    (hη : 0 < η) : ∃ C₀ > b, ∀ C ≥ C₀, ∀ᶠ n in atTop, ∀ p, PerimeterWindow a b n p →
      diskLaw p {x | diskCode x.1 x.2 ∈ CrossCode (C * S03.B n)} ≤ ENNReal.ofReal η := by
  obtain ⟨C₀, hC₀, h⟩ := h a b ha hab η hη
  refine ⟨C₀, hC₀, fun C hC => ?_⟩
  filter_upwards [h C hC] with n hn p hp
  have hD := P504.D10_2_of p
  have hlaw : (diskLaw p).map (diskRealization p).recursion = treeLaw p := hD.2.2.2.2.2.2
  have hm : Measurable (diskRealization p).recursion := hD.2.1
  refine le_trans (measure_mono ?_) ((Measure.map_apply hm (.of_discrete (s :=
    {t | ∃ address, FirstCrossing (C * S03.B n) t address}))).symm.le.trans (hlaw ▸ hn p hp))
  rintro x ⟨a, e, he, hP⟩
  have hx := (P504.tape_pathwise p x).2.2.2.2.2.2.2.2.2.2.1 a
  change (codeAt a (diskCode x.1 x.2)).map _ = _ at hx
  rw [he, Option.map_some] at hx
  have hne : nodeAt a ((diskRealization p).recursion x) ≠ none := by
    intro hc; rw [hc] at hx; simp at hx
  refine P1259.crossing_exists hne fun hb => ?_
  have h1 := hb.2 a.length le_rfl
  rw [List.take_length, nodePerimeter, ← hx] at h1
  exact absurd h1 (not_le.2 hP)

/-- Below the barrier every node is reached in its band. -/
theorem reached_of {P : ℝ} (hP : 0 ≤ P) {k : ℕ} {d e : DiskCode} {a : List ℕ}
    (hd : d ∉ CrossCode P) (ha : codeAt a d = some e) (hk : InPerimeterBand P k e.perimeter) :
    Reached P k (codeLine d a) := by
  constructor
  · intro q hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
    cases h : codeAt (a.take i) d with
    | none => simpa using hP
    | some c =>
      by_contra hc
      exact hd ⟨_, c, h, by simpa using hc⟩
  · rw [codeLine_last, ha]; exact hk

end CriticalFK.P1257
