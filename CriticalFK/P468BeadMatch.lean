import CriticalFK.P468TreeLists
import CriticalFK.P468ChildMatch

/-! Matching every occupied canonical bead with a geometric address. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P468
open S44 P25 MoT.S16RB IGBlueprint.Lib

structure BeadMatch (s : Side) (ω : Om) (σ τ : List ℕ) (v : Node) : Prop where
  length : σ.length = τ.length
  occupied : ω ∈ cuttingTree.ex (beadAddress s τ)
  chart : ∃ a : ℝ, 0 < a ∧ ChartMatch v.chart (cuttingTree.ch (beadAddress s τ) ω) a ∧
    (σ = [] → a = 1)

theorem BeadMatch.empty_iff {s : Side} {ω : Om} {σ τ : List ℕ} {v : Node}
    (h : BeadMatch s ω σ τ v) : σ = [] ↔ τ = [] := by
  constructor <;> intro he
  · have hh := h.length
    rw [he] at hh
    exact List.length_eq_zero_iff.mp hh.symm
  · have hh := h.length
    rw [he] at hh
    exact List.length_eq_zero_iff.mp hh

theorem beadMatch_root (s : Side) (x : Duo) (ω : Om) :
    BeadMatch s ω [] [] ⟨0, x, id⟩ := by
  refine ⟨rfl, mem_univ _, 1, zero_lt_one, ?_, fun _ => rfl⟩
  intro z hz
  simp [ChartMatch, beadAddress, Tr.ch, mul_one']

theorem BeadMatch.line {s : Side} {x : Duo} {ω : Om}
    (hg : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hroot : S44.line x.2 = ω []) (hl : TreeLines x.1 x.2 ω)
    {σ τ : List ℕ} {v : Node} (hv : bead s x σ = some v)
    (hm : BeadMatch s ω σ τ v) {a : ℝ} (ha : 0 < a)
    (hc : ChartMatch v.chart (cuttingTree.ch (beadAddress s τ) ω) a)
    (hzero : σ = [] → a = 1) :
    nodeLine s σ.length v.duo.2 = (ω (beadAddress s τ)).map (mul (a : ℂ)⁻¹) := by
  by_cases hσ : σ = []
  · have hτ := hm.empty_iff.1 hσ
    have ha1 := hzero hσ
    subst σ; subst τ; subst a
    have hv' : v = ⟨0, x, id⟩ := Option.some.inj hv.symm
    subst v
    simpa only [List.length_nil, nodeLine, ↓reduceIte, beadAddress,
      Complex.ofReal_one, inv_one, show mul (1 : ℂ) = id from mulSph_one, N1_1.map_id] using hroot
  · have hτ := fun he => hσ (hm.empty_iff.2 he)
    have hh := hl s τ hτ hm.occupied
    rw [← hm.length] at hh
    exact bead_line_match hg hσ hv ha hc hh

theorem BeadMatch.forward {s : Side} {x : Duo} {ω : Om}
    (hg : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hroot : S44.line x.2 = ω []) (hl : TreeLines x.1 x.2 ω) (hp : TreePockets ω)
    {σ τ : List ℕ} {v w : Node} (hv : bead s x σ = some v)
    (hm : BeadMatch s ω σ τ v) {k : ℕ}
    (hw : v.piece (if σ = [] then s else s.opp) s.opp (nodeLine s σ.length v.duo.2) k = some w) :
    ∃ j, BeadMatch s ω (k :: σ) (j :: τ) w := by
  obtain ⟨a, ha, hc, hz⟩ := hm.chart
  have hline := hm.line hg hroot hl hv ha hc hz
  have hs : (if σ = [] then s else s.opp) = (if τ = [] then s else s.opp) :=
    if_ctx_congr hm.empty_iff (fun _ => rfl) (fun _ => rfl)
  rw [hline, hs] at hw
  obtain ⟨j, b, hj, hb, hh⟩ := matched_piece_forward (hp s τ).1
    ((hp s τ).2 _) ha hc hw
  refine ⟨j, ⟨by simpa only [List.length_cons] using congrArg Nat.succ hm.length, ?_,
    b, hb, ?_, by simp⟩⟩
  · change ω ∈ cuttingTree.ex (beadAddress s τ) ∧ _
    rw [bead_split_ok]
    exact ⟨hm.occupied, hj⟩
  · simpa only [beadAddress, Tr.ch, bead_split_kid] using hh

theorem bead_match_forward {s : Side} {x : Duo} {ω : Om}
    (hg : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hroot : S44.line x.2 = ω []) (hl : TreeLines x.1 x.2 ω) (hp : TreePockets ω)
    {σ : List ℕ} {v : Node} (hv : bead s x σ = some v) :
    ∃ τ, BeadMatch s ω σ τ v := by
  induction σ generalizing v with
  | nil =>
      have hv' : v = ⟨0, x, id⟩ := Option.some.inj hv.symm
      subst v
      exact ⟨[], beadMatch_root s x ω⟩
  | cons k σ ih =>
      obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
      obtain ⟨τ, hm⟩ := ih hu
      obtain ⟨j, hj⟩ := hm.forward hg hroot hl hp hu huv
      exact ⟨j :: τ, hj⟩

theorem BeadMatch.backward {s : Side} {x : Duo} {ω : Om}
    (hg : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hroot : S44.line x.2 = ω []) (hl : TreeLines x.1 x.2 ω)
    {σ τ : List ℕ} {v : Node} (hv : bead s x σ = some v)
    (hm : BeadMatch s ω σ τ v) {j : ℕ}
    (hj : ω ∈ cuttingTree.ex (beadAddress s (j :: τ))) :
    ∃ k w, bead s x (k :: σ) = some w ∧ BeadMatch s ω (k :: σ) (j :: τ) w := by
  obtain ⟨a, ha, hc, hz⟩ := hm.chart
  have hline := hm.line hg hroot hl hv ha hc hz
  have hn := hg σ v hv
  have hd : ∃ d : CutData, d.Of 2 half
      (walls (sideOf (if τ = [] then s else s.opp)))
      (S41.Cut.raw (v.duo.1, nodeLine s σ.length v.duo.2)) ∧ Numbered s.opp d := by
    by_cases hτ : τ = []
    · simpa only [ite_eq_left hτ] using hn.old
    · have hσ : σ ≠ [] := fun he => hτ (hm.empty_iff.1 he)
      have hlen : σ.length ≠ 0 := fun he => hσ (List.length_eq_zero_iff.mp he)
      simpa only [ite_eq_right hτ] using hn.trunk hlen
  have hcut := hn.cut
  rw [hline] at hd hcut
  have hj' := hj.2
  change ω (beadAddress s τ) ∈ (cuttingTree.S (beadAddress s τ)).ok
    (if τ = [] then s else s.opp, j) at hj'
  rw [bead_split_ok] at hj'
  obtain ⟨k, w, b, hw, hb, hh⟩ := matched_piece_backward ha hc hcut hd hj'
  have hs : (if σ = [] then s else s.opp) = (if τ = [] then s else s.opp) :=
    if_ctx_congr hm.empty_iff (fun _ => rfl) (fun _ => rfl)
  refine ⟨k, w, ?_, ⟨by simpa only [List.length_cons] using congrArg Nat.succ hm.length,
    hj, _, hb, ?_, by simp⟩⟩
  · simp only [bead, hv, Option.bind_some, hs, hline]
    exact hw
  · simpa only [beadAddress, Tr.ch, bead_split_kid] using hh

theorem bead_match_backward {s : Side} {x : Duo} {ω : Om}
    (hg : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v)
    (hroot : S44.line x.2 = ω []) (hl : TreeLines x.1 x.2 ω)
    {τ : List ℕ} (hτ : ω ∈ cuttingTree.ex (beadAddress s τ)) :
    ∃ σ v, bead s x σ = some v ∧ BeadMatch s ω σ τ v := by
  induction τ with
  | nil => exact ⟨[], _, rfl, beadMatch_root s x ω⟩
  | cons j τ ih =>
      obtain ⟨σ, v, hv, hm⟩ := ih hτ.1
      obtain ⟨k, w, hw, hh⟩ := hm.backward hg hroot hl hv hτ
      exact ⟨k :: σ, w, hw, hh⟩

end CriticalFK.P468

#print axioms CriticalFK.P468.bead_match_forward
#print axioms CriticalFK.P468.bead_match_backward
