import CriticalFK.P1832Tour

/-! P1855, deterministic part 1: one step from a caller to its child, for two explorations which agree at ONE pair of callers only.
`P1832.tour_same` asks that the two explorations agree everywhere; here they agree inside (or outside) of one disk. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open I01 K13 P1832

variable {r r' : Tour}

/-- The callers n of r and n' of r' agree: the same region, lengths, ends and branches. -/
structure Linked (r r' : Tour) (n n' : ℕ) : Prop where
  same : SameCaller r r' n n'
  size : SameSize r r' n n'
  mass : rim r.2.1 n univ = rim r'.2.1 n' univ
  ends : SameEnds r r' n n'
  branch : ∀ k, SameBranch r r' n n' k

/-- Two visits have the same place on the sphere. Nothing is said on the way in which they were entered. -/
structure Twin (r r' : Tour) (V W : Visit) : Prop where
  caller : SameCaller r r' V.caller W.caller
  goal : V.goal = W.goal
  start : V.start = W.start
  inside : V.part ⊆ Metric.ball 0 1
  inside' : W.part ⊆ Metric.ball 0 1
  part : (quantum r.2.1 V.caller).embed '' V.part = (quantum r'.2.1 W.caller).embed '' W.part

/-- A visit without the bits which tell how it was entered. -/
def strip (V : Visit) : Visit := ⟨V.caller,V.goal,V.start,V.part,false,false,false,V.touch⟩

theorem Same.twin {V W : Visit} (h : Same r r' V W) : Twin r r' V W := ⟨h.caller,h.goal,h.start,h.inside,h.inside',h.part⟩

theorem Twin.strip {V W : Visit} (h : Twin r r' V W) (he : SameEnds r r' V.caller W.caller) :
    Same r r' (strip V) (strip W) :=
  ⟨h.caller,h.goal,h.start,h.inside,h.inside',h.part,rfl,rfl,rfl,fun h => (by cases h),fun _ => he⟩

/-- The bit of a new positive caller. -/
def SameBit (r r' : Tour) (n n' : ℕ) : Prop :=
  SameCaller r r' n n' → (caller r.2.1 n).kind = 0 → (caller r.2.1 n).interiorSide = (caller r'.2.1 n').interiorSide

/-- **The children of twins are the same.** -/
theorem child_step {V W X Y : Visit} (h : Twin r r' V W) (hl : Linked r r' V.caller W.caller) {i : ℕ} {j k : ℝ≥0 × S07.Side}
    (hj : V.Cut r.2.1 i j) (hk : W.Cut r'.2.1 i k) (hX : Child r.2.1 V j X) (hY : Child r'.2.1 W k Y)
    (hσ : X.fresh = true → SameBit r r' X.caller Y.caller) : Same r r' X Y := by
  have hs : Same r r' (strip V) (strip W) := h.strip hl.ends
  have hb : ∀ k, SameBranch r r' (strip V).caller (strip W).caller k := hl.branch
  have he : SameEnds r r' (strip V).caller (strip W).caller := hl.ends
  have hz : SameSize r r' (strip V).caller (strip W).caller := hl.size
  have hk' : (strip V).Cut r.2.1 i k := cut_same (W := strip W) hs hb hk
  obtain rfl : j = k := cut_unique (V := strip V) hj hk'
  have hjj : S07.IsJump ((strip V).path r.2.1) j := hj.1.1
  obtain ⟨c,hc,hX⟩ := hX
  obtain ⟨c',hc',hY⟩ := hY
  obtain ⟨b1, b2⟩ := hb (strip V).goal
  obtain ⟨b3, b4⟩ := b2 j.1 j.2 hjj
  have hc'' : S07.jumpComponent (branchOf r'.2.1 W.caller V.goal) j.1 j.2 = some c' := by rw [h.goal]; exact hc'
  obtain ⟨b5, b6, b7⟩ := b4 c c' hc hc''
  have b3' : (quantum r.2.1 V.caller).embed ((V.branch r.2.1).exploration.geometry.trunk j.1) =
      (quantum r'.2.1 W.caller).embed ((W.branch r'.2.1).exploration.geometry.trunk j.1) := by
    have := b3
    unfold Visit.branch
    rw [← h.goal]; exact this
  have b7' : (quantum r.2.1 V.caller).embed '' (c.chart '' Metric.ball 0 1) =
      (quantum r'.2.1 W.caller).embed '' (c'.chart '' Metric.ball 0 1) := b7
  have hp : V.path r.2.1 = W.path r'.2.1 := path_same (V := strip V) (W := strip W) hs hb
  have hst : ∀ i, W.Stays r'.2.1 j i ↔ V.Stays r.2.1 j i := fun i => (stays_same (V := strip V) (W := strip W) hs he hz hb j i).symm
  dsimp only at hX hY
  rw [← hp, ← b7', ← b3'] at hY
  simp only [hst] at hY
  split_ifs at hX hY with h1 h2
  · obtain ⟨n,hn,hx⟩ := hX
    obtain ⟨m,hm,hy⟩ := hY
    have hnm := names_same (r := r) (r' := r') hn hm
    have e := hσ hx.fresh (by rw [hx.caller, hy.caller]; exact hnm) (by rw [hx.caller]; exact hn.1.2.1.2 rfl)
    rw [hx.caller, hy.caller] at e
    rw [← e] at hy
    exact enters_same hx hy hnm
  · subst hX hY
    exact ⟨h.caller, rfl, rfl, b5, b6, b7, rfl, rfl, rfl, fun h => (by cases h), fun _ => he⟩
  · obtain ⟨n,hn,hx⟩ := hX
    obtain ⟨m,hm,hy⟩ := hY
    exact enters_same hx hy (names_same hn hm)

/-- The source of a fresh visit has the same number, if the touching points are the same. -/
theorem number_same {V W : Visit} (h : Same r r' V W) (hl : Linked r r' V.caller W.caller) :
    V.sourceNumber r.2.1 = W.sourceNumber r'.2.1 := by
  unfold Visit.sourceNumber
  rw [← h.fresh]
  split_ifs with hf
  · have h1 := hl.size.1 _ _ _ _ (h.begins hf).2.2 hl.ends.1
    unfold K13.arc S04.arcMeasure at h1
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h1
    unfold S04.lengthTurn
    rw [ENNReal.toReal_div, ENNReal.toReal_div, h1, hl.mass]
  · rfl

/-- **The nodes of same visits are the same**, up to the number of the address. -/
theorem node_step {V W : Visit} (h : Same r r' V W) (hl : Linked r r' V.caller W.caller) {a b : S12.Address} {p p' : S12.PrimaryNode}
    (hp : V.Shows r.2.1 a p) (hp' : W.Shows r'.2.1 b p') : p.2 = p'.2 := by
  have h2 : W.Shows r'.2.1 a (Encodable.encode a,p'.2) :=
    ⟨rfl,hp'.sign,hp'.source,hp'.life,hp'.area,hp'.sides,hp'.labels,hp'.order⟩
  have h3 := node_same (p' := (Encodable.encode a,p'.2)) h hl.ends hl.size hl.branch (number_same h hl) hp h2
  rw [h3]

end CriticalFK.P1855
