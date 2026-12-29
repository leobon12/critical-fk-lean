import CriticalFK.P1832Tour

/-! P1853. **Two explorations over the same signed field with the same callers show the same tree** (`tour_twin`): each caller keeps its number, and
its two charts have the same region, lengths, ends and branches on the sphere. Deterministic; induction on the addresses as in `P1832Tour`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1853
open K13 P1832

variable {r r' : Tour}

/-- The same signed field and the same number of the central wall. -/
def Over (r r' : Tour) : Prop := r.2.1.1.1 = r'.2.1.1.1 ∧ r.2.1.1.2.2.1 = r'.2.1.1.2.2.1

theorem caller_over (h : Over r r') (n : ℕ) : caller r.2.1 n = caller r'.2.1 n := by
  obtain ⟨v,⟨⟨J,R,i,Q⟩,e⟩,ρ⟩ := r
  obtain ⟨v',⟨⟨J',R',i',Q'⟩,e'⟩,ρ'⟩ := r'
  obtain ⟨h1,h2⟩ := h
  simp only at h1 h2
  subst h1 h2
  rfl

theorem present_over (h : Over r r') (n : ℕ) : present r.2.1 n ↔ present r'.2.1 n := by
  obtain ⟨v,⟨⟨J,R,i,Q⟩,e⟩,ρ⟩ := r
  obtain ⟨v',⟨⟨J',R',i',Q'⟩,e'⟩,ρ'⟩ := r'
  obtain ⟨h1,h2⟩ := h
  simp only at h1 h2
  subst h1 h2
  exact Iff.rfl

theorem met_over (h : Over r r') (n : ℕ) : Met r.2.1 n ↔ Met r'.2.1 n := by
  unfold Met; rw [present_over h, caller_over h]

theorem isRoot_over (h : Over r r') (b : Bool) (n : ℕ) : IsRoot r.2.1 b n ↔ IsRoot r'.2.1 b n := by
  unfold IsRoot; rw [met_over h, caller_over h, h.2]

theorem root_over (h : Over r r') (b : Bool) : rootCaller r.2.1 b = rootCaller r'.2.1 b := by
  unfold rootCaller; simp only [isRoot_over h]

/-- What one needs. -/
structure Twin (r r' : Tour) : Prop where
  shows : Realizes r.1 r.2
  shows' : Realizes r'.1 r'.2
  base : Over r r'
  region : ∀ n, Met r.2.1 n → S11.callerRegion (alone r.2.1) 0 n = S11.callerRegion (alone r'.2.1) 0 n
  size : ∀ n, Met r.2.1 n → SameSize r r' n n
  mass : ∀ n, Met r.2.1 n → rim r.2.1 n univ = rim r'.2.1 n univ
  ends : ∀ n, Met r.2.1 n → SameEnds r r' n n
  branch : ∀ n, Met r.2.1 n → ∀ k, SameBranch r r' n n k
  root : r.2.2 = r'.2.2

namespace Twin

theorem same (T : Twin r r') {n : ℕ} (h : Met r.2.1 n) : SameCaller r r' n n :=
  ⟨h,(met_over T.base n).1 h,T.region n h,by rw [caller_over T.base]⟩

theorem names (T : Twin r r') {R : Set Sph} {p : Bool} {n m : ℕ} (h : Names r.2.1 R p n) (h' : Names r'.2.1 R p m) : n = m := by
  have key : ∀ l, (Met r.2.1 l ∧ ((caller r.2.1 l).kind = 0 ↔ p = true) ∧ S11.callerRegion (alone r.2.1) 0 l = R) ↔
      (Met r'.2.1 l ∧ ((caller r'.2.1 l).kind = 0 ↔ p = true) ∧ S11.callerRegion (alone r'.2.1) 0 l = R) := by
    intro l
    rw [← met_over T.base l, ← caller_over T.base l]
    refine and_congr_right fun hl => ?_
    rw [T.region l hl]
  rcases lt_trichotomy n m with hl | hl | hl
  · exact absurd ((key n).1 h.1) (h'.2 n hl)
  · exact hl
  · exact absurd ((key m).2 h'.1) (h.2 m hl)

theorem number (T : Twin r r') {V W : Visit} (h : Same r r' V W) (hc : V.caller = W.caller) :
    V.sourceNumber r.2.1 = W.sourceNumber r'.2.1 := by
  unfold Visit.sourceNumber
  by_cases hf : V.fresh = true
  · have hf' : W.fresh = true := h.fresh ▸ hf
    rw [ite_eq_left hf, ite_eq_left hf']
    obtain ⟨-,-,ht⟩ := h.begins hf
    have hm := h.caller.1
    rw [← hc] at ht ⊢
    have ha := (T.size _ hm).1 _ _ _ _ ht (T.ends _ hm).1
    have e : ∀ (ν : Measure ℂ) (x y : ℂ), S04.lengthTurn ν x y = arc ν x y / (ν univ).toReal := fun ν x y => by
      unfold S04.lengthTurn arc S04.arcMeasure
      rw [Measure.restrict_apply_univ, ENNReal.toReal_div]
    rw [e, e, ha, T.mass _ hm]
  · have hf' : ¬W.fresh = true := h.fresh ▸ hf
    rw [ite_eq_right hf, ite_eq_right hf']

theorem child (T : Twin r r') {V W X Y : Visit} {j : ℝ≥0 × S07.Side} (h : Same r r' V W) (hc : V.caller = W.caller)
    (hj : S07.IsJump (V.path r.2.1) j) (hX : Child r.2.1 V j X) (hY : Child r'.2.1 W j Y) :
    Same r r' X Y ∧ X.caller = Y.caller := by
  have hm := h.caller.1
  have he : SameEnds r r' V.caller W.caller := hc ▸ T.ends _ hm
  have hz : SameSize r r' V.caller W.caller := hc ▸ T.size _ hm
  have hb : ∀ k, SameBranch r r' V.caller W.caller k := hc ▸ T.branch _ hm
  obtain ⟨c,hcc,hX⟩ := hX
  obtain ⟨c',hc',hY⟩ := hY
  obtain ⟨b1,b2⟩ := hb V.goal
  obtain ⟨b3,b4⟩ := b2 j.1 j.2 hj
  have hc'' : S07.jumpComponent (branchOf r'.2.1 W.caller V.goal) j.1 j.2 = some c' := by rw [h.goal]; exact hc'
  obtain ⟨b5,b6,b7⟩ := b4 c c' hcc hc''
  have b3' : (quantum r.2.1 V.caller).embed ((V.branch r.2.1).exploration.geometry.trunk j.1) =
      (quantum r'.2.1 W.caller).embed ((W.branch r'.2.1).exploration.geometry.trunk j.1) := by
    have := b3
    unfold Visit.branch
    rw [← h.goal]; exact this
  dsimp only at hX hY
  rw [← path_same h hb, ← b7, ← b3'] at hY
  simp only [← stays_same h he hz hb] at hY
  split_ifs at hX hY with h1 h2
  · obtain ⟨n,hn,hx⟩ := hX
    obtain ⟨m,hm',hy⟩ := hY
    obtain rfl := T.names hn hm'
    rw [← caller_over T.base] at hy
    exact ⟨enters_same hx hy (T.same hn.1.1),hx.caller.trans hy.caller.symm⟩
  · subst hX hY
    exact ⟨⟨h.caller,rfl,rfl,b5,b6,b7,rfl,rfl,rfl,fun h => (by cases h),fun _ => he⟩,hc⟩
  · obtain ⟨n,hn,hx⟩ := hX
    obtain ⟨m,hm',hy⟩ := hY
    obtain rfl := T.names hn hm'
    exact ⟨enters_same hx hy (T.same hn.1.1),hx.caller.trans hy.caller.symm⟩

end Twin

/-- **Tree and places of the cells are the same.** -/
theorem tour_twin (T : Twin r r') : treePart r.1 = treePart r'.1 := by
  obtain ⟨-,-,-,V,hV,hs⟩ := T.shows
  obtain ⟨-,-,-,W,hW,hs'⟩ := T.shows'
  have key : ∀ a, Same r r' (V a) (W a) ∧ (V a).caller = (W a).caller := by
    refine address_cases _ ?_ ?_ fun a i h => ?_
    · have hb := hV.blue
      have hb' := hW.blue
      rw [← root_over T.base, ← caller_over T.base, ← T.root] at hb'
      exact ⟨enters_same hb hb' (T.same (hV.roots true).1),hb.caller.trans hb'.caller.symm⟩
    · have hb := hV.red
      have hb' := hW.red
      rw [← root_over T.base, ← root_over T.base, ← caller_over T.base, ← T.root] at hb'
      exact ⟨enters_same hb hb' (T.same (hV.roots false).1),hb.caller.trans hb'.caller.symm⟩
    · obtain ⟨h,hc⟩ := h
      have hb : ∀ k, SameBranch r r' (V a).caller (W a).caller k := hc ▸ T.branch _ h.caller.1
      obtain ⟨j,hj,hd⟩ := hV.children a i
      obtain ⟨k,hk,hd'⟩ := hW.children a i
      obtain rfl := cut_unique hj (cut_same h hb hk)
      exact T.child h hc hj.1.1 hd hd'
  refine Prod.ext (funext fun a => ?_) (funext fun a => funext fun i => ?_)
  · obtain ⟨⟨p,hp,sp⟩,-⟩ := hs a
    obtain ⟨⟨p',hp',sp'⟩,-⟩ := hs' a
    obtain ⟨h,hc⟩ := key a
    have hm := h.caller.1
    have he : SameEnds r r' (V a).caller (W a).caller := hc ▸ T.ends _ hm
    have hz : SameSize r r' (V a).caller (W a).caller := hc ▸ T.size _ hm
    have hb : ∀ k, SameBranch r r' (V a).caller (W a).caller k := hc ▸ T.branch _ hm
    obtain rfl := node_same h he hz hb (T.number h hc) sp sp'
    unfold nodeAt at hp hp'
    change r.1.1 a = r'.1.1 a
    cases h1 : r.1.1 a with
    | inl u => rw [h1] at hp; cases hp
    | inr x =>
      cases h2 : r'.1.1 a with
      | inl u => rw [h2] at hp'; cases hp'
      | inr y => rw [h1] at hp; rw [h2] at hp'; cases hp; cases hp'; rfl
  · change decide (frame r.1.2.1.1.1 '' placed r.1 a ∩ K13.ballUnion i).Nonempty = decide (frame r'.1.2.1.1.1 '' placed r'.1 a ∩ K13.ballUnion i).Nonempty
    rw [(hs a).2.2, (hs' a).2.2, (key a).1.part]

end CriticalFK.P1853
#print axioms CriticalFK.P1853.tour_twin
