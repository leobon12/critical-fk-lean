import CriticalFK.P1832Hist

/-! P1832. **The history determines tree and cells of an exploration** (deterministic part, `tour_same`): two explorations on the same
sphere with the same signs, the same root point and the same seeds make the same visits. Induction on the addresses. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1832
open I01 P704 K13

variable {r r' : Tour}

/-- What one needs of two explorations. -/
structure Alike (r r' : Tour) (e e' : Pool) : Prop where
  shows : Realizes r.1 r.2
  shows' : Realizes r'.1 r'.2
  roots : SameRoots r r'
  sides : SameSides r r'
  size : ∀ n n', SameCaller r r' n n' → SameSize r r' n n'
  begins : SameStart r r'
  off : Off r
  off' : Off r'
  branch : ∀ n n', SameCaller r r' n n' → SameEnds r r' n n' → ∀ k, SameBranch r r' n n' k
  pool : limitPool r.1.1 e = limitPool r'.1.1 e'
  root : r.2.2 = r'.2.2

/-- Two visits are the same on the sphere. -/
structure Same (r r' : Tour) (V W : Visit) : Prop where
  caller : SameCaller r r' V.caller W.caller
  goal : V.goal = W.goal
  start : V.start = W.start
  inside : V.part ⊆ Metric.ball 0 1
  inside' : W.part ⊆ Metric.ball 0 1
  part : (quantum r.2.1 V.caller).embed '' V.part = (quantum r'.2.1 W.caller).embed '' W.part
  fresh : V.fresh = W.fresh
  positive : V.positive = W.positive
  up : V.up = W.up
  begins : V.fresh = true → V.goal = 0 ∧ V.start = 0 ∧ SamePoint r r' V.caller W.caller V.touch W.touch
  ends : V.fresh = false → SameEnds r r' V.caller W.caller

theorem enters_same {V W : Visit} {n m : ℕ} {p u : Bool} {z : Sph} (h : V.Enters r.2.1 n p u z) (h' : W.Enters r'.2.1 m p u z)
    (hn : SameCaller r r' n m) : Same r r' V W := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := h
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := h'
  subst a1 b1
  refine ⟨hn, a2.trans b2.symm, a3.trans b3.symm, a4.subset, b4.subset, ?_, a5.trans b5.symm, a6.trans b6.symm, a7.trans b7.symm,
    fun _ => ⟨a2,a3,a8,b8,a9.trans b9.symm⟩, fun h => by rw [a5] at h; cases h⟩
  rw [a4, b4]
  exact hn.2.2.1

theorem names_same {R : Set Sph} {p : Bool} {n m : ℕ} (h : Names r.2.1 R p n) (h' : Names r'.2.1 R p m) : SameCaller r r' n m :=
  ⟨h.1.1, h'.1.1, h.1.2.2.trans h'.1.2.2.symm, h.1.2.1.trans h'.1.2.1.symm⟩

section Visit
variable {V W : Visit} (h : Same r r' V W) (he : SameEnds r r' V.caller W.caller)
  (hz : SameSize r r' V.caller W.caller) (hb : ∀ k, SameBranch r r' V.caller W.caller k)
include h hb

theorem path_same : V.path r.2.1 = W.path r'.2.1 := by
  have := (hb V.goal).1
  unfold Visit.path Visit.branch
  rw [← h.goal]
  exact this

theorem len_same (s : S07.Side) (t : ℝ≥0) : V.len r.2.1 s t = W.len r'.2.1 s t := by
  unfold Visit.len; rw [path_same h hb]

theorem cut_same {i : ℕ} {j : ℝ≥0 × S07.Side} (hj : W.Cut r'.2.1 i j) : V.Cut r.2.1 i j := by
  have e : V.path r.2.1 = W.path r'.2.1 := path_same h hb
  have e2 : V.start = W.start := h.start
  simpa only [Visit.Cut, Visit.Later, Visit.size, e, e2] using hj

include he hz

omit hb in
theorem height_same (s : S07.Side) (i : ℕ) : V.height r.2.1 s i = W.height r'.2.1 s i := by
  unfold Visit.height
  rw [← h.goal]
  cases s
  · exact hz.1 _ _ _ _ (he.2 i) (he.2 V.goal)
  · exact hz.1 _ _ _ _ (he.2 V.goal) (he.2 i)

theorem spot_same (i : ℕ) : V.spot r.2.1 i = W.spot r'.2.1 i := by
  have e (s : S07.Side) : V.len r.2.1 s = W.len r'.2.1 s := funext (len_same h hb s)
  simp only [Visit.spot, height_same h he hz, e, h.start]

theorem stays_same (j : ℝ≥0 × S07.Side) (i : ℕ) : V.Stays r.2.1 j i ↔ W.Stays r'.2.1 j i := by
  have e (s : S07.Side) : V.len r.2.1 s = W.len r'.2.1 s := funext (len_same h hb s)
  simp only [Visit.Stays, height_same h he hz, e]

theorem label_same (hs : V.sourceNumber r.2.1 = W.sourceNumber r'.2.1) (i : ℕ) : V.label r.2.1 i = W.label r'.2.1 i := by
  have e (s : S07.Side) : V.len r.2.1 s = W.len r'.2.1 s := funext (len_same h hb s)
  simp only [Visit.label, spot_same h he hz hb, e, h.start, hs]

theorem node_same (hs : V.sourceNumber r.2.1 = W.sourceNumber r'.2.1) {a : S12.Address} {p p' : S12.PrimaryNode}
    (hp : V.Shows r.2.1 a p) (hp' : W.Shows r'.2.1 a p') : p = p' := by
  have e := path_same h hb
  have e2 : V.start = W.start := h.start
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩ := p
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9⟩ := p'
  have e1 : p1 = q1 := hp.birth.trans hp'.birth.symm
  have e2' : (p2,p3) = (q2,q3) := by
    have a := hp.sign; rw [h.positive, h.up] at a; exact a.trans hp'.sign.symm
  have e4 : p4 = q4 := hp.source.trans (hs.trans hp'.source.symm)
  have e5 : p5 = q5 := by
    have a := hp.life; rw [e, e2] at a; exact a.trans hp'.life.symm
  have e6 : p6 = q6 := hp.area.trans ((hz.2 _ _ h.inside h.inside' h.part).trans hp'.area.symm)
  have e7 : p7 = q7 := by
    refine GMCTilings.CadlagPath.ext (funext fun t => ?_)
    ext k
    fin_cases k
    · exact (hp.sides t).1.trans (((len_same h hb _ _).trans (by rw [e2])).trans (hp'.sides t).1.symm)
    · exact (hp.sides t).2.trans (((len_same h hb _ _).trans (by rw [e2])).trans (hp'.sides t).2.symm)
  have hl := label_same h he hz hb hs
  have e8 : p8 = q8 := funext fun i => by
    have a := hp.labels i; rw [hl] at a; exact a.trans (hp'.labels i).symm
  have e9 : p9 = q9 := funext fun i => by
    have a := hp.order i; rw [hl, hl] at a; exact a.trans (hp'.order i).symm
  obtain ⟨e2,e3⟩ := Prod.mk.inj e2'
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9
  rfl

theorem child_same (hσ : SameSides r r') {X Y : Visit} {j : ℝ≥0 × S07.Side} (hj : S07.IsJump (V.path r.2.1) j)
    (hX : Child r.2.1 V j X) (hY : Child r'.2.1 W j Y) : Same r r' X Y := by
  obtain ⟨c,hc,hX⟩ := hX
  obtain ⟨c',hc',hY⟩ := hY
  obtain ⟨b1, b2⟩ := hb V.goal
  obtain ⟨b3, b4⟩ := b2 j.1 j.2 hj
  have hc'' : S07.jumpComponent (branchOf r'.2.1 W.caller V.goal) j.1 j.2 = some c' := by rw [h.goal]; exact hc'
  obtain ⟨b5, b6, b7⟩ := b4 c c' hc hc''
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
    obtain ⟨m,hm,hy⟩ := hY
    have hnm := names_same (r := r) (r' := r') hn hm
    rw [← hσ n m hnm (hn.1.2.1.2 rfl)] at hy
    exact enters_same hx hy hnm
  · subst hX hY
    exact ⟨h.caller, rfl, rfl, b5, b6, b7, rfl, rfl, rfl, fun h => (by cases h), fun _ => he⟩
  · obtain ⟨n,hn,hx⟩ := hX
    obtain ⟨m,hm,hy⟩ := hY
    exact enters_same hx hy (names_same hn hm)

end Visit

/-- The ends of a visit, from the seeds which the node shows. -/
theorem ends_of {e e' : Pool} (A : Alike r r' e e') {V W : S12.Address → Visit} (hV : IsTour r.2 V) (hW : IsTour r'.2 W) {a : S12.Address}
    (h : Same r r' (V a) (W a)) {p p' : S12.PrimaryNode} (hp : nodeAt r.1 a = some p) (hp' : nodeAt r'.1 a = some p')
    (sp : (V a).Shows r.2.1 a p) (sp' : (W a).Shows r'.2.1 a p') :
    SameEnds r r' (V a).caller (W a).caller ∧ (V a).sourceNumber r.2.1 = (W a).sourceNumber r'.2.1 := by
  by_cases hf : (V a).fresh = true
  · have hf' : (W a).fresh = true := h.fresh ▸ hf
    have t : r.1.1 a = .inr p := by
      unfold nodeAt at hp
      cases h1 : r.1.1 a with
      | inl u => rw [h1] at hp; cases hp
      | inr q => rw [h1] at hp; cases hp; rfl
    have t' : r'.1.1 a = .inr p' := by
      unfold nodeAt at hp'
      cases h1 : r'.1.1 a with
      | inl u => rw [h1] at hp'; cases hp'
      | inr q => rw [h1] at hp'; cases hp'; rfl
    have s0 : sourceOf p ≠ 0 := by rw [sp.source]; exact A.off V hV a hf
    have s0' : sourceOf p' ≠ 0 := by rw [sp'.source]; exact A.off' W hW a hf'
    have hq := congrFun A.pool a
    simp only [limitPool, t, t', ite_eq_right s0, ite_eq_right s0'] at hq
    obtain ⟨q1, q2⟩ := Prod.mk.inj hq
    rw [sp.source, sp'.source] at q1
    obtain ⟨g1, g2, g3⟩ := h.begins hf
    refine ⟨A.begins (V a) (W a) hf hf' g1 (h.goal ▸ g1) g2 (h.start ▸ g2) h.caller g3 q1 fun i => ?_, q1⟩
    have := congrFun q2 i
    simpa only [labelOf, sp.labels, sp'.labels, sp.source, sp'.source, Sum.elim_inr, id] using this
  · have hf0 : (V a).fresh = false := by simpa using hf
    have hf' : (W a).fresh = false := h.fresh ▸ hf0
    exact ⟨h.ends hf0, by simp [Visit.sourceNumber, hf0, hf']⟩

/-- **Tree and places of the cells are the same.** -/
theorem tour_same {e e' : Pool} (A : Alike r r' e e') : treePart r.1 = treePart r'.1 := by
  obtain ⟨-,-,-,V,hV,hs⟩ := A.shows
  obtain ⟨-,-,-,W,hW,hs'⟩ := A.shows'
  have key : ∀ a, Same r r' (V a) (W a) := by
    refine address_cases _ ?_ ?_ fun a i h => ?_
    · have h1 := A.roots true
      have hb := hV.blue
      rw [A.sides _ _ h1 (hV.roots true).2.1, A.root] at hb
      exact enters_same hb hW.blue h1
    · have h1 := A.roots true
      have hb := hV.red
      rw [A.sides _ _ h1 (hV.roots true).2.1, A.root] at hb
      exact enters_same hb hW.red (A.roots false)
    · obtain ⟨⟨p,hp,sp⟩,-⟩ := hs a
      obtain ⟨⟨p',hp',sp'⟩,-⟩ := hs' a
      obtain ⟨he, -⟩ := ends_of A hV hW h hp hp' sp sp'
      have hb := A.branch _ _ h.caller he
      obtain ⟨j,hj,hc⟩ := hV.children a i
      obtain ⟨k,hk,hc'⟩ := hW.children a i
      obtain rfl := cut_unique hj (cut_same h hb hk)
      exact child_same h he (A.size _ _ h.caller) hb A.sides hj.1.1 hc hc'
  refine Prod.ext (funext fun a => ?_) (funext fun a => funext fun i => ?_)
  · obtain ⟨⟨p,hp,sp⟩,-⟩ := hs a
    obtain ⟨⟨p',hp',sp'⟩,-⟩ := hs' a
    have h := key a
    obtain ⟨he, h0⟩ := ends_of A hV hW h hp hp' sp sp'
    obtain rfl := node_same h he (A.size _ _ h.caller) (A.branch _ _ h.caller he) h0 sp sp'
    unfold nodeAt at hp hp'
    change r.1.1 a = r'.1.1 a
    cases h1 : r.1.1 a with
    | inl u => rw [h1] at hp; cases hp
    | inr x =>
      cases h2 : r'.1.1 a with
      | inl u => rw [h2] at hp'; cases hp'
      | inr y => rw [h1] at hp; rw [h2] at hp'; cases hp; cases hp'; rfl
  · change decide (frame r.1.2.1.1.1 '' placed r.1 a ∩ K13.ballUnion i).Nonempty = decide (frame r'.1.2.1.1.1 '' placed r'.1 a ∩ K13.ballUnion i).Nonempty
    rw [(hs a).2.2, (hs' a).2.2, (key a).part]

end CriticalFK.P1832
