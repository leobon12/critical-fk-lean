import CriticalFK.P2114Defs

/-! P2190, part 1: one side of a caller in the abstract. `Line`: heights `val`, minima `low`, births `born t H q` (at the time t the point q appears at the height H; t = 0: it is there from the start), landings of bridges `land`.
**`Match.cut`**: if two lines have the same births, in the same order at each time, and the same landings, then at every cut the same points are left, in the same order. No induction over time: a place H which survives in x and
not in y has a place H₁ above it, born together with H, which survives in x too; the first landing of y below H₁ is a point of a birth; whichever birth it is, x lands there too low. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2190
open P2114 P1645

theorem le_trans' {a b c : Cut} (h : Le a b) (h' : Le b c) : Le a c := by
  rcases h with h | ⟨h,k⟩ <;> rcases h' with h' | ⟨h',k'⟩
  · exact .inl (h.trans h')
  · exact .inl (h.trans_eq h')
  · exact .inl (h.trans_lt h')
  · exact .inr ⟨h.trans h',fun e => k' (k e)⟩

theorem le_fst {a b : Cut} (h : Le a b) : a.1 ≤ b.1 := h.elim le_of_lt fun h => h.1.le

section Line
variable {Q : Type*}

structure Line (val : ℝ≥0 → ℝ) (low : ℝ≥0 → Cut → ℝ) (alive : ℝ≥0 → Prop) (born : ℝ≥0 → ℝ → Q → Prop) (land : ℝ≥0 → Q → Prop) : Prop where
  up : ∀ {t₀ t₁ t H q}, born t₁ H q → t₀ < t₁ → Le (t₁,true) t → alive t.1 → low t₀ t < H
  top : ∀ {t H q}, born t H q → H < val t
  pos : ∀ {t H q}, born t H q → 0 ≤ H
  less : ∀ {t₀ ρ t}, t₀ ≤ ρ → Le (ρ,true) t → alive t.1 → low t₀ t ≤ val ρ
  one : ∀ {t t' H H' q}, born t H q → born t' H' q → t = t' ∧ H = H'
  dense : ∀ {t₀ t h}, alive t.1 → Le (t₀,true) t → 0 ≤ h → h < low t₀ t → ∃ H t₁ q, h < H ∧ H < low t₀ t ∧ born t₁ H q ∧ Le (t₁,true) t ∧ H < low t₁ t
  dips : ∀ {t₀ t h}, alive t.1 → Le (t₀,true) t → low t₀ t < h → h < val t₀ → ∃ ρ q, land ρ q ∧ t₀ < ρ ∧ Le (ρ,true) t ∧ val ρ < h ∧ val ρ < low t₀ (ρ,false)
  lands : ∀ {ρ q}, alive ρ → land ρ q → ∃ t₁, born t₁ (val ρ) q ∧ t₁ < ρ ∧ val ρ < low t₁ (ρ,false)

/-- The same births in the same order, and the same landings. -/
structure Match (alive : ℝ≥0 → Prop) (born born' : ℝ≥0 → ℝ → Q → Prop) (land land' : ℝ≥0 → Q → Prop) : Prop where
  fwd : ∀ {t H q}, born t H q → ∃ H', born' t H' q
  back : ∀ {t H q}, born' t H q → ∃ H', born t H' q
  order : ∀ {t H₁ q₁ H₂ q₂ H₁' H₂'}, born t H₁ q₁ → born t H₂ q₂ → born' t H₁' q₁ → born' t H₂' q₂ → (H₁ < H₂ ↔ H₁' < H₂')
  lands : ∀ {ρ q}, alive ρ → (land ρ q ↔ land' ρ q)

theorem Match.symm {alive : ℝ≥0 → Prop} {born born' : ℝ≥0 → ℝ → Q → Prop} {land land' : ℝ≥0 → Q → Prop} (M : Match alive born born' land land') : Match alive born' born land' land :=
  ⟨M.back,M.fwd,fun h1 h2 h3 h4 => (M.order h3 h4 h1 h2).symm,fun h => (M.lands h).symm⟩

/-- What is left at the cut t. -/
def Left (low : ℝ≥0 → Cut → ℝ) (born : ℝ≥0 → ℝ → Q → Prop) (t : Cut) (H : ℝ) (q : Q) : Prop := ∃ t₀, born t₀ H q ∧ Le (t₀,true) t ∧ H < low t₀ t

variable {val val' : ℝ≥0 → ℝ} {low low' : ℝ≥0 → Cut → ℝ} {alive : ℝ≥0 → Prop} {born born' : ℝ≥0 → ℝ → Q → Prop} {land land' : ℝ≥0 → Q → Prop}

/-- **KEY**: a place which survives in x survives in y. -/
theorem survive (X : Line val low alive born land) (Y : Line val' low' alive born' land') (M : Match alive born born' land land') (dn : ∀ {s t}, s ≤ t → alive t → alive s)
    {t₀ : ℝ≥0} {t : Cut} {H H' : ℝ} {q : Q} (h : born t₀ H q) (h' : born' t₀ H' q) (ht : alive t.1) (h0 : Le (t₀,true) t) (hs : H < low t₀ t) : H' < low' t₀ t := by
  by_contra hn
  obtain ⟨H₁,t₁,q₁,a1,a2,a3,a4,a5⟩ := X.dense ht h0 (X.pos h) hs
  obtain rfl : t₁ = t₀ := by
    rcases lt_trichotomy t₁ t₀ with e | e | e
    · linarith [X.up h e h0 ht]
    · exact e
    · linarith [X.up a3 e a4 ht]
  obtain ⟨H₁',b1⟩ := M.fwd a3
  have b2 : H' < H₁' := (M.order h a3 h' b1).1 a1
  obtain ⟨ρ,p,c1,c2,c3,c4,c5⟩ := Y.dips ht h0 ((not_lt.1 hn).trans_lt b2) (Y.top b1)
  have hρ : alive ρ := dn (le_fst c3) ht
  obtain ⟨t₂,d1,d2,d3⟩ := Y.lands hρ c1
  obtain ⟨t₃,e1,e2,e3⟩ := X.lands hρ ((M.lands hρ).2 c1)
  obtain ⟨_,f1⟩ := M.fwd e1
  obtain rfl := (Y.one d1 f1).1
  have g := X.less c2.le c3 ht
  rcases lt_trichotomy t₂ t₁ with e | rfl | e
  · linarith [X.up h e (t := (ρ,false)) (.inl c2) hρ]
  · linarith [(M.order e1 a3 d1 b1).2 c4]
  · linarith [Y.up d1 e (t := (ρ,false)) (.inl d2) hρ]

/-- **The same points are left**, -/
theorem Left.match (X : Line val low alive born land) (Y : Line val' low' alive born' land') (M : Match alive born born' land land') (dn : ∀ {s t}, s ≤ t → alive t → alive s)
    {t : Cut} (ht : alive t.1) {H : ℝ} {q : Q} (h : Left low born t H q) : ∃ H', Left low' born' t H' q := by
  obtain ⟨t₀,h1,h2,h3⟩ := h
  obtain ⟨H',h4⟩ := M.fwd h1
  exact ⟨H',t₀,h4,h2,survive X Y M dn h1 h4 ht h2 h3⟩

theorem Left.one (X : Line val low alive born land) {t : Cut} {H H' : ℝ} {q : Q} (h : Left low born t H q) (h' : Left low born t H' q) : H = H' := by
  obtain ⟨_,h1,-⟩ := h
  obtain ⟨_,h2,-⟩ := h'
  exact (X.one h1 h2).2

/-- in the same order. -/
theorem Left.order (X : Line val low alive born land) (Y : Line val' low' alive born' land') (M : Match alive born born' land land')
    {t : Cut} (ht : alive t.1) {H₁ H₂ H₁' H₂' : ℝ} {q₁ q₂ : Q} (h₁ : Left low born t H₁ q₁) (h₂ : Left low born t H₂ q₂) (h₁' : Left low' born' t H₁' q₁) (h₂' : Left low' born' t H₂' q₂) :
    H₁ < H₂ ↔ H₁' < H₂' := by
  obtain ⟨t₁,a1,a2,a3⟩ := h₁
  obtain ⟨t₂,b1,b2,b3⟩ := h₂
  obtain ⟨t₃,c1,c2,c3⟩ := h₁'
  obtain ⟨t₄,d1,d2,d3⟩ := h₂'
  obtain ⟨_,e1⟩ := M.fwd a1
  obtain ⟨_,e2⟩ := M.fwd b1
  obtain rfl := (Y.one e1 c1).1
  obtain rfl := (Y.one e2 d1).1
  rcases lt_trichotomy t₁ t₂ with e | rfl | e
  · exact iff_of_true (a3.trans (X.up b1 e b2 ht)) (c3.trans (Y.up d1 e b2 ht))
  · exact M.order a1 b1 c1 d1
  · exact iff_of_false (not_lt.2 (b3.trans (X.up a1 e a2 ht)).le) (not_lt.2 (d3.trans (Y.up c1 e a2 ht)).le)

/-- A line read in another clock. -/
theorem Line.clock (X : Line val low alive born land) (θ : ℝ≥0 ≃o ℝ≥0) {alive₀ : ℝ≥0 → Prop} (ha : ∀ t, alive (θ t) ↔ alive₀ t) :
    Line (fun t => val (θ t)) (fun t₀ t => low (θ t₀) (θ t.1,t.2)) alive₀ (fun t => born (θ t)) (fun t => land (θ t)) := by
  have le : ∀ {a b : Cut}, Le (θ a.1,a.2) (θ b.1,b.2) ↔ Le a b := fun {a b} => by
    unfold Le; simp only [θ.lt_iff_lt, θ.injective.eq_iff]
  constructor
  · intro t₀ t₁ t H q h h0 h1 ht; exact X.up h (θ.lt_iff_lt.2 h0) (le.2 h1) ((ha _).2 ht)
  · intro t H q h; exact X.top h
  · intro t H q h; exact X.pos h
  · intro t₀ ρ t h h1 ht; exact X.less (θ.le_iff_le.2 h) (le.2 h1) ((ha _).2 ht)
  · intro t t' H H' q h h'; exact ⟨θ.injective (X.one h h').1,(X.one h h').2⟩
  · intro t₀ t h ht h1 h2 h3
    obtain ⟨H,t₁,q,a1,a2,a3,a4,a5⟩ := X.dense (t := (θ t.1,t.2)) ((ha _).2 ht) (le.2 h1) h2 h3
    obtain ⟨t₁,rfl⟩ := θ.surjective t₁
    exact ⟨H,t₁,q,a1,a2,a3,le.1 a4,a5⟩
  · intro t₀ t h ht h1 h2 h3
    obtain ⟨ρ,q,a1,a2,a3,a4,a5⟩ := X.dips (t := (θ t.1,t.2)) ((ha _).2 ht) (le.2 h1) h2 h3
    obtain ⟨ρ,rfl⟩ := θ.surjective ρ
    exact ⟨ρ,q,a1,θ.lt_iff_lt.1 a2,le.1 a3,a4,a5⟩
  · intro ρ q hρ h
    obtain ⟨t₁,a1,a2,a3⟩ := X.lands ((ha _).2 hρ) h
    obtain ⟨t₁,rfl⟩ := θ.surjective t₁
    exact ⟨t₁,a1,θ.lt_iff_lt.1 a2,a3⟩

theorem Left.clock (θ : ℝ≥0 ≃o ℝ≥0) {t : Cut} {H : ℝ} {q : Q} : Left low born (θ t.1,t.2) H q ↔ Left (fun t₀ t => low (θ t₀) (θ t.1,t.2)) (fun t => born (θ t)) t H q := by
  have le : ∀ {a b : Cut}, Le (θ a.1,a.2) (θ b.1,b.2) ↔ Le a b := fun {a b} => by
    unfold Le; simp only [θ.lt_iff_lt, θ.injective.eq_iff]
  constructor
  · rintro ⟨t₀,h1,h2,h3⟩
    obtain ⟨t₀,rfl⟩ := θ.surjective t₀
    exact ⟨t₀,h1,le.1 h2,h3⟩
  · rintro ⟨t₀,h1,h2,h3⟩
    exact ⟨θ t₀,h1,le.2 h2,h3⟩

end Line

/-! ## Minima of a path -/
section Low
variable {w : S12.SidePath} {s : F14.Side}

theorem left_lim (w : S12.SidePath) (s : F14.Side) (t : ℝ≥0) : Tendsto (sideVal w s) (𝓝[<] t) (𝓝 (Function.leftLim (sideVal w s) t)) := P1311.cd_left w (ix s) t

theorem left_ge {a : ℝ} {c t : ℝ≥0} (hc : c < t) (h : ∀ r, c ≤ r → r < t → a ≤ sideVal w s r) : a ≤ Function.leftLim (sideVal w s) t := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨c,hc⟩
  refine ge_of_tendsto (left_lim w s t) ?_
  filter_upwards [Ioo_mem_nhdsLT hc] with r hr using h r hr.1.le hr.2

theorem low_bdd {c c' : Cut} (h : ∀ r ≤ c'.1, 0 ≤ sideVal w s r) : BddBelow (lowSet w s c c') := by
  refine ⟨0,?_⟩
  rintro x (⟨r,-,h2,-,rfl⟩ | ⟨-,h2,rfl⟩)
  · exact h r h2
  rcases eq_or_ne c.1 0 with e | e
  · rw [e, leftLim_eq_of_isBot (fun _ => zero_le)]; exact h _ zero_le
  · exact left_ge (pos_iff_ne_zero.2 e) fun r _ hr => h r (hr.le.trans h2)

theorem low_le {c c' : Cut} (h : ∀ r ≤ c'.1, 0 ≤ sideVal w s r) {r : ℝ≥0} (h1 : c.1 ≤ r) (h2 : r ≤ c'.1) (h3 : r = c'.1 → c'.2 = true) : lowLim w s c c' ≤ sideVal w s r :=
  csInf_le (low_bdd h) (.inl ⟨r,h1,h2,h3,rfl⟩)

theorem low_le_left {c c' : Cut} (h : ∀ r ≤ c'.1, 0 ≤ sideVal w s r) {τ : ℝ≥0} (h1 : c.1 < τ) (h2 : τ ≤ c'.1) : lowLim w s c c' ≤ Function.leftLim (sideVal w s) τ :=
  left_ge h1 fun _ r1 r2 => low_le h r1 (r2.le.trans h2) fun e => absurd (r2.trans_le h2) (by rw [e]; exact lt_irrefl _)

theorem low_val {t₀ : ℝ≥0} {t : Cut} (h : ∀ r ≤ t.1, 0 ≤ sideVal w s r) (h1 : Le (t₀,true) t) : lowLim w s (t₀,true) t ≤ valAt w s t := by
  unfold valAt
  split_ifs with e
  · exact low_le h (le_fst h1) le_rfl fun _ => e
  · rcases h1 with h1 | ⟨-,h1⟩
    · exact low_le_left h h1 le_rfl
    · exact absurd (h1 rfl) e

theorem low_self (τ : ℝ≥0) : lowLim w s (τ,true) (τ,true) = sideVal w s τ := by
  have : lowSet w s (τ,true) (τ,true) = {sideVal w s τ} := by
    ext x
    constructor
    · rintro (⟨r,h1,h2,-,rfl⟩ | ⟨h,-⟩)
      · rw [show r = τ from le_antisymm h2 h1]; rfl
      · cases h
    · rintro rfl; exact .inl ⟨τ,le_rfl,le_rfl,fun _ => rfl,rfl⟩
  unfold lowLim; rw [this, csInf_singleton]

theorem low_nonempty {t₀ : ℝ≥0} {t : Cut} (h1 : Le (t₀,true) t) : (lowSet w s (t₀,true) t).Nonempty := by
  refine ⟨_,.inl ⟨t₀,le_rfl,le_fst h1,fun e => ?_,rfl⟩⟩
  rcases h1 with h1 | ⟨-,h1⟩
  · exact absurd h1 (by rw [← e]; exact lt_irrefl _)
  · exact h1 rfl

/-- Survival in two steps. -/
theorem low_trans {t₀ : ℝ≥0} {t t' : Cut} (h : ∀ r ≤ t'.1, 0 ≤ sideVal w s r) (h1 : Le (t₀,true) t) (h2 : Le t t') {H : ℝ} (a : H < lowLim w s (t₀,true) t) (b : H < lowLim w s t t') :
    H < lowLim w s (t₀,true) t' := by
  refine (lt_min a b).trans_le (le_csInf (low_nonempty (le_trans' h1 h2)) ?_)
  rintro x (⟨r,r1,r2,r3,rfl⟩ | ⟨h,-⟩)
  swap; · cases h
  by_cases e : r ≤ t.1 ∧ (r = t.1 → t.2 = true)
  · exact (min_le_left _ _).trans (low_le (fun r hr => h r (hr.trans (le_fst h2))) r1 e.1 e.2)
  · refine (min_le_right _ _).trans (low_le h ?_ r2 r3)
    by_contra hn
    exact e ⟨(not_le.1 hn).le,fun e' => absurd (e' ▸ not_le.1 hn) (lt_irrefl _)⟩

/-- An earlier end gives a larger minimum. -/
theorem low_mono {t₀ : ℝ≥0} {t t' : Cut} (h : ∀ r ≤ t'.1, 0 ≤ sideVal w s r) (h1 : Le (t₀,true) t) (h2 : Le t t') : lowLim w s (t₀,true) t' ≤ lowLim w s (t₀,true) t := by
  refine csInf_le_csInf (low_bdd h) (low_nonempty h1) ?_
  rintro x (⟨r,r1,r2,r3,rfl⟩ | ⟨h,-⟩)
  swap; · cases h
  refine .inl ⟨r,r1,r2.trans (le_fst h2),fun e => ?_,rfl⟩
  rcases h2 with h2 | ⟨h2,h3⟩
  · exact absurd (r2.trans_lt h2) (by rw [e]; exact lt_irrefl _)
  · exact h3 (r3 (e.trans h2.symm))
end Low

end CriticalFK.P2190
