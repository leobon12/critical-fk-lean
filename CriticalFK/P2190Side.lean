import CriticalFK.P2190Here

/-! P2190, part 4: what is on a side. P d c is the point number c of the ring d; different places are different points (`Sep`). `side_iff`: a place on a side was there at the start or came with a ring, and has survived. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2190
open I01 P2114 P2069 P1995 P598 P2067 P1645
open P1153 (path)

variable {v : SurfaceInput} {D : K13.Data} {V : S12.Address → K13.Visit} {P : S12.Address → ℝ → ST1.Sphere} {Q : S12.Address → ℝ≥0 → ST1.Sphere → Prop}

/-- Different points of rings are different points of the sphere. -/
def Sep (v : SurfaceInput) (P : S12.Address → ℝ → ST1.Sphere) : Prop :=
  ∀ d d' c c', IsRing v d → IsRing v d' → c ∈ Ioo (0:ℝ) 1 → c' ∈ Ioo (0:ℝ) 1 → P d c = P d' c' → d = d' ∧ c = c'

/-- The point q lies at the height H. -/
def Place (v : SurfaceInput) (P : S12.Address → ℝ → ST1.Sphere) (b : S12.Address) (l : At) (H : ℝ) (q : ST1.Sphere) : Prop := ∃ d c, Here v b l H d c ∧ P d c = q

/-- The height H at the start comes from the rim. -/
def Old (v : SurfaceInput) (P : S12.Address → ℝ → ST1.Sphere) (b : S12.Address) (p : S12.PrimaryNode) (s : F14.Side) (H : ℝ) (q : ST1.Sphere) : Prop :=
  ∃ r, Place v P b none r q ∧ r ≠ aimOf p ∧ H = fall s (perimOf p) (aimOf p) r

/-- What appears on the side s at the time t. -/
def Born (v : SurfaceInput) (P : S12.Address → ℝ → ST1.Sphere) (b : S12.Address) (p : S12.PrimaryNode) (s : F14.Side) (t : ℝ≥0) (H : ℝ) (q : ST1.Sphere) : Prop :=
  (t = 0 ∧ H < sideVal (path p) s 0 ∧ Old v P b p s H q) ∨ ∃ n L c, Kid v b n s t true L ∧ c ∈ Ioo (0:ℝ) 1 ∧ H = sideVal (path p) s t - c * L ∧ P (kid b n) c = q

def Low (p : S12.PrimaryNode) (s : F14.Side) (t₀ : ℝ≥0) (t : Cut) : ℝ := lowLim (path p) s (t₀,true) t

/-- A bridge lands at the time ρ on the point q, which has the property Q (it is the point of the trunk). -/
def Landed (v : SurfaceInput) (P : S12.Address → ℝ → ST1.Sphere) (Q : S12.Address → ℝ≥0 → ST1.Sphere → Prop) (b : S12.Address) (p : S12.PrimaryNode) (s : F14.Side) (ρ : ℝ≥0) (q : ST1.Sphere) : Prop :=
  (∃ n L, Kid v b n s ρ false L) ∧ Place v P b (some (s,(ρ,false))) (sideVal (path p) s ρ) q ∧ Q b ρ q

/-- All bridges land. -/
def Lands (v : SurfaceInput) (P : S12.Address → ℝ → ST1.Sphere) (Q : S12.Address → ℝ≥0 → ST1.Sphere → Prop) : Prop :=
  ∀ b p n s τ L, nodeAt v b = some p → Kid v b n s τ false L → ∃ q, Place v P b (some (s,(τ,false))) (sideVal (path p) s τ) q ∧ Q b τ q

theorem le_refl' (t : Cut) : Le t t := .inr ⟨rfl,id⟩
theorem le_zero {t₀ : ℝ≥0} {t : Cut} (h : Le (t₀,true) t) : Le origin t := by
  refine le_trans' ?_ h
  rcases (zero_le (a := t₀)).eq_or_lt with e | e
  · exact .inr ⟨e,fun _ => rfl⟩
  · exact .inl e
theorem not_origin {t₀ ρ : ℝ≥0} (h : Le (t₀,true) (ρ,false)) : t₀ < ρ := h.elim id fun h => absurd (h.2 rfl) (by simp)

theorem low_start {w : S12.SidePath} {s : F14.Side} {t : Cut} (W : ∀ r ≤ t.1, 0 ≤ sideVal w s r) (h : Le origin t) : lowLim w s origin t ≤ sideVal w s 0 := by
  refine low_le W le_rfl zero_le fun e => ?_
  rcases h with h | ⟨-,h⟩
  · exact absurd h (by rw [← e]; exact lt_irrefl _)
  · exact h rfl

theorem left_start {b : S12.Address} {p : S12.PrimaryNode} {s : F14.Side} {t : Cut} {H : ℝ} {q : ST1.Sphere} (h1 : H < sideVal (path p) s 0) (h2 : Old v P b p s H q) (h3 : Le origin t)
    (h4 : H < lowLim (path p) s origin t) : Left (Low p s) (Born v P b p s) t H q := ⟨0,Or.inl ⟨rfl,h1,h2⟩,h3,h4⟩

/-- **A place on a side was born and has survived**, or it is at the start. -/
theorem side_iff (R : Ready v D V) {b : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt v b = some p) {s : F14.Side} {t : Cut} {H : ℝ} {q : ST1.Sphere} :
    Place v P b (some (s,t)) H q ↔ (t = origin ∧ Old v P b p s H q) ∨ ((t.1 : ℝ≥0∞) < lifeOf p ∧ Left (Low p s) (Born v P b p s) t H q) := by
  constructor
  · rintro ⟨d,c,h,rfl⟩
    have key : ∀ {b l H d c}, Here v b l H d c → ∀ p s t, nodeAt v b = some p → l = some (s,t) →
        (t = origin ∧ Old v P b p s H (P d c)) ∨ ((t.1 : ℝ≥0∞) < lifeOf p ∧ Left (Low p s) (Born v P b p s) t H (P d c)) := by
      intro b l H d c h
      induction h with
      | blue | red | whole | born => intro _ _ _ _ e; cases e
      | start h1 h2 h3 _ =>
        intro p s t hp e
        cases e; cases Option.some.inj (hp.symm.trans h1)
        exact .inl ⟨rfl,_,⟨_,_,h2,rfl⟩,h3,rfl⟩
      | ring h1 h2 h3 h4 =>
        intro p s t hp e
        cases e; cases Option.some.inj (hp.symm.trans h1)
        obtain ⟨-,f2,f3,-⟩ := kid_facts hp h2
        refine .inr ⟨f2,_,.inr ⟨_,_,_,h2,⟨h3,h4⟩,rfl,rfl⟩,le_refl' _,?_⟩
        unfold Low; rw [low_self]; linarith [mul_pos h3 f3]
      | stay h1 _ h3 h4 h5 ih =>
        intro p s t hp e
        cases e; cases Option.some.inj (hp.symm.trans h1)
        have W := fun s => side_pos R hp h4 s
        refine .inr ⟨h4,?_⟩
        rcases ih _ _ _ hp rfl with ⟨rfl,g⟩ | ⟨-,t₀,g1,g2,g3⟩
        · exact left_start (h5.trans_le (low_start (W _) h3)) g h3 h5
        · exact ⟨t₀,g1,le_trans' g2 h3,low_trans (W _) g2 h3 g3 h5⟩
    exact key h p s t hp rfl
  · rintro (⟨rfl,r,⟨d,c,h,rfl⟩,h1,rfl⟩ | ⟨ht,t₀,h | h,h2,h3⟩)
    · exact ⟨d,c,.start hp h h1,rfl⟩
    · obtain ⟨rfl,-,r,⟨d,c,h,rfl⟩,h1,rfl⟩ := h
      exact ⟨d,c,.stay hp (.start hp h h1) h2 ht h3,rfl⟩
    · obtain ⟨n,L,c,k1,k2,rfl,rfl⟩ := h
      exact ⟨_,c,.stay hp (.ring hp k1 k2.1 k2.2) h2 ht h3,rfl⟩

end CriticalFK.P2190
