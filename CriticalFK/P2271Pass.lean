import CriticalFK.P2271Level
import CriticalFK.P2271Meet
import CriticalFK.P2271Ring
import CriticalFK.P2248
import CriticalFK.P2218

/-! P2271, part 8: **the new side of a passage.** The slot at depth c at the end t of the passage stands on the level h = E - c. Its place is a point of the ring which was exposed when the side last jumped over h (`Kind.ring`), or the point of the trunk where
the side last had the value h (`Kind.tip`). `place`: every depth has such a place; `apart`: different depths have different places. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2271
open I01 P2067 P1548
open P598 (kid perimOf sideOf lifeOf nodeAt BornAt)
open P1480 (turnTo)
open P2036 (nd)
open P2178 (trace SlotAt Shown Even)
open P2153 (Block)
open P2252 (Near Filled)
open P1644 (Fine side)
open P1153 (path life)
open P2185 (pt)
open P2082 (loop)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {D : K13.Data} {V : S12.Address → K13.Visit}

/-- What is used of one sample with its exploration. -/
structure Scene (y : RawSurfaceData Ω) (ω : Ω) (D : K13.Data) (V : S12.Address → K13.Visit) : Prop where
  fit : P1860.Fit y ω
  seen : P1867.Seen y.primary ω
  fine : ∀ a, Fine (side (path (nd (surfaceInput y ω) a)), life (nd (surfaceInput y ω) a))
  ready : P2219.Ready (surfaceInput y ω)
  smooth : P2178.Smooth y ω
  good : P2082.Good (surfaceInput y ω,D) V
  sharp : Sharp D

/-- What z is for the depth c. -/
inductive Kind (v : SurfaceInput) (D : K13.Data) (V : S12.Address → K13.Visit) (a : S12.Address) (k : Fin 2) (t : ℝ≥0) (E c : ℝ) (z : ST1.Sphere) : Prop
  | ring (i : ℕ) (σ : ℝ≥0) (hb : BornAt v a i k σ) (hs : (nd v (kid a i)).2.1 = true) (hσ : σ < t) (low : Function.leftLim (sideOf (nd v a) k) σ ≤ E - c)
      (up : ∀ u, σ ≤ u → u < t → E - c < sideOf (nd v a) k u) (hz : z = ringPath v D V (kid a i) ((sideOf (nd v a) k σ - (E - c)) / perimOf (nd v (kid a i))))
  | tip (ρ : ℝ≥0) (hρ : ρ < t) (val : sideOf (nd v a) k ρ = E - c) (up : ∀ u, ρ < u → u < t → E - c < sideOf (nd v a) k u) (hz : z = pt D V a ρ)

variable (C : Scene y ω D V)
include C

/-- The jump at the birth of a positive child. -/
theorem Scene.jump {a : S12.Address} {i : ℕ} {k : Fin 2} {σ : ℝ≥0} (hb : BornAt (surfaceInput y ω) a i k σ) (hs : (nd (surfaceInput y ω) (kid a i)).2.1 = true) :
    Function.leftLim (sideOf (nd (surfaceInput y ω) a) k) σ = sideOf (nd (surfaceInput y ω) a) k σ - perimOf (nd (surfaceInput y ω) (kid a i)) ∧ 0 < perimOf (nd (surfaceInput y ω) (kid a i)) ∧ 0 < σ := by
  obtain ⟨p, q, h1, h2, h3, h4, h5, h6⟩ := hb
  cases P2219.node C.ready h1
  cases P2219.node C.ready h2
  rw [ite_eq_left hs] at h6
  have := P143.leftNeBot h4
  exact ⟨leftLim_eq_of_tendsto h6, h3, h4⟩

/-- No left limit before a jump is a minimum from the left. -/
theorem Scene.back (a : S12.Address) (k : Fin 2) {τ : ℝ≥0} (h : (τ : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) a)) (hj : Function.leftLim (sideOf (nd (surfaceInput y ω) a) k) τ ≠ sideOf (nd (surfaceInput y ω) a) k τ) :
    ¬ P143.BackAt (sideOf (nd (surfaceInput y ω) a) k) τ (Function.leftLim (sideOf (nd (surfaceInput y ω) a) k) τ) := fun hn => by
  obtain ⟨k', hk⟩ : ∃ k' : Fin 2, k ≠ k' := by fin_cases k; exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
  exact C.fine a 0 τ 0 h ⟨k, k', hk, .inr (.inr (.inl ⟨hj, .inr hn⟩))⟩

theorem Scene.fwd (a : S12.Address) (k : Fin 2) {τ : ℝ≥0} (h : (τ : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) a)) (hj : Function.leftLim (sideOf (nd (surfaceInput y ω) a) k) τ ≠ sideOf (nd (surfaceInput y ω) a) k τ) :
    ¬ P143.FwdAt (sideOf (nd (surfaceInput y ω) a) k) τ (sideOf (nd (surfaceInput y ω) a) k τ) := fun hn => by
  obtain ⟨k', hk⟩ : ∃ k' : Fin 2, k ≠ k' := by fin_cases k; exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
  exact C.fine a 0 τ 0 h ⟨k, k', hk, .inr (.inr (.inl ⟨hj, .inl hn⟩))⟩

theorem Scene.positive {g : S12.Address} (hs : (nd (surfaceInput y ω) g).2.1 = true) : (V g).positive = true := (C.good.ready.signs g).1.symm.trans hs

/-- The trunk has no double point. -/
theorem Scene.once {a : S12.Address} {ρ ρ' : ℝ≥0} (h : (ρ : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) a)) (h' : (ρ' : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) a)) (e : pt D V a ρ = pt D V a ρ') : ρ = ρ' := by
  have R := C.good.ready
  have hmet : K13.Met D.1 (V a).caller := R.tour.met a
  have h1 := (C.sharp (V a).caller (V a).goal hmet).2.1
  have e1 := P1863.embed_inj (r := (surfaceInput y ω,D)) C.good.rim.tour.charts hmet (h1 _) (h1 _) e
  have X := R.run a
  have l1 := (R.alive a ρ).1 h
  have l2 := (R.alive a ρ').1 h'
  have top := X.dies.ne
  have m1 : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) < ((V a).branch D.1).exploration.lifetime → u ∈ Icc 0 ((V a).branch D.1).exploration.lifetime.toNNReal := fun {u} hu =>
    ⟨zero_le, by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal top]; exact hu.le⟩
  exact add_left_cancel (X.trunk.2 (m1 l1) (m1 l2) (by rw [S07.completedTrunk_before _ _ l1, S07.completedTrunk_before _ _ l2]; exact e1))

omit C in
/-- One created side of a passage: the interface F of the caller a on the side k at the end t of the window [s,t). -/
structure Pass (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) (a : S12.Address) (k : Fin 2) (s t : ℝ≥0) (h : ℕ → ℕ) (E L : ℝ) : Prop where
  life : (t : ℝ≥0∞) < lifeOf (nd (surfaceInput y b.ω) a)
  lt : s < t
  stop : P1823.Stop y.primary b.ω a (nd (surfaceInput y b.ω) a) 0 h t
  end_ : Tendsto (sideOf (nd (surfaceInput y b.ω) a) k) (𝓝[<] t) (𝓝 E)
  low : IsGLB (sideOf (nd (surfaceInput y b.ω) a) k '' Ico s t) (E - L)
  shown : Shown y (b.face y q) (fun j => SlotAt y b.ω j a (h j) k) L
  taken : P2200.Taken y.primary.scale (b.face y q) L
  edge : ∀ᶠ j in atTop, ∀ e ∈ b.face y q j, (trace y b.ω j e.1).Nonempty

end CriticalFK.P2271
