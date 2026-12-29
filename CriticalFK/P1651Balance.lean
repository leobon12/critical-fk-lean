import CriticalFK.P1651View

/-! P1651: the balance of rings and of their slices passes to every recoupling. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1651
open I01 P1641

def ringBalanced (δ P : ℝ) (v : Key) : Prop := ∀ e ∈ v.trace, ∀ side runs, e.step = .face side runs →
  |(runs.length : ℝ) - runs.sum| < δ * P

/-- Balance of the slices of one panel with B outer bases. -/
def panelBalanced {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (B : ℕ) (δ : ℝ) : Prop :=
  ∀ lo hi : ℕ, lo ≤ hi → hi ≤ B →
    |((((List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi).length : ℕ) : ℝ) -
      2 * ((hi : ℝ) - lo)| < δ

def centralBalanced (δ P : ℝ) (v : Key) : Prop := panelBalanced v.central (palmBlue v.palm) (δ * P)

theorem centralBalanced_key (δ P : ℝ) (z : PalmSample) :
    centralBalanced δ P (key [] [] z) = panelBalanced (centralPanel z) (palmBlue z) (δ * P) :=
  congrArg₂ (fun (r : RingPanel (ST1.representative z.2.1.1.1)) B => panelBalanced r B (δ * P))
    (central_key [] [] z) (blue_key [] [] z)

def slicesBalanced (δ P : ℝ) (v : Key) : Prop := ∀ e ∈ v.trace, ∀ side runs, e.step = .face side runs →
  ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length →
    |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| < δ * P

theorem frac_mul_le {n : ℕ} {ε P : ℝ} (h : unitFrac n < ε) (hP : 1 ≤ P) : unitFrac n * P ≤ ε * P :=
  mul_le_mul_of_nonneg_right h.le (by linarith)

theorem ringBalance_transfers : P1382.Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law, RingBalance y.primary ω := by
  refine transfers_point (fun Ω _ p ω => RingBalance p ω) (I := S12.Address × ℕ)
    (fun i P => readEvent i.1 [] (ringBalanced (unitFrac i.2) P))
    (fun i P => readEvent_measurable _ _ _) (fun κ Ω _ x hx => (mesh_of_surface hx).mono fun ω h => h.2.2.2.1) ?_
  intro Ω Ω' _ _ p ω q ω' ⟨h1,h2,_,hk⟩ hp a ε hε
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  have h3 := hk (a,n) (hp a (unitFrac n) (unitFrac_pos n))
  filter_upwards [h3, h2] with j hj h2 e he side runs hs
  exact (hj e he side runs hs).trans_le (frac_mul_le hn h2)

/-- The central part of `SliceBalance`. -/
def CentralBalance {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, panelBalanced (centralPanel (p.finite j ω)) (palmBlue (p.finite j ω)) (ε * p.scale j)

/-- The part of `SliceBalance` on the rings of the callers. -/
def CallerBalance {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ a : S12.Address, ∀ᶠ j in atTop, slicesBalanced ε (p.scale j) (key a [] (p.finite j ω))

theorem sliceBalance_iff {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) :
    SliceBalance p ω ↔ CentralBalance p ω ∧ CallerBalance p ω :=
  ⟨fun h => ⟨fun ε hε => (h ε hε).1,fun ε hε => (h ε hε).2⟩,fun h ε hε => ⟨h.1 ε hε,h.2 ε hε⟩⟩

theorem centralBalance_transfers : P1382.Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law, CentralBalance y.primary ω := by
  refine transfers_point (fun Ω _ p ω => CentralBalance p ω) (I := ℕ)
    (fun n P => readEvent [] [] (centralBalanced (unitFrac n) P)) (fun n P => readEvent_measurable _ _ _)
    (fun κ Ω _ x hx => (mesh_of_surface hx).mono fun ω h => ((sliceBalance_iff _ _).1 h.2.2.2.2).1) ?_
  intro Ω Ω' _ _ p ω q ω' ⟨h1,h2,_,hk⟩ hp ε hε
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  have h3 := hk n ((hp (unitFrac n) (unitFrac_pos n)).mono fun j hj =>
    (centralBalanced_key (unitFrac n) (p.scale j) (p.finite j ω)).mpr hj)
  filter_upwards [h3, h2] with j hj h2 lo hi h5 h6
  have h7 : panelBalanced _ _ _ := (centralBalanced_key (unitFrac n) (q.scale j) (q.finite j ω')).mp hj
  exact (h7 lo hi h5 h6).trans_le (frac_mul_le hn h2)

theorem callerBalance_transfers : P1382.Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law, CallerBalance y.primary ω := by
  refine transfers_point (fun Ω _ p ω => CallerBalance p ω) (I := S12.Address × ℕ)
    (fun i P => readEvent i.1 [] (slicesBalanced (unitFrac i.2) P)) (fun i P => readEvent_measurable _ _ _)
    (fun κ Ω _ x hx => (mesh_of_surface hx).mono fun ω h => ((sliceBalance_iff _ _).1 h.2.2.2.2).2) ?_
  intro Ω Ω' _ _ p ω q ω' ⟨h1,h2,_,hk⟩ hp ε hε a
  obtain ⟨n,hn⟩ := exists_unitFrac hε
  filter_upwards [hk (a,n) (hp (unitFrac n) (unitFrac_pos n) a), h2] with j hj h2 e he side runs hs lo hi h5 h6
  exact (hj e he side runs hs lo hi h5 h6).trans_le (frac_mul_le hn h2)

theorem sliceBalance_transfers : P1382.Transfers fun _ _ y => ∀ᵐ ω ∂y.primary.law, SliceBalance y.primary ω := by
  intro κ Ω _ x hx hs
  obtain ⟨e,he,h⟩ := (centralBalance_transfers.and callerBalance_transfers) κ Ω x hx hs
  refine ⟨e,he,fun Ω' _ y r hf => ?_⟩
  filter_upwards [(h Ω' y r hf).1, (h Ω' y r hf).2] with ω h1 h2
  exact (sliceBalance_iff _ _).2 ⟨h1,h2⟩

end CriticalFK.P1651
