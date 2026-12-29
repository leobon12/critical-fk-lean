import CriticalFK.P1172Defs
import CriticalFK.P911Step

/-! P1172, gluing 1: the predicate of the induction (`P911.Fine` with the estimates for the darts), and the passage from the frame of the
source-rooted filling to the frame of the original filling (`P911.fine_turn`, `P911.space_turn`) with the cells of the darts. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace CriticalFK.P1172
open S48 I01 S03 P911 P660

/-- One level: sweeps and ends (contract of a gap). -/
def LevelSweeps : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (L : LevelData), Level T ω L →
    ∀ (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)), KidsNear T ω L F 𝒦 →
      ∀ (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ), IsLevelMap T ω L (fun n => (H n).cap) F G → FramesFollow H G →
        ∀ (m : ℕ) (s : ℝ), 0 < s → NodeMod T ω (rad m) s → ∀ᶠ n in atTop, ∀ B,
          SweepFamily (L.x n) (L.split n) (L.word n) (T.path ω).1.toReal s B → HeldIn (1 / (2 * ((m : ℝ) + 1))) (H n) id B

/-- One level: rings (contract of a gap). -/
def LevelRings : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (L : LevelData), Level T ω L →
    ∀ (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)), KidsNear T ω L F 𝒦 →
      ∀ (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ), IsLevelMap T ω L (fun n => (H n).cap) F G → FramesFollow H G →
        ∀ (m : ℕ) (s : ℝ), 0 < s → NodeMod T ω (rad m) s → ∀ᶠ n in atTop, ∀ B,
          RingFamily (L.x n) (L.split n) (L.word n) s B → HeldIn (1 / (2 * ((m : ℝ) + 1))) (H n) id B

/-- One caller: its sets of sides are sets of darts of the source-rooted disk (contract of a gap). -/
def CallerDarts : Prop :=
  ∀ (k : ℕ) (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)), P656.CallerValid c →
    ∀ (E : FDisk) (r : DiskDart E.1.2 ≃ DiskDart c.disk.filling.2), IsReroot E.1 c.disk.filling c.sourceIndex r →
      ∀ l₀, Explores E (callerSplit x c) (callerSteps x c) l₀ → ∀ (τ s : ℝ) B, Family x c c.disk.filling.1 τ s B →
        B ⊆ range c.disk.dart ∧ ∃ B', (SweepFamily E (callerSplit x c) (callerSteps x c) τ s B' ∨ RingFamily E (callerSplit x c) (callerSteps x c) s B') ∧
          ∀ β, c.disk.dart (r β) ∈ B → β ∈ B'

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The caller below `c` at `b` has its estimates for the size `1/(m+1)`, in the frame `F` of the filling of `c`. -/
def HeldAt (Φ : FanSpace T Z) (z : Z) (a : List ℕ) {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) {D : S08.Filling}
    (φ : DiskDart D.2 → TutteSide (ST1.representative x.1.1)) (F : Frame D) (b : List ℕ) (m : ℕ) : Prop :=
  ∃ c', descendCaller x c b = some c' ∧ ∀ B, Family x c' c'.disk.filling.1 (Φ.path z (a ++ b)).1.toReal (mod Φ z a b m) B →
    B ⊆ range c'.disk.dart ∧ HeldIn (1 / ((m : ℝ) + 1)) F φ B

/-- `P911.Fine` with the estimates of all callers above the last generation. -/
structure FineH (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (e : ℕ) (ε : ℝ) {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) {D : S08.Filling} (φ : DiskDart D.2 → TutteSide (ST1.representative x.1.1))
    (F : Frame D) (y : LoopDisk) : Prop where
  fine : Fine Φ z a e ε x c φ F y
  held : ∀ b : List ℕ, b.length < e → (∀ i ∈ b, (i : ℝ) < 1 / ε) → ∀ m : ℕ, (m : ℝ) < 1 / ε → HeldAt Φ z a x c φ F b m

variable {Φ : FanSpace T Z} {z : Z}

theorem FineH.mono {a e} {ε δ : ℝ} (h0 : 0 < ε) (h : ε ≤ δ) {k : ℕ} {x : FiniteSample k}
    {c : FanCaller (ST1.representative x.1.1)} {D : S08.Filling} {φ : DiskDart D.2 → TutteSide (ST1.representative x.1.1)}
    {F : Frame D} {y : LoopDisk} (H : FineH Φ z a e ε x c φ F y) : FineH Φ z a e δ x c φ F y :=
  have hl := one_div_le_one_div_of_le h0 h
  ⟨H.fine.mono h0 h, fun b hb hi m hm => H.held b hb (fun i hib => (hi i hib).trans_le hl) m (hm.trans_le hl)⟩

section
variable {E E₀ : S08.Filling} {s : ℕ} {r : DiskDart E.2 ≃ DiskDart E₀.2}

theorem held_turn {ε : ℝ} {α : Type} {H : Frame E} {F : Frame E₀} (h : ∀ a, F.place '' dartCell F.cap (r a) = H.place '' dartCell H.cap a)
    {φ : DiskDart E₀.2 → α} {B : Set α} (hh : HeldIn ε H (φ ∘ r) B) : HeldIn ε F φ B := by
  intro β β' hβ hβ' q hq q' hq'
  obtain ⟨γ, rfl⟩ := r.surjective β
  obtain ⟨γ', rfl⟩ := r.surjective β'
  exact hh γ γ' hβ hβ' q (h γ ▸ hq) q' (h γ' ▸ hq')

/-- `P911.fine_turn` with the cells. -/
theorem fine_turn' (hr : IsReroot E E₀ s r) {J : JoinedDisk E₀.1 E₀.2} (h : J.Exact) (hk : 0 < E₀.1)
    {H : Frame E} (hH : H.cap = turnCap hr hk J) :
    ∃ F : Frame E₀, F.cap = J ∧ (∀ a, F.place '' dartCell F.cap (r a) = H.place '' dartCell H.cap a) ∧ (∀ ε K, FlagsNear ε K H → FlagsNear ε K F) ∧
      (∀ ε K y, LoopsNear ε K H y → LoopsNear ε K F y) ∧
      (∀ ε (C : S08.Filling) (g : DiskDart C.2 → DiskDart E.2) view deep, Sits ε H g view deep → Sits ε F (r ∘ g) view deep) ∧
      ∀ ε y, BoundaryNear ε H y → ∀ i b t, ringFlag F.cap ((i + s) % E₀.1) b = some t → i < E₀.1 → ∀ p,
        F.place (spot F.cap t p) ∈ closedDisc → dist (F.place (spot F.cap t p)) (OnePoint.some (y.label (i / E₀.1))) < ε := by
  obtain ⟨cap, exact, place, tour, spec, seam, outer⟩ := H
  dsimp only at hH
  subst hH
  have hE : (E.1 : ℝ) = E₀.1 := by rw [hr.1]
  have hcell : ∀ a, place '' dartCell J (r a) = place '' dartCell (turnCap hr hk J) a := fun a => by rw [turnCap_cell]
  refine ⟨⟨J, h, place, tour, spec, ?_, ?_⟩, rfl, hcell, fun ε K h => h, ?_, ?_, ?_⟩
  · rw [← turnCap_loop hr hk J h]; exact seam
  · rw [← turnCap_red hr hk J h]; exact outer
  · rintro ε K y ⟨A, B, e, h3, h4, h5, h6⟩
    have hl := turnCap_loop hr hk J h
    refine ⟨A, B, e, ?_, ?_, ?_, h6⟩
    · exact fun hh => h3 (by rw [hl]; exact hh)
    · intro i
      have := h4 i
      rw [hE] at this
      exact this
    · exact fun i hi hi' => h5 i hi (by rw [hl]; exact hi')
  · intro ε C g view deep S
    exact sits_turn hr S hcell fun a t ht => .inr ⟨t, ht, fun h => h⟩
  · intro ε y hb i b t ht hi p hp
    have h1 := hb i b t (by rw [turnCap_ring hr hk J i b (hr.1 ▸ hi)]; exact ht) p hp
    rw [hE] at h1
    exact h1

/-- `P911.space_turn` with the cells. -/
theorem space_turn' (hr : IsReroot E E₀ s r) {J : JoinedDisk E₀.1 E₀.2} (h : J.Exact) (hk : 0 < E₀.1)
    {H : Frame E} (hH : H.cap = turnCap hr hk J) {y y' : LoopDisk} {ε δ m : ℝ} {K : Set (Set ℂ)} (hε : 0 < ε)
    (hδ : ∀ a b, |a - b| < δ → dist (OnePoint.some (y.label a) : ST3.Sphere) (OnePoint.some (y.label b)) < ε / 2)
    (space : SpatialNear (ε / 2) K H y) (h1 : y'.1.1 = y.1.1) (h2 : y'.2 = y.2) (hl : ∀ θ, y'.label θ = y.label (θ - m))
    (hs : |(s : ℝ) / E₀.1 - m| < δ) :
    ∃ F : Frame E₀, F.cap = J ∧ (∀ a, F.place '' dartCell F.cap (r a) = H.place '' dartCell H.cap a) ∧ SpatialNear ε K F y' ∧
      ∀ ε (C : S08.Filling) (g : DiskDart C.2 → DiskDart E.2) view deep, Sits ε H g view deep → Sits ε F (r ∘ g) view deep := by
  obtain ⟨F, hF, f0, f1, f2, f3, f4⟩ := fine_turn' hr h hk hH
  refine ⟨F, hF, f0, ⟨?_, ?_, ?_⟩, f3⟩
  · intro i b t ht p hp
    have hi : i < E₀.1 := by
      by_contra hn
      simp [ringFlag, hn] at ht
    obtain ⟨j, hj, q, hq⟩ : ∃ j < E₀.1, ∃ q : ℕ, j + s = i + E₀.1 * q := by
      refine ⟨(i + (E₀.1 - s % E₀.1)) % E₀.1, Nat.mod_lt _ hk, ?_⟩
      have h3 := Nat.mod_lt s hk
      have h4 : ((i + (E₀.1 - s % E₀.1)) % E₀.1 + s) % E₀.1 = i := by
        rw [Nat.mod_add_mod, show i + (E₀.1 - s % E₀.1) + s = i + E₀.1 * (s / E₀.1 + 1) by
          have h5 := Nat.div_add_mod s E₀.1
          rw [Nat.mul_add]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      have h5 := Nat.div_add_mod ((i + (E₀.1 - s % E₀.1)) % E₀.1 + s) E₀.1
      rw [h4] at h5
      exact ⟨_, h5.symm.trans (Nat.add_comm _ _)⟩
    have h3 := f4 (ε / 2) y space.1 j b t (by rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]; exact ht) hj p hp
    have hk' : (0:ℝ) < E₀.1 := by exact_mod_cast hk
    have h4 : (i:ℝ) / E₀.1 - m = ((j:ℝ) / E₀.1 + (s / E₀.1 - m)) + ((-(q:ℤ) : ℤ) : ℝ) := by
      have : (j:ℝ) + s = i + E₀.1 * q := by exact_mod_cast hq
      push_cast
      field_simp
      linarith
    have h5 := hδ ((j:ℝ) / E₀.1) ((j:ℝ) / E₀.1 + (s / E₀.1 - m)) (by
      rw [show (j:ℝ) / E₀.1 - ((j:ℝ) / E₀.1 + (s / E₀.1 - m)) = -(s / E₀.1 - m) by ring, abs_neg]; exact hs)
    rw [hl, h4, P482.label_perZ]
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h3 h5).trans_eq (add_halves ε))
  · exact f1 ε K (P492.spatialNear_mono (half_le_self hε.le) space).2.1
  · exact loops_turn h1 h2 (f2 ε K y (P492.spatialNear_mono (half_le_self hε.le) space).2.2)
end

/-! From the frame of a child to the frame of the parent. -/

theorem plane_disc {q : ST3.Sphere} (h : q ∈ closedDisc) : (OnePoint.some (plane q) : ST3.Sphere) = q ∧ plane q ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨w, hw, rfl⟩ := h; exact ⟨rfl, hw⟩

theorem dist_plane {q q' : ST3.Sphere} (h : q ∈ closedDisc) (h' : q' ∈ closedDisc) :
    dist q q' ≤ 4 * dist (plane q) (plane q') ∧ dist (plane q) (plane q') ≤ dist q q' := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  exact ⟨P482.dist_coe_le w w', P482.dist_le_coe (mem_closedBall_zero_iff.1 hw) (mem_closedBall_zero_iff.1 hw')⟩

/-- The estimates at the address `i :: b` from those of the child `i` at `b`. -/
theorem held_cons (hcap : S48.CapSphere) {a : List ℕ} {i : ℕ} {b : List ℕ} {m : ℕ} {k : ℕ} {x : FiniteSample k} {c c₁ : FanCaller (ST1.representative x.1.1)}
    {D : S08.Filling} {f : DiskDart D.2 → TutteSide (ST1.representative x.1.1)} (hf : Function.Injective f) {H : Frame D} {P : Piece D} {F : Frame P.filling}
    {ε : ℝ} (hc : descendCaller x c [i] = some c₁)
    (hC : Carry T (Φ.node z a) (bySize (Φ.path z a) i) m (carry T (Φ.node z a) (bySize (Φ.path z a) i) m))
    (hu : Under Φ z (a ++ [i]) ε x c₁ (f ∘ P.dart) F b)
    (hh : HeldAt Φ z (a ++ [i]) x c₁ (f ∘ P.dart) F b (carry T (Φ.node z a) (bySize (Φ.path z a) i) m))
    (hcell : ∀ α, ∀ q ∈ H.place '' dartCell H.cap (P.dart α), ∃ u ∈ F.place '' dartCell F.cap α,
      dist (plane q) (T.map (Φ.node z a) (bySize (Φ.path z a) i) (plane u)) < 1 / (16 * ((m : ℝ) + 1))) : HeldAt Φ z a x c f H (i :: b) m := by
  obtain ⟨c', h1, h2⟩ := hh
  obtain ⟨c'', h3, g, h4, -⟩ := hu
  obtain rfl := Option.some.inj (h1.symm.trans h3)
  refine ⟨c', by rw [show i :: b = [i] ++ b from rfl, P910.descend_append, hc]; exact h1, fun B hB => ?_⟩
  rw [show a ++ i :: b = a ++ [i] ++ b by simp] at hB
  obtain ⟨h5, h6⟩ := h2 B hB
  refine ⟨h5, ?_⟩
  have hin : ∀ β, f β ∈ B → ∃ α, P.dart α = β := fun β hβ => by
    obtain ⟨γ, hγ⟩ := h5 hβ
    exact ⟨g γ, hf ((h4 γ).trans hγ)⟩
  intro β β' hβ hβ' q hq q' hq'
  obtain ⟨α, rfl⟩ := hin β hβ
  obtain ⟨α', rfl⟩ := hin β' hβ'
  obtain ⟨u, hu, e1⟩ := hcell α q hq
  obtain ⟨u', hu', e2⟩ := hcell α' q' hq'
  have hd := h6 α α' hβ hβ' u hu u' hu'
  have d1 := P492.frame_dart_closed hcap F _ hu
  have d2 := P492.frame_dart_closed hcap F _ hu'
  have e3 := hC _ (plane_disc d1).2 _ (plane_disc d2).2 ((dist_plane d1 d2).2.trans_lt hd)
  have e4 := (dist_plane (P492.frame_dart_closed hcap H _ hq) (P492.frame_dart_closed hcap H _ hq')).1
  have e5 := dist_triangle4 (plane q) (T.map (Φ.node z a) (bySize (Φ.path z a) i) (plane u))
    (T.map (Φ.node z a) (bySize (Φ.path z a) i) (plane u')) (plane q')
  rw [dist_comm (plane q')] at e2
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have e6 : 4 * rad m = 1 / (16 * ((m : ℝ) + 1)) := by unfold rad; field_simp; norm_num
  have e7 : 1 / ((m : ℝ) + 1) = 16 * (1 / (16 * ((m : ℝ) + 1))) := by field_simp
  have e8 : (0 : ℝ) < 1 / (16 * ((m : ℝ) + 1)) := by positivity
  rw [e7]
  rw [e6] at e3
  linarith

#print axioms space_turn'
#print axioms held_cons
end CriticalFK.P1172
