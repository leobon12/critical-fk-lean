import CriticalFK.P911Node
import CriticalFK.P911Base
import CriticalFK.P492NearMono
import CriticalFK.P491TreeChart

/-! P911: what a frame of the filling of ONE caller has to satisfy for the whole tree of callers below it. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace CriticalFK.P911
open S48 I01 S03

section
variable {D : S08.Filling}

/-- The part of the flag `t` in the closed disc is small. -/
def Small (ε : ℝ) (F : Frame D) (t : ST1.Flag (ST4.size F.cap.index)) : Prop :=
  ∀ p p', F.place (spot F.cap t p) ∈ closedDisc → F.place (spot F.cap t p') ∈ closedDisc →
    dist (F.place (spot F.cap t p)) (F.place (spot F.cap t p')) < ε

/-- The disk `C` sits in `D` near the cell with the chart `view`; if it is a proper piece (`deep`), then the triangles at its rim are small. -/
structure Sits (ε : ℝ) {C : S08.Filling} (F : Frame D) (g : DiskDart C.2 → DiskDart D.2) (view : ℂ → ℂ) (deep : Prop) : Prop where
  emb : P491.DiskEmbedding C D g
  near : ∀ β, ∀ q ∈ F.place '' dartCell F.cap (g β), ∃ v ∈ closedBall (0:ℂ) 1, dist q (OnePoint.some (view v)) < ε
  top : ¬ deep → ∀ β, P490.Slot C.2 β → P490.Slot D.2 (g β)
  rim : deep → ∀ β, P490.Slot C.2 β → ∀ t, AtBase F.cap (g β) t → Small ε F t

theorem Sits.mono {ε δ : ℝ} (h : ε ≤ δ) {C : S08.Filling} {F : Frame D} {g : DiskDart C.2 → DiskDart D.2} {view deep}
    (H : Sits ε F g view deep) : Sits δ F g view deep :=
  ⟨H.emb, fun β q hq => (H.near β q hq).imp fun _ hv => ⟨hv.1, hv.2.trans_le h⟩, H.top,
    fun hd β hβ t ht p p' hp hp' => (H.rim hd β hβ t ht p p' hp hp').trans_le h⟩
end

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The cells which lie `e` generations below `a`, in the chart of `a`. -/
def below (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (e : ℕ) : Set (Set ℂ) :=
  {K | ∃ b : List ℕ, b.length = e ∧ K = Φ.viewFrom z a b '' closedBall 0 1}

theorem below_nil (Φ : FanSpace T Z) (z : Z) (e : ℕ) : below Φ z [] e = Φ.cells e z := rfl

/-- The callers below `c` (with small labels, down to `e` generations) are near in the frame `F`. -/
def Under (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (ε : ℝ) {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) {D : S08.Filling} (φ : DiskDart D.2 → TutteSide (ST1.representative x.1.1))
    (F : Frame D) (b : List ℕ) : Prop :=
  ∃ c', descendCaller x c b = some c' ∧ ∃ g : DiskDart c'.disk.filling.2 → DiskDart D.2,
    (∀ β, φ (g β) = c'.disk.dart β) ∧ Sits ε F g (Φ.viewFrom z a b) (b ≠ [])

/-- A frame is fine for a caller at the address `a`, `e` generations deep. -/
structure Fine (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (e : ℕ) (ε : ℝ) {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) {D : S08.Filling} (φ : DiskDart D.2 → TutteSide (ST1.representative x.1.1))
    (F : Frame D) (y : LoopDisk) : Prop where
  space : SpatialNear ε (below Φ z a e) F y
  sits : ∀ b : List ℕ, b.length ≤ e → (∀ i ∈ b, (i:ℝ) < 1 / ε) → Under Φ z a ε x c φ F b

variable {Φ : FanSpace T Z} {z : Z}

theorem Fine.mono {a e} {ε δ : ℝ} (h0 : 0 < ε) (h : ε ≤ δ) {k : ℕ} {x : FiniteSample k}
    {c : FanCaller (ST1.representative x.1.1)} {D : S08.Filling} {φ : DiskDart D.2 → TutteSide (ST1.representative x.1.1)}
    {F : Frame D} {y : LoopDisk} (H : Fine Φ z a e ε x c φ F y) : Fine Φ z a e δ x c φ F y :=
  ⟨P492.spatialNear_mono h H.space, fun b hb hl => by
    obtain ⟨c', h1, g, h2, h3⟩ := H.sits b hb fun i hi => (hl i hi).trans_le (one_div_le_one_div_of_le h0 h)
    exact ⟨c', h1, g, h2, h3.mono h⟩⟩

theorem insideOne_sub {ε : ℝ} {K K' : Set (Set ℂ)} (h : K ⊆ K') {S : Set ST3.Sphere} : InsideOne ε K S → InsideOne ε K' S :=
  fun ⟨C, hC, h1⟩ => ⟨C, h hC, h1⟩

theorem spatialNear_sub {D : S08.Filling} {F : Frame D} {y : LoopDisk} {ε : ℝ} {K K' : Set (Set ℂ)} (h : K ⊆ K')
    (H : SpatialNear ε K F y) : SpatialNear ε K' F y := by
  obtain ⟨h1, h2, A, B, e, h3, h4, h5, h6⟩ := H
  exact ⟨h1, fun t => (h2 t).imp_right (insideOne_sub h), A, B, e, h3, h4,
    fun i hi hi' => (h5 i hi hi').imp_right (insideOne_sub h), fun j hj => (h6 j hj).imp_right (insideOne_sub h)⟩

section
variable (hR : P658.Regular Φ z)
include hR

theorem rank_piece (a : List ℕ) (i : ℕ) : (T.piece (Φ.node z a) (bySize (Φ.path z a) i)).isSome :=
  (hR.1 a).2.2.2.2.2.2.2.2.1 _ ((hR.2.2.2.2.2 a).2.1 i)

theorem rank_closed (a : List ℕ) (i : ℕ) :
    MapsTo (T.map (Φ.node z a) (bySize (Φ.path z a) i)) (closedBall 0 1) (closedBall 0 1) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (rank_piece hR a i)
  have h := ((hR.1 a).2.2.2.2.2.2.2.2.2.1 _ c hc).2.1
  have he : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ (by norm_num)
  simpa only [he] using h.closure_of_continuousOn (by rw [he]; exact P492.continuousOn_ext _)

theorem view_good (b : List ℕ) : ∀ a, ContinuousOn (Φ.viewFrom z a b) (closedBall 0 1) ∧
    MapsTo (Φ.viewFrom z a b) (closedBall 0 1) (closedBall 0 1) := by
  induction b with
  | nil => exact fun a => ⟨continuousOn_id, mapsTo_id _⟩
  | cons i b ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (a ++ [i])
    exact ⟨(P492.continuousOn_ext _).comp h1 h2, (rank_closed hR a i).comp h2⟩

theorem view_compact (a b : List ℕ) : IsCompact (Φ.viewFrom z a b '' closedBall 0 1) :=
  (isCompact_closedBall _ _).image_of_continuousOn (view_good hR b a).1
end

/-- The families of unresolved sets of the pieces. -/
def kidCells (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (e j : ℕ) : Set (Set ℂ) :=
  {K | ∃ i, bySize (Φ.path z a) i = j ∧ K ∈ below Φ z (a ++ [i]) e}

theorem lift_kidCells (a : List ℕ) (e : ℕ) :
    liftFamily T (Φ.node z a) (kidCells Φ z a e) ⊆ below Φ z a (e + 1) := by
  rintro K ⟨n, -, K', ⟨i, rfl, b, hb, rfl⟩, rfl⟩
  exact ⟨i :: b, by simp [hb], by rw [← image_comp]; rfl⟩

theorem finite_addresses (e : ℕ) (r : ℝ) : {b : List ℕ | b.length ≤ e ∧ ∀ i ∈ b, (i:ℝ) < r}.Finite := by
  have hf : {i : ℕ | (i:ℝ) < r}.Finite := (finite_lt_nat ⌈r⌉₊).subset fun i hi => by
    exact_mod_cast (show (i:ℝ) < r from hi).trans_le (Nat.le_ceil r)
  induction e with
  | zero => exact (finite_singleton []).subset fun b hb => List.length_eq_zero_iff.1 (Nat.le_zero.1 hb.1)
  | succ e ih =>
    refine ((finite_singleton []).union (hf.image2 List.cons ih)).subset ?_
    rintro (_ | ⟨i, b⟩) ⟨h1, h2⟩
    · exact .inl rfl
    · exact .inr ⟨i, h2 i (by simp), b, ⟨by simpa using h1, fun j hj => h2 j (by simp [hj])⟩, rfl⟩

#print axioms view_compact
#print axioms finite_addresses
end CriticalFK.P911
