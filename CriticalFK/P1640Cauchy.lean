import CriticalFK.P1640Cells
import CriticalFK.P1374
import CriticalFK.P1483
import CriticalFK.P1484
import CriticalFK.P1160Step
import CriticalFK.P964

/-! P1640: the primitive observations stay Cauchy in the new unit, at one sample. Sweeps and terminals: the lemmas of P1374,
P1483, P1484 for the net of limits of cells. Rings, bridges and the central ring: the same pieces are read in both units. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1640
open S08 I01 P1375 P1153 P1374

variable {Ω : Type} [MeasurableSpace Ω] {p q : PrimaryData Ω} {ω : Ω}

theorem Shift.base (S : Shift p q ω) (g : Base p ω) (hr : RequestsAt p ω) : Base q ω where
  scale := S.top
  node := S.node g.node
  ring := S.ringBalance g.ring
  life a v hv := g.life a v (by rwa [S.tree] at hv)
  len := by rw [S.perimeter]; exact g.len
  blue := by
    rw [S.perimeter]
    have h := g.blue.mul (ratio_symm S.ratio)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [S.finite, S.units one_lt_two] with j e ⟨a1, a2, _⟩
    rw [e]; field_simp
  req a i := P1153.requested (S.node g.node) (S.requests hr) a i
  free a v hv := by rw [S.tree] at hv; rw [S.perimeter]; exact g.free a v hv

theorem base_one (g : Base p ω) (K : S12.Address → Set ST1.Sphere) : Base (one p ω K) () :=
  ⟨g.scale, g.node, g.ring, g.life, g.len, g.blue, g.req, g.free⟩

/-- The same steps are selected in both units, for a cutoff which is no size of a limit jump. -/
theorem Shift.selects (S : Shift p q ω) (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {κ : ℚ} (hκ : 0 < κ) :
    ∀ᶠ j in atTop, ∀ f, jumpIndices (p.finite j ω) a (q.scale j) κ f = jumpIndices (p.finite j ω) a (p.scale j) κ f := by
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (g := G (path v)) (K := P1374.top v) (fun η hη => finite_big _ _ hη) hκ'
    fun τ _ => (g.free a v hv κ hκ τ).1
  have H := hS _ le_rfl
  filter_upwards [base_ev g hv (show 0 < ε₀ / 4 by positivity), S.gap hκ' (show 0 < ε₀ / 2 by positivity), S.units one_lt_two]
    with j ⟨R, M⟩ h1 ⟨a1, a2, _⟩ f
  refine P873.jumpIndices_congr (P := p.scale j) (P' := q.scale j) (κ := κ) (κ' := κ) (fun e he => (h1 _ ?_).2) f
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  have h2 := size_gap M (η := ε₀ / 2) (κ := κ) (fun τ hτ => by linarith [H.gap τ hτ]) hi
  have hp : 0 < p.scale j := by linarith
  calc _ ≤ |(stepSize e.step : ℝ) / p.scale j - κ| * p.scale j := by gcongr
    _ = _ := by rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne']

/-- Requests which read no clock. -/
def Unclocked : MosaicRequest → Prop
  | .bridge _ _ | .face _ _ | .chunk _ _ _ _ | .central _ _ => True
  | _ => False

/-- The cutoff which a request uses. -/
def Selects (x : PalmSample) (P P' : ℝ) : MosaicRequest → Prop
  | .bridge n κ => mosaicJumpIndices x n P κ false = mosaicJumpIndices x n P' κ false
  | .face n κ | .chunk n κ _ _ => mosaicJumpIndices x n P κ true = mosaicJumpIndices x n P' κ true
  | _ => True

theorem time_marks (m : MosaicMarks) (l : List ℕ) (t : MosaicTime) : mosaicTime (m.1, l) t = mosaicTime m t := by cases t <;> rfl

theorem interior_marks (m : MosaicMarks) (l : List ℕ) (t : MosaicTime) : t.Interior (m.1, l) ↔ t.Interior m := by
  cases t <;> simp only [MosaicTime.Interior, time_marks]

/-- **The same piece in both units**, with the request on its own. -/
theorem piece_same {x : PalmSample} {P P' : ℝ} {r : MosaicRequest} (hr : Unclocked r) (h : Selects x P P' r) (all : MosaicRequests)
    (m : MosaicMarks) (i : ℕ) : readMosaicPiece x P all m i r = readMosaicPiece x P' [r] (m.1, [m.2[i]?.getD 0]) 0 r := by
  have hj : ∀ (n : S12.Address) (κ : ℚ) (f : Bool), mosaicJumpIndices x n P κ f = mosaicJumpIndices x n P' κ f →
      mosaicJump x n P κ f = mosaicJump x n P' κ f := fun n κ f h => by funext k; unfold mosaicJump; rw [h]
  cases r with
  | bridge n κ => simp only [readMosaicPiece, MosaicRequest.address, hj n κ false h, List.getElem?_cons_zero, Option.getD_some]
  | face n κ => simp only [readMosaicPiece, MosaicRequest.address, hj n κ true h, List.getElem?_cons_zero, Option.getD_some]
  | chunk n κ t u => simp only [readMosaicPiece, MosaicRequest.address, hj n κ true h, List.getElem?_cons_zero, Option.getD_some, time_marks]
  | central t u => simp only [readMosaicPiece, MosaicRequest.address, time_marks]
  | _ => exact absurd hr id

theorem valid_same {x : PalmSample} {P P' : ℝ} (hP : 0 < P') {all : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest}
    (hr : Unclocked r) (h : (readMosaicPiece x P all m i r).Valid P all m) (l : List ℕ) :
    (readMosaicPiece x P all m i r).Valid P' [r] (m.1, l) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  refine ⟨hP, h1, h2, ?_⟩
  rw [P562.readMosaicPiece_request] at h3 ⊢
  cases r with
  | bridge n κ | face n κ => exact h3
  | chunk n κ t u | central t u => simpa only [interior_marks, time_marks] using h3
  | _ => exact absurd hr id

/-- **Requests without clock at one sample.** -/
theorem Shift.unclocked (S : Shift p q ω) (g : Base p ω) (gq : Base q ω) {m : MosaicMarks} (hc : ∀ l, CauchyAt p ω (m.1, l)) {h i : ℕ}
    (hv : P1179.EventuallyValid (one q ω (q.limit ω).cell) h m) {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : Unclocked r) :
    P1179.CellCauchy (one q ω (q.limit ω).cell) h m i := by
  have hV : ∀ᶠ j in atTop, (readMosaicPiece (q.finite j ω) (q.scale j) (mosaicRequests h) m i r).Valid (q.scale j) (mosaicRequests h) m :=
    P1311.Legal.at (p := one q ω (q.limit ω).cell) (ω := ()) (m := m) hv hi
  have pos : ∀ {n κ f}, 0 < κ → (∀ᶠ j in atTop, ∃ c, mosaicCaller (q.finite j ω) n = some c) →
      ∀ᶠ j in atTop, mosaicJumpIndices (p.finite j ω) n (q.scale j) κ f = mosaicJumpIndices (p.finite j ω) n (p.scale j) κ f := by
    intro n κ f hκ hn
    obtain ⟨a, v, ha, hf⟩ := follow gq n hn
    rw [S.tree] at ha
    filter_upwards [S.selects g ha hκ, hf, S.finite] with j h1 h2 h3
    rw [h3] at h2
    rw [jumps_same h2, jumps_same h2, h1]
  have hsel : ∀ᶠ j in atTop, Selects (p.finite j ω) (q.scale j) (p.scale j) r := by
    obtain ⟨j₀, h0⟩ := hV.exists
    have h1 := h0.2.2.2
    rw [P562.readMosaicPiece_request] at h1
    have hcall := hV.mono fun j hj => P964.piece_caller hj.2.1
    cases r with
    | bridge n κ => exact pos h1.1 hcall
    | face n κ => exact pos h1.1 hcall
    | chunk n κ t u => exact pos h1.1 hcall
    | central t u => exact .of_forall fun j => trivial
    | _ => exact absurd hr id
  set l := [m.2[i]?.getD 0]
  have hV' : P1179.EventuallyValid (one p ω (p.limit ω).cell) (single r) (m.1, l) := by
    have h : ∀ᶠ j in atTop, ∀ y ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) (single r) (m.1, l),
        y.Valid (p.scale j) (mosaicRequests (single r)) (m.1, l) := by
      filter_upwards [hV, hsel, S.finite, S.units one_lt_two] with j h1 h2 h3 ⟨a1, _⟩ y hy
      rw [single_pieces, List.mem_singleton] at hy
      rw [h3] at h1
      rw [hy, single_requests, ← piece_same hr h2 (mosaicRequests h) m i]
      exact valid_same (by linarith) hr h1 l
    exact h
  have h1 : SetCauchy (P1179.observationCell (one p ω (p.limit ω).cell) (single r) (m.1, l) 0) :=
    (cellCauchy_iff _ _ _ _).1 (hc l _ 0 hV' (by rw [single_requests]; exact one_pos))
  have e : ∀ᶠ j in atTop, P1179.observationCell (one q ω (q.limit ω).cell) h m i j =
      P1179.observationCell (one p ω (p.limit ω).cell) (single r) (m.1, l) 0 j := by
    filter_upwards [hsel, S.stage] with j h2 h3
    have e1 : P1179.observationCell (one q ω (q.limit ω).cell) h m i j =
        q.placement ω j '' (readMosaicPiece (q.finite j ω) (q.scale j) (mosaicRequests h) m i r).cell := by
      unfold P1179.observationCell; rw [P1179.pieces_get hi]; rfl
    have e2 : P1179.observationCell (one p ω (p.limit ω).cell) (single r) (m.1, l) 0 j =
        p.placement ω j '' (readMosaicPiece (p.finite j ω) (p.scale j) [r] (m.1, l) 0 r).cell := by
      unfold P1179.observationCell; rw [P1179.pieces_get (single_get r), single_requests]; rfl
    rw [e1, e2, ← piece_same hr h2 (mosaicRequests h) m i]
    exact stage_elim h3 rfl
  refine (cellCauchy_iff _ _ _ _).2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := h1 ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 e
  refine ⟨max N N₀, fun j hj k hk => ?_⟩
  rw [hN₀ j (le_of_max_le_right hj), hN₀ k (le_of_max_le_right hk)]
  exact hN j (le_of_max_le_left hj) k (le_of_max_le_left hk)

end CriticalFK.P1640
