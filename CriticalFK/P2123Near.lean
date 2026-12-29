import CriticalFK.P2123Limit

/-! P2123: the state at the birth of a caller, for one sample. A fresh child sees its whole rim. The child of a bridge which
keeps old slots sees one arc of the old rim, close to the arc which the limit data before the jump give. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2123
open I01 S08 F14 P564 P1192

variable {x : PalmSample} {P : ℝ}

def freshFrame (b : S12.Address) (r : ℝ) (pos : Bool) : EntryFrame := ⟨true, true, pos, (none, 0), r, b, 0, 1, 0, 1⟩

theorem freshFrame_arc (b : S12.Address) (r : ℝ) (pos : Bool) : (freshFrame b r pos).Arc := by
  simp [EntryFrame.Arc, EntryFrame.stop, freshFrame]

theorem fresh_rim {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} {pos : Bool} :
    (freshCaller x.2.1 D pos).originalRim.length = D.filling.1 := by
  simp only [freshCaller, List.length_rotate]; exact P656.boundary_length _

theorem fresh_near {b : S12.Address} {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} {pos : Bool}
    (hb : mosaicCaller x b = some (freshCaller x.2.1 D pos)) {r ε : ℝ} (hε : 0 < ε) (h0 : 0 < D.filling.1) (h : |(D.filling.1 : ℝ) / P - r| < ε) (m : MosaicMarks) :
    ∃ v, birthPoint b x P m = some v ∧ PointNear ε P x v (freshFrame b r pos) := by
  let d := freshCaller x.2.1 D pos
  have h3 : D.boundary.Nodup := P656.boundary_nodup _ (P964.clear_mosaic b hb).inj
  have hrim : d.originalRim = D.boundary.rotate d.sourceIndex := rfl
  have hlen : (D.boundary.rotate d.sourceIndex).length = D.filling.1 := by
    rw [List.length_rotate, P656.boundary_length]
  have hnd : (D.boundary.rotate d.sourceIndex).Nodup := List.nodup_rotate.mpr h3
  have h0' : (D.filling.1 : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  refine ⟨(d,D.boundary.rotate d.sourceIndex),by simp [birthPoint, hb, d, freshCaller],rfl,rfl,?_,
    ⟨d,hb,rfl,rfl,rfl⟩,0,D.filling.1,0,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hlen, freshFrame] using h
  · simp only [hrim, hlen]; omega
  · simp only [hlen]; omega
  · intro i b _ hb
    dsimp only at hb
    have hi := (List.getElem?_eq_some_iff.mp hb).1
    have : b ∈ D.boundary := List.mem_rotate.mp (List.mem_of_getElem? hb)
    exact ⟨fun _ => ⟨Nat.zero_le _,by omega⟩,fun _ => this⟩
  · intro i b _ hb
    dsimp only at hb
    rw [Nat.zero_add] at hb
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hb
    simp only [hrim, Nat.zero_add]
    exact hnd.idxOf_getElem _ hi
  · simpa [freshFrame] using hε
  · simpa [hrim, hlen, freshFrame, h0'] using hε
  · simpa [freshFrame] using hε
  · simpa [hrim, hlen, freshFrame, h0'] using hε

/-! ### The child of a bridge -/

/-- The place of the child over P in the limit. -/
def place (g : EntryFrame) (r : ℝ) (σ : Side) : ℝ := if σ = .left then 0 else g.size - r

/-- Limit data of the child of a bridge which keeps old slots. -/
def kidFrame (g : EntryFrame) (r : ℝ) (σ : Side) : EntryFrame :=
  ⟨true, false, false, (none, 0), r, g.pool, kLo g.lo g.start g.slope g.size (place g r σ),
    kHi g.lo g.hi g.start g.slope g.size r (place g r σ), kStart g.start g.size r (place g r σ), kSlope g.slope g.size r⟩

theorem kid_arc {g : EntryFrame} (hg : g.Arc) (hS : 0 < g.size) {r : ℝ} (hr : 0 < r) {σ : Side}
    (h : (kidFrame g r σ).lo < (kidFrame g r σ).hi) : (kidFrame g r σ).Arc := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
  have hw : 0 < g.slope * g.size := mul_pos g5 hS
  set o := place g r σ
  have e1 : (kidFrame g r σ).stop = (min (g.start * g.size + (g.hi - g.lo) * (g.slope * g.size)) (o + r) - o) / r := by
    simp only [EntryFrame.stop, kidFrame, kStart, kSlope, kHi, kLo]
    field_simp
    ring
  refine ⟨add_nonneg g1 (div_nonneg (sub_nonneg.2 (le_max_left _ _)) hw.le), h, ?_, div_nonneg (sub_nonneg.2 (le_max_right _ _)) hr.le,
    div_pos hw hr, ?_⟩
  · refine le_trans (?_ : _ ≤ g.hi) g3
    simp only [kidFrame, kHi]
    rw [← le_sub_iff_add_le', div_le_iff₀ hw]
    linarith [min_le_left (g.start * g.size + (g.hi - g.lo) * (g.slope * g.size)) (o + r)]
  · rw [e1, div_le_one hr]
    linarith [min_le_right (g.start * g.size + (g.hi - g.lo) * (g.slope * g.size)) (o + r)]

/-- The caller which keeps old slots. -/
def heir {n : ℕ+} {M : ST1.Decorated n} (d : FanCaller M) (D : EmbeddedDisk M) : FanCaller M :=
  ⟨D, d.poolKey, d.originalRim, d.eligible.filter (· ∈ D.boundary), 0, false, false⟩

theorem kid_near {g : EntryFrame} (hg : g.Arc) (hS : 0 < g.size) {r : ℝ} (hr : 0 < r) (σ : Side) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x : PalmSample) (P : ℝ), 0 < P → 1 / P < δ → ∀ (d : FanCaller (ST1.representative x.2.1.1.1)) (z : PeelState _) (e : PeelEvent _) (j : ℕ),
      IsPeelEvent x.2.1 z e → e.step = .bridge σ j → d.eligible.filter (· ∈ e.child.boundary) ≠ [] → |(j : ℝ) / P - r| < δ →
      PointNear δ P x (d, pointed z) g →
      PointNear ε P x (heir d e.child, e.child.boundary) (kidFrame g r σ) ∧ |(d.originalRim.length : ℝ) / P - g.slope * g.size| < ε ∧
      (∃ lo n st, Strip e.child.boundary d.originalRim {a | a ∈ (heir d e.child).eligible} lo n st ∧
        |(n : ℝ) / d.originalRim.length - ((kidFrame g r σ).hi - (kidFrame g r σ).lo)| < ε) ∧
      ((kidFrame g r σ).lo = g.lo ∨ ∃ q, Cut d.originalRim e.child.boundary q ∧ |(q : ℝ) / d.originalRim.length - (kidFrame g r σ).lo| < ε) ∧
      ((kidFrame g r σ).hi = g.hi ∨ ∃ q, Cut d.originalRim e.child.boundary q ∧ |(q : ℝ) / d.originalRim.length - (kidFrame g r σ).hi| < ε) := by
  have hw : 0 < g.slope * g.size := mul_pos hg.2.2.2.2.1 hS
  set o := place g r σ with ho
  obtain ⟨δ, hδ, hall⟩ := kid_close (l := g.lo) (h := g.hi) (a := g.start) (o := o) hw hr (half_pos hε)
  refine ⟨min (δ / 2) (ε / 2), lt_min (half_pos hδ) (half_pos hε), fun x P hP hP1 d z e j he hs hne hj hn => ?_⟩
  have d1 : min (δ / 2) (ε / 2) ≤ δ / 2 := min_le_left _ _
  have d2 : min (δ / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
  obtain ⟨-, -, n1, n2, lo, n, st, m1, m2, m3, m4, m5, m6, m7, m8⟩ := hn
  dsimp only at n1 n2 m1 m2 m3 m4 m5 m6 m7 m8
  have hL := pointed_nodup he.1
  have hp := kid_part he hs
  have S : Strip (pointed z) d.originalRim {a | a ∈ d.eligible} lo n st := ⟨m1, m2, m3, m4⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
  have hmem : ∃ a ∈ e.child.boundary, a ∈ {a | a ∈ d.eligible} := ⟨a, by simpa using a2, a1⟩
  obtain ⟨hmain, S'⟩ := strip_kid S hp hmem
  set off := offset σ (pointed z).length j with hoff
  have p0 := hp.pos
  have p1 := hp.le
  have hset : {a | a ∈ d.eligible} ∩ {a | a ∈ e.child.boundary} = {a | a ∈ (heir d e.child).eligible} := by
    ext a; simp [heir]
  rw [hset] at S'
  set R := d.originalRim.length with hRdef
  set Λ := (pointed z).length with hΛ
  have hn0 : 0 < n := by omega
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hΛ0 : (0 : ℝ) < Λ := by exact_mod_cast (by omega : 0 < Λ)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hopos : |(off : ℝ) / P - o| < δ := by
    rw [hoff, ho, offset, place]
    cases σ with
    | left =>
      simp only [ite_true, Nat.cast_one, sub_zero]
      rw [abs_of_pos (by positivity)]; linarith
    | right =>
      have hle : j ≤ Λ := by omega
      simp only [reduceCtorEq, ite_false]
      rw [Nat.cast_sub hle]
      have : ((Λ : ℝ) - j) / P - (g.size - r) = ((Λ : ℝ) / P - g.size) - ((j : ℝ) / P - r) := by ring
      rw [this]
      refine (abs_sub _ _).trans_lt ?_
      linarith
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hall (lo / R) ((lo + n : ℕ) / R) (st / Λ) (R / Λ) (Λ / P) (j / P) (off / P)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hopos
  have e1 : (R : ℝ) / Λ * (Λ / P) = R / P := by field_simp
  have e2 : (st : ℝ) / Λ * (Λ / P) = st / P := by field_simp
  have e3 : (((lo + n : ℕ) : ℝ) / R - lo / R) * (R / P) = n / P := by push_cast; field_simp; ring
  rw [e2] at b6 b7
  rw [e1] at b5 b7
  rw [e3] at b7
  have q1 : max ((st : ℝ) / P) (off / P) = ((max st off : ℕ) : ℝ) / P := by rw [Nat.cast_max, max_div_div_right hP.le]
  have q2 : min ((st : ℝ) / P + n / P) (off / P + j / P) = ((min (st + n) (off + j) : ℕ) : ℝ) / P := by
    rw [← add_div, ← add_div, min_div_div_right hP.le]; push_cast; rfl
  have f1 : kLo (lo / R) (st / Λ) (R / Λ) (Λ / P) (off / P) = ((lo + (max st off - st) : ℕ) : ℝ) / R := by
    rw [kLo, e1, e2, q1, Nat.cast_add, Nat.cast_sub (le_max_left _ _)]
    field_simp
  have f2 : kHi (lo / R) ((lo + n : ℕ) / R) (st / Λ) (R / Λ) (Λ / P) (j / P) (off / P) = ((lo + (min (st + n) (off + j) - st) : ℕ) : ℝ) / R := by
    rw [kHi, e1, e2, e3, q2, Nat.cast_add, Nat.cast_sub (by omega)]
    field_simp
  have f3 : kStart (st / Λ) (Λ / P) (j / P) (off / P) = ((max st off - off : ℕ) : ℝ) / j := by
    rw [kStart, e2, q1, Nat.cast_sub (le_max_right _ _)]
    field_simp
  have f4 : kSlope (R / Λ) (Λ / P) (j / P) = (R : ℝ) / j := by
    rw [kSlope, e1]; field_simp
  rw [f1] at b1
  rw [f2] at b2
  rw [f3] at b3
  rw [f4] at b4
  have hlen : e.child.boundary.length = j := hp.len
  have hsum : lo + (max st off - st) + (min (st + n) (off + j) - max st off) = lo + (min (st + n) (off + j) - st) := by omega
  refine ⟨⟨rfl, rfl, ?_, n2, _, _, _, S'.rim_le, S'.len_le, S'.mem, S'.idx, ?_, ?_, ?_, ?_⟩, by linarith, ⟨_, _, _, S', ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [hlen]; exact hj.trans_le (d2.trans (by linarith))
  · exact b1.trans (by linarith)
  · rw [hsum]; exact b2.trans (by linarith)
  · dsimp only
    rw [hlen]; exact b3.trans (by linarith)
  · dsimp only
    rw [hlen]; exact b4.trans (by linarith)
  · have : ((min (st + n) (off + j) - max st off : ℕ) : ℝ) / R = ((lo + (min (st + n) (off + j) - st) : ℕ) : ℝ) / R - ((lo + (max st off - st) : ℕ) : ℝ) / R := by
      rw [← hsum]; push_cast; ring
    rw [this]
    have : ∀ u v u' v' : ℝ, |u - u'| < ε / 2 → |v - v'| < ε / 2 → |u - v - (u' - v')| < ε := fun u v u' v' h1 h2 => by
      rw [show u - v - (u' - v') = (u - u') - (v - v') by ring]
      exact (abs_sub _ _).trans_lt (by linarith)
    exact this _ _ _ _ b2 b1
  · by_cases hq : g.start * g.size < o
    · right
      have k1 : st < off := by
        have := b6 hq
        rw [div_lt_div_iff_of_pos_right hP] at this
        exact_mod_cast this
      refine ⟨lo + (max st off - st), ?_, b1.trans (by linarith)⟩
      have : max st off = off := by omega
      rw [this]
      exact cut_at S hp hL k1 (by omega) (by omega)
    · left
      simp only [kidFrame, kLo]
      rw [max_eq_left (not_lt.1 hq)]; simp
  · by_cases hq : o + r < g.start * g.size + (g.hi - g.lo) * (g.slope * g.size)
    · right
      have k1 : off + j < st + n := by
        have := b7 hq
        rw [← add_div, ← add_div, div_lt_div_iff_of_pos_right hP] at this
        exact_mod_cast this
      refine ⟨lo + (min (st + n) (off + j) - st), ?_, b2.trans (by linarith)⟩
      have : min (st + n) (off + j) = off + j := by omega
      rw [this]
      exact cut_at S hp hL (by omega) k1 (by omega)
    · left
      simp only [kidFrame, kHi]
      rw [min_eq_left (not_lt.1 hq), add_sub_cancel_left, mul_div_cancel_right₀ _ hw.ne']; ring

/-- A label which is far from every change of the list is far from a cut. -/
theorem far_cut {n : ℕ+} {M : ST1.Decorated n} {δ : ℝ} {d : FanCaller M} {t q : ℕ} (h : Far δ d t) (hf : d.fresh = false)
    (hc : Cut d.originalRim d.disk.boundary q) : δ < |(q : ℝ) - d.originalRim.idxOf t| + 1 := by
  obtain ⟨u, v, u1, v1, u2, v2, huv⟩ := hc
  by_contra hcon
  have hcon := not_lt.1 hcon
  refine huv ((h.2.2 hf u u1 ?_).trans (h.2.2 hf v v1 ?_).symm)
  · have : (d.originalRim.idxOf u : ℝ) = q - 1 := by rw [← u2]; push_cast; ring
    rw [this]
    refine le_trans ?_ hcon
    rw [show (q : ℝ) - 1 - d.originalRim.idxOf t = ((q : ℝ) - d.originalRim.idxOf t) - 1 by ring]
    exact (abs_sub _ _).trans (by simp)
  · rw [v2]; linarith

/-- A wide window of old slots makes the list long. -/
theorem wide_count {x : PalmSample} {δ : ℝ} (hδ : 0 ≤ δ) {d : FanCaller (ST1.representative x.2.1.1.1)} (hc : P964.Clear x.2.1 d) {lo n st : ℕ}
    (S : Strip d.disk.boundary d.originalRim {a | a ∈ d.eligible} lo n st) (hF : Fat δ d) (hf : d.fresh = false) (h2 : 2 ≤ δ) : δ ≤ n + 2 := by
  obtain ⟨t, ht, W⟩ := hF hf
  set C := d.disk.boundary with hC
  have hnd : C.Nodup := P656.boundary_nodup _ hc.inj
  have hpl := List.idxOf_lt_length_of_mem ht
  set i := C.idxOf t with hi
  let k := ⌊δ⌋₊
  have k1 : (k : ℝ) ≤ δ := Nat.floor_le hδ
  have k2 : δ < k + 1 := Nat.lt_floor_add_one δ
  have k3 : k ≤ i := by have := k1.trans W.lo; exact_mod_cast this
  have k0 : 2 ≤ k := Nat.le_floor (by exact_mod_cast h2)
  have key : ∀ i', 0 < i' → i' ≤ i → i ≤ i' + k → st ≤ i' ∧ i' < st + n := by
    intro i' h0 h1 h3
    have hlt : i' < C.length := by omega
    have hget : C[i']? = some C[i'] := List.getElem?_eq_getElem hlt
    refine (S.mem i' _ h0 hget).1 ((hc.el _).2 ⟨(W.near _ (List.getElem_mem hlt) ?_).1, List.getElem_mem hlt⟩)
    rw [hnd.idxOf_getElem _ hlt]
    have q1 : (i' : ℝ) ≤ i := by exact_mod_cast h1
    have q2 : (i : ℝ) ≤ i' + k := by exact_mod_cast h3
    rw [abs_le]; constructor <;> linarith
  have a1 := key i (by omega) le_rfl (by omega)
  have a2 := key (i - k + 1) (by omega) (by omega) (by omega)
  have : k ≤ n := by omega
  have : (k : ℝ) ≤ n := by exact_mod_cast this
  linarith

end CriticalFK.P2123
#print axioms CriticalFK.P2123.fresh_near
#print axioms CriticalFK.P2123.kid_arc
#print axioms CriticalFK.P2123.kid_near
#print axioms CriticalFK.P2123.far_cut
#print axioms CriticalFK.P2123.wide_count
