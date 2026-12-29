import CriticalFK.P2286Rims
import CriticalFK.P2113Rigid
import CriticalFK.P2115Ctx

/-! P2286: **the class of numbers of a caller** (`cls`): pairs of readings of the two sequences with one name (`P2113.Both`) whose limits, in units of the scales, are proportional with ONE factor λ > 0. If all marked places are such
pairs (`Even`), these numbers are a class as in `Nums`: a difference is one constant in both sequences, or grows like the scale (`P2113.Duo.dich`), and then its sign is the sign of its limit, the same in both. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2286
open I01 S08 P965 P873 P1649 P1995 P2069
open P2113 (Both Rings Rises Agree Name Twin run)
open P2115 (Settles World Cross)

variable {D : P2115.Duo} {lam : ℝ}

/-- The runs of the two sequences. -/
abbrev Runs (D : P2115.Duo) : Prop := P2113.Duo (D.A false).p ((D.A false).ω, (D.A false).m) (D.A false).h (D.A true).p ((D.A true).ω, (D.A true).m) (D.A true).h

/-- Two sequences of numbers have proportional limits. -/
def Prop2 (D : P2115.Duo) (lam : ℝ) (w w' : ℕ → ℤ) : Prop :=
  ∃ c : ℝ, Tendsto (fun j => (w j : ℝ) / (D.A false).p.scale j) (D.U : Filter ℕ) (𝓝 c) ∧ Tendsto (fun j => (w' j : ℝ) / (D.A true).p.scale j) (D.U : Filter ℕ) (𝓝 (lam * c))

/-- **Marked places have proportional limits.** -/
def Even (D : P2115.Duo) (lam : ℝ) : Prop := ∀ (q : Spot) (l : Loc) (i k : ℕ) (w w' : ℕ → ℤ), (∀ᶠ j in (D.U : Filter ℕ), Reads ((D.A false).stage j) q (D.nm false i k) l (w j)) →
  (∀ᶠ j in (D.U : Filter ℕ), Reads ((D.A true).stage j) q (D.nm true i k) l (w' j)) → Prop2 D lam w w'

/-- **The numbers of the caller n.** -/
def cls (D : P2115.Duo) (lam : ℝ) (n : D.world.ι → S12.Address) : Set (D.world.ι → ℤ) := {y | ∃ w w' : ℕ → ℤ,
  Both (run (D.A false).p ((D.A false).ω, (D.A false).m) (D.A false).h) (run (D.A true).p ((D.A true).ω, (D.A true).m) (D.A true).h)
    (Rings (D.A false).p ((D.A false).ω, (D.A false).m) (D.A false).h (D.A true).p ((D.A true).ω, (D.A true).m) (D.A true).h) (n (false, 0)) (n (true, 0)) w w' ∧ Prop2 D lam w w' ∧
    ∀ᶠ j in (D.U : Filter ℕ), y (false, j) = w j ∧ y (true, j) = w' j}

theorem Prop2.sub {w w' v v' : ℕ → ℤ} (h : Prop2 D lam w w') (h' : Prop2 D lam v v') : Prop2 D lam (fun j => w j - v j) fun j => w' j - v' j := by
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨d, h3, h4⟩ := h'
  refine ⟨c - d, (h1.sub h3).congr fun j => by push_cast; ring, ?_⟩
  have := (h2.sub h4).congr fun j => show _ = ((w' j - v' j : ℤ) : ℝ) / (D.A true).p.scale j by push_cast; ring
  rwa [← mul_sub] at this

/-- The sign of a number which grows like the scale is the sign of its limit. -/
theorem rises_pos {P : ℕ → ℝ} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) (hP : Tendsto P atTop atTop) {w : ℕ → ℤ} (h : Rises P w) {c : ℝ} (hc : Tendsto (fun j => (w j : ℝ) / P j) (U : Filter ℕ) (𝓝 c)) : 0 < c := by
  obtain ⟨δ, h1, h2⟩ := h
  refine h1.trans_le (ge_of_tendsto hc (hU ?_))
  filter_upwards [h2, hP.eventually_gt_atTop 0] with j a b using (le_div_iff₀ b).2 a

theorem pos_of {P : ℕ → ℝ} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) (hP : Tendsto P atTop atTop) {w : ℕ → ℤ} {c : ℝ} (hc : Tendsto (fun j => (w j : ℝ) / P j) (U : Filter ℕ) (𝓝 c)) (h : 0 < c) :
    ∀ᶠ j in (U : Filter ℕ), 0 < w j := by
  filter_upwards [hc.eventually (lt_mem_nhds h), hU (hP.eventually_gt_atTop 0)] with j a b
  exact_mod_cast (div_pos_iff_of_pos_right b).1 a

variable (E : Runs D)
include E

theorem name_of {n : Bool × ℕ → S12.Address} (hn : D.Cal n) : Name (D.A false).h (D.A true).h (n (false, 0)) (n (true, 0)) ∧ ∀ b j, n (b, j) = n (b, 0) := by
  obtain ⟨i, k, r, hr, hk, rfl⟩ := hn
  obtain ⟨r', hr', -, hl⟩ := E.partner hr
  exact ⟨.inr ⟨i, k, r, r', hr, hr', hk, hl ▸ hk, P2115.Duo.nm_eq hr k, P2115.Duo.nm_eq hr' k⟩, fun _ _ => rfl⟩

/-- Marked places are numbers of the class. -/
theorem spot_cls (H : Even D lam) {n : Bool × ℕ → S12.Address} (hn : D.Cal n) {q : Spot} {l : Loc} {v : Bool × ℕ → ℤ} (h : ∀ᶠ z in D.F, Reads (D.Z z) q (n z) l (v z)) : v ∈ cls D lam n := by
  obtain ⟨w, w', h1, h2⟩ := E.spots q l _ _ (name_of E hn).1
  have h3 := P2115.Duo.pair h
  have e : ∀ᶠ j in (D.U : Filter ℕ), v (false, j) = w j ∧ v (true, j) = w' j := by
    filter_upwards [h3, D.up h2] with j h3 h2
    refine h2 _ _ ?_ ?_
    · have := h3.1; rw [(name_of E hn).2 false j] at this; exact this
    · have := h3.2; rw [(name_of E hn).2 true j] at this; exact this
  refine ⟨w, w', h1, ?_, e⟩
  obtain ⟨i, k, r, hr, hk, rfl⟩ := hn
  exact H q l i k w w' (by filter_upwards [h3, e] with j h3 e; rw [← e.1]; exact h3.1) (by filter_upwards [h3, e] with j h3 e; rw [← e.2]; exact h3.2)

theorem cls_cl (hl : 0 < lam) {n : Bool × ℕ → S12.Address} (hn : D.Cal n) : Cl D.world.F (cls D lam n) := by
  have s1 := E.one.site.ready.base.scale
  have s2 := E.two.site.ready.base.scale
  have T : ((D.U : Filter ℕ)) ≤ atTop := D.top
  have const : ∀ c : ℤ, (fun _ => c) ∈ cls D lam n := fun c => ⟨_, _, .const _ _ c, ⟨0, (s1.const_div_atTop _).mono_left T, by rw [mul_zero]; exact (s2.const_div_atTop _).mono_left T⟩, .of_forall fun _ => ⟨rfl, rfl⟩⟩
  have sub : ∀ {y y'}, y ∈ cls D lam n → y' ∈ cls D lam n → (fun j => y j - y' j) ∈ cls D lam n := by
    rintro y y' ⟨w, w', h1, h2, h3⟩ ⟨v, v', k1, k2, k3⟩
    exact ⟨_, _, h1.sub k1, h2.sub k2, by filter_upwards [h3, k3] with j a b; rw [a.1, a.2, b.1, b.2]; exact ⟨rfl, rfl⟩⟩
  have pos : ∀ {y}, y ∈ cls D lam n → Settles D.world.F fun j => 0 < y j := by
    rintro y ⟨w, w', h1, ⟨c, h2, h2'⟩, h3⟩
    refine P2115.Duo.settle ?_
    have h0 : ∀ {w : ℕ → ℤ} {P : ℕ → ℝ} {c : ℝ}, Tendsto (fun j => (w j : ℝ) / P j) (D.U : Filter ℕ) (𝓝 c) → Tendsto (fun j => ((-w j : ℤ) : ℝ) / P j) (D.U : Filter ℕ) (𝓝 (-c)) := fun h => h.neg.congr fun j => by push_cast; ring
    rcases E.dich (name_of E hn).1 h1 with ⟨a, a1, a2⟩ | ⟨h4 | h4, -⟩
    · filter_upwards [h3, D.up a1, D.up a2] with j b b1 b2; rw [b.1, b.2, b1, b2]
    · have hc := rises_pos T s1 h4 h2
      filter_upwards [h3, pos_of T s1 h2 hc, pos_of T s2 h2' (mul_pos hl hc)] with j b b1 b2; rw [b.1, b.2]; exact iff_of_true b1 b2
    · have hc := rises_pos T s1 h4 (h0 h2)
      have hc' : 0 < -(lam * c) := by rw [← mul_neg]; exact mul_pos hl hc
      filter_upwards [h3, pos_of T s1 (h0 h2) hc, pos_of T s2 (h0 h2') hc'] with j b b1 b2; rw [b.1, b.2]; exact iff_of_false (by omega) (by omega)
  refine ⟨const, sub, ?_, fun h h' => (pos (sub h' h)).congr (.of_forall fun j => by constructor <;> intro h <;> omega)⟩
  rintro y y' ⟨w, w', h1, h2, h3⟩ e
  refine ⟨w, w', h1, h2, ?_⟩
  filter_upwards [h3, P2115.Duo.pair (D := D) e] with j a b; rw [b.1, b.2]; exact a

/-- **The classes.** -/
theorem nums (hl : 0 < lam) (H : Even D lam) : Nums D.world (cls D lam) := by
  have shift : ∀ {n : Bool × ℕ → S12.Address} (hn : D.Cal n) {y v : Bool × ℕ → ℤ} {c : ℤ}, v ∈ cls D lam n → (∀ᶠ z in D.F, y z = v z + c) → y ∈ cls D lam n := @fun n hn y v c hv e =>
    (cls_cl E hl hn).congr ((cls_cl E hl hn).add hv ((cls_cl E hl hn).const c)) e
  refine ⟨fun n hn => cls_cl E hl hn, fun n y hn ⟨q, c, v, h1, h2⟩ => shift hn (spot_cls E H hn h1) h2, fun n s t y hn _ hy => ?_, fun n s t1 t2 σ hn hk _ _ K => ?_⟩
  · have hc : D.Cal n := hn.1
    rcases hy with ⟨c, h⟩ | ⟨τ, q, c, v, -, -, h1, h2⟩
    · exact (cls_cl E hl hc).congr ((cls_cl E hl hc).const c) h
    · exact shift hc (spot_cls E H hc (h1.mono fun z h => h.1)) h2
  · have hc : D.Cal n := hn.1
    have hk' : D.Cal (P2115.kid n s) := hk
    obtain ⟨i, J, hb⟩ := P2115.Duo.birth hc hk'
    -- the jump is a bridge
    have br : ∀ᶠ z in D.F, (D.Z z).Bridged (n z) (P2115.kid n s z) := by
      have K : ∀ᶠ z in D.F, Cross D.world n s t1 t2 σ z := K
      filter_upwards [P2115.Duo.born_ev hc hk' J hb, P2115.Duo.alive hc, P2115.Duo.known hk', P2115.Duo.rim_big hk' 1, K] with z ⟨y, e, _, b1, b2, _⟩ hA hK hR K
      refine .single ⟨i, y, e, ?_⟩
      cases he : e.step with
      | bridge s' k => exact ⟨s', k, J z, b1, rfl⟩
      | face s' runs =>
        exfalso
        obtain ⟨e₁, d1, -, d2, -⟩ := P1649.child_rel hA hK
        cases b2.symm.trans d1
        have h3 : (0 : ℤ) < rimLen (D.Z z).x (P2115.kid n s z) := lt_of_lt_of_le zero_lt_one (hR.2.trans (sub_le_self _ (zero_le_one.trans hR.1)))
        obtain ⟨v, hv⟩ := P1989.rim_ex (x := (D.Z z).x) (n := P2115.kid n s z) (p := 0) (by exact_mod_cast h3)
        exact d2 s' runs he _ v hv.lies (((K.rim 0 v).1 hv).2.bd hA)
    rintro y ⟨w, w', h1, h2, h3⟩
    refine ⟨w, w', E.down (name_of E hc).1 (name_of E hk').1 h1 ?_, h2, h3⟩
    refine Frequently.filter_mono (f := (D.U : Filter ℕ)) (Eventually.frequently ?_) D.top
    filter_upwards [(P2115.Duo.pair br)] with j h
    exact Eq.mp (congrArg₂ (Stage.Bridged (D.Z (false, j))) ((name_of E hc).2 false j) ((name_of E hk').2 false j)) h.1

end CriticalFK.P2286
#print axioms CriticalFK.P2286.nums
