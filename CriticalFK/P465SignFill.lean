import CriticalFK.P465Sign

/-! P465: **products of signs, the closed set of one cell varying** (deterministic). A layer `a` is filled in its cells of value `c`; the filling of
the cell `i₀` varies, the others are fixed. Then the product over all points is a product over the points in the cell `i₀`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P465
open S10

variable {c : ℝ} {z : ℕ → ℂ} {S : Finset ℕ} {b : Layer → ℝ}

/-- The filled layer. -/
abbrev flL (c : ℝ) (x : P201.Rec) : Layer := P201.fillL dWin {c} x

theorem off_sub {x : P201.Rec} {w : ℂ} (hw : w ∈ P201.off dWin (flL c x)) : w ∈ P201.off dWin x.1 :=
  ⟨hw.1, fun h => hw.2 (P201.fill_sub h)⟩

/-- The mean after the filling. -/
theorem fill_val {x : P201.Rec} (hx : P201.GR dWin {c} x) {w : ℂ} (hw : w ∈ P201.off dWin (flL c x)) :
    layerMean dWin (flL c x) w =
      if x.1.label (P201.ix (P201.off dWin x.1) w) ∈ ({c} : Set ℝ) then
        (x.2 (P201.ix (P201.off dWin x.1) w)).label
          (P201.ix (P201.off (P201.cel (P201.off dWin x.1) (P201.ix (P201.off dWin x.1) w)) (x.2 (P201.ix (P201.off dWin x.1) w))) w)
      else x.1.label (P201.ix (P201.off dWin x.1) w) := by
  rw [P201.layerMean_eq, ite_eq_left hw, P201.off_fill hx]
  exact P201.fill_label (by rw [← P201.off_fill hx]; exact hw)

variable {a : Layer} {i₀ : ℕ} (ha : P201.SelAt dWin {c} a i₀) {y : ℕ → Layer}

/-- The points in the cell. -/
def inC (a : Layer) (i₀ : ℕ) (z : ℕ → ℂ) (S : Finset ℕ) : Finset ℕ := S.filter fun k => z k ∈ P201.cel (P201.off dWin a) i₀

theorem mem_inC {k : ℕ} : k ∈ inC a i₀ z S ↔ k ∈ S ∧ z k ∈ P201.cel (P201.off dWin a) i₀ := Finset.mem_filter

/-- The filled layer with the layer `g` in the cell `i₀`. -/
def upd (c : ℝ) (a : Layer) (i₀ : ℕ) (y : ℕ → Layer) (g : Layer) : Layer := flL c (a, Function.update y i₀ g)

/-- The product over the points outside of the cell. -/
def vO (c : ℝ) (z : ℕ → ℂ) (S I : Finset ℕ) (b : Layer → ℝ) (A : Layer) : ℝ :=
  if Apart dWin z S A then (∏ k ∈ S \ I, sg c dWin A (z k)) * b A else 0

theorem vO_meas {I : Finset ℕ} (hb : Measurable b) : Measurable (vO c z S I b) :=
  Measurable.ite (apart_meas dWin z S) ((Finset.measurable_fun_prod _ fun k _ => sg_meas c dWin (z k)).mul hb) measurable_const

/-- The function of the closed set in the cell. -/
def bI (c : ℝ) (a : Layer) (i₀ : ℕ) (y : ℕ → Layer) (z : ℕ → ℂ) (S : Finset ℕ) (b : Layer → ℝ) (g : Layer) : ℝ :=
  vO c z S (inC a i₀ z S) b (upd c a i₀ y g)

/-- All fillings but the one of `i₀` are regular. -/
def Rest (c : ℝ) (a : Layer) (i₀ : ℕ) (y : ℕ → Layer) : Prop :=
  P201.Reg dWin a ∧ ∀ n, n ≠ i₀ → P201.idx (P201.off dWin a) n → a.label n ∈ ({c} : Set ℝ) → P201.Reg (P201.cel (P201.off dWin a) n) (y n)

theorem Rest.gr (h : Rest c a i₀ y) {g : Layer} (hg : P201.Reg (P201.cel (P201.off dWin a) i₀) g) :
    P201.GR dWin {c} (a, Function.update y i₀ g) := by
  refine ⟨h.1, fun n hn hl => ?_⟩
  show P201.Reg _ (Function.update y i₀ g n)
  by_cases e : n = i₀
  · subst e; rw [Function.update_self]; exact hg
  · rw [Function.update_of_ne e]; exact h.2 n e hn hl

theorem rec_meas (a : Layer) (i₀ : ℕ) : Measurable fun q : (ℕ → Layer) × Layer => ((a, Function.update q.1 i₀ q.2) : P201.Rec) := by
  refine Measurable.prodMk measurable_const ?_
  refine measurable_pi_iff.2 fun n => ?_
  by_cases e : n = i₀
  · subst e; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne e]; exact (measurable_pi_apply n).comp measurable_fst
theorem fl_meas (c : ℝ) : Measurable fun x : P201.Rec => P201.fillL dWin {c} x := P201.meas_fillL (measurableSet_singleton c)

theorem upd_meas (c : ℝ) (a : Layer) (i₀ : ℕ) : Measurable fun q : (ℕ → Layer) × Layer => upd c a i₀ q.1 q.2 :=
  Measurable.comp (g := fun x : P201.Rec => P201.fillL dWin {c} x) (f := fun q : (ℕ → Layer) × Layer => ((a, Function.update q.1 i₀ q.2) : P201.Rec)) (fl_meas c) (rec_meas a i₀)

/-- The closed set depends on the closed set in the cell only. -/
theorem upd_trace {g g' : Layer} (e : g.trace = g'.trace) : (upd c a i₀ y g).trace = (upd c a i₀ y g').trace := by
  have h : ∀ n, (Function.update y i₀ g n).trace = (Function.update y i₀ g' n).trace := fun n => by
    by_cases en : n = i₀
    · subst en; rw [Function.update_self, Function.update_self]; exact e
    · rw [Function.update_of_ne en, Function.update_of_ne en]
  unfold upd
  rw [P201.fillL_trace, P201.fillL_trace]
  simp only [h]

/-- The means outside of the cell do not depend on the filling of the cell. -/
theorem upd_out (h : Rest c a i₀ y) {g g' : Layer} (hg : P201.Reg (P201.cel (P201.off dWin a) i₀) g)
    (hg' : P201.Reg (P201.cel (P201.off dWin a) i₀) g') {w : ℂ} (hw : w ∈ P201.off dWin (upd c a i₀ y g))
    (hw' : w ∈ P201.off dWin (upd c a i₀ y g')) (hn : w ∉ P201.cel (P201.off dWin a) i₀) :
    layerMean dWin (upd c a i₀ y g) w = layerMean dWin (upd c a i₀ y g') w := by
  have h1 : w ∈ P201.off dWin a := off_sub (x := (a, Function.update y i₀ g)) hw
  have hne : P201.ix (P201.off dWin a) w ≠ i₀ := fun en => hn (en ▸ P201.mem_cel_ix h1)
  refine (fill_val (h.gr hg) hw).trans (Eq.trans ?_ (fill_val (h.gr hg') hw').symm)
  simp only [Function.update_of_ne hne]

theorem bI_abs (hb : Adm dWin b) (g : Layer) : |bI c a i₀ y z S b g| ≤ 1 := by
  unfold bI vO; split_ifs
  · rw [abs_mul, prod_sg_abs, one_mul]; exact hb.bd _
  · simp

theorem bI_tr (hb : Adm dWin b) (h : Rest c a i₀ y) {g g' : Layer} (hg : P201.Reg (P201.cel (P201.off dWin a) i₀) g)
    (hg' : P201.Reg (P201.cel (P201.off dWin a) i₀) g') (e : g.trace = g'.trace) :
    bI c a i₀ y z S b g = bI c a i₀ y z S b g' := by
  have ht : (upd c a i₀ y g).trace = (upd c a i₀ y g').trace := upd_trace e
  have hR := hb.tr _ _ (P201.fill_reg (h.gr hg)) (P201.fill_reg (h.gr hg')) ht
  have hR' : b (upd c a i₀ y g) = b (upd c a i₀ y g') := hR
  by_cases hap : Apart dWin z S (upd c a i₀ y g)
  · have hap' := (apart_congr ht).1 hap
    unfold bI vO
    rw [ite_eq_left hap, ite_eq_left hap', hR']
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.1 hk
    unfold sg
    rw [upd_out h hg hg' (hap.1 k hk1) (hap'.1 k hk1) fun k3 => hk2 (mem_inC.2 ⟨hk1, k3⟩)]
  · unfold bI vO
    rw [ite_eq_right hap, ite_eq_right fun k => hap ((apart_congr ht).2 k)]

theorem bI_meas (hb : Adm dWin b) : Measurable (bI c a i₀ y z S b) := by
  have h0 : Measurable fun g : Layer => (y, g) := measurable_const.prodMk measurable_id
  have h1 : Measurable fun g : Layer => upd c a i₀ y g :=
    Measurable.comp (g := fun q : (ℕ → Layer) × Layer => upd c a i₀ q.1 q.2) (f := fun g : Layer => (y, g)) (upd_meas c a i₀) h0
  have h2 : Measurable fun g : Layer => vO c z S (inC a i₀ z S) b (upd c a i₀ y g) :=
    Measurable.comp (g := vO c z S (inC a i₀ z S) b) (f := fun g : Layer => upd c a i₀ y g) (vO_meas hb.meas) h1
  exact h2

theorem adm_inner (hb : Adm dWin b) (h : Rest c a i₀ y) : Adm (P201.cel (P201.off dWin a) i₀) (bI c a i₀ y z S b) :=
  ⟨bI_meas hb, bI_abs hb, fun _ _ hg hg' e => bI_tr hb h hg hg' e⟩

include ha in
theorem val_inner (h : Rest c a i₀ y) {g : Layer} (hg : P201.Reg (P201.cel (P201.off dWin a) i₀) g) :
    val c dWin z S b (upd c a i₀ y g) =
      val c (P201.cel (P201.off dWin a) i₀) z (inC a i₀ z S) (bI c a i₀ y z S b) g := by
  have G : P201.GR dWin {c} (a, Function.update y i₀ g) := h.gr hg
  set F := upd c a i₀ y g with hF
  set V := P201.cel (P201.off dWin a) i₀ with hV
  -- a point of the cell
  have hVF : ∀ w ∈ V, w ∈ P201.off dWin F ↔ w ∈ P201.off V g := fun w hw => by
    have h1 := P201.fill_cell G (z := w) (i := i₀) hw
    have h2 : w ∈ F.trace ↔ w ∈ g.trace := by
      refine h1.trans ?_
      show a.label i₀ ∈ ({c} : Set ℝ) ∧ w ∈ (Function.update y i₀ g i₀).trace ↔ _
      rw [Function.update_self]; exact and_iff_right ha.2
    rw [P201.mem_off, P201.mem_off, h2]
    exact ⟨fun k => ⟨hw, k.2⟩, fun k => ⟨P201.off_le _ _ (P201.cel_le _ _ hw), k.2⟩⟩
  by_cases hap : Apart dWin z S F
  · have hI : Apart V z (inC a i₀ z S) g := by
      have h1 : ∀ k ∈ inC a i₀ z S, z k ∈ P201.off V g := fun k hk => (hVF _ (mem_inC.1 hk).2).1 (hap.1 k (mem_inC.1 hk).1)
      refine ⟨h1, fun k hk l hl e => hap.2 k (mem_inC.1 hk).1 l (mem_inC.1 hl).1 ?_⟩
      exact ix_map (F := id) continuousOn_id (fun w hw => (hVF w (P201.off_le _ _ hw)).2 hw) (h1 k hk) (h1 l hl) e
    unfold val bI vO
    rw [ite_eq_left hap, ite_eq_left hI, ← hF, ite_eq_left hap, ← mul_assoc]
    congr 1
    have hs : inC a i₀ z S ⊆ S := Finset.filter_subset _ _
    rw [← Finset.prod_sdiff hs, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkV := (mem_inC.1 hk).2
    have e : P201.ix (P201.off dWin a) (z k) = i₀ := (P201.mem_cel.1 hkV).2.1
    unfold sg
    rw [show layerMean dWin F (z k) = layerMean V g (z k) from by
      rw [show F = flL c (a, Function.update y i₀ g) from rfl, fill_val G (hap.1 k (hs hk)), P201.layerMean_eq, ite_eq_left (hI.1 k hk)]
      simp only [e, Function.update_self]
      rw [ite_eq_left ha.2]]
  · have h0 : bI c a i₀ y z S b g = 0 := ite_eq_right hap
    unfold val
    rw [ite_eq_right hap, h0, mul_zero, ite_self]

end CriticalFK.P465
