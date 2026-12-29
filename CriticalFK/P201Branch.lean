import CriticalFK.P201ConstTouch

/-! P201: two final cells whose closures meet, in the tree with the parameter `δ`: one of them touches the
boundary of a node with the constant value `0` or `-δ`, which is separated from the other cell at most one
step earlier. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

variable {T : Tr} {B : ℝ}

theorem tl_mem {A : Set Nd} {κ : Nd} : ∀ {l : Nd}, l ≠ [] → Tr.tl A (l ++ κ) → κ ∈ A
  | [], h, _ => absurd rfl h
  | [_], _, h => h.2
  | _ :: j :: l, _, h => tl_mem (l := j :: l) (by simp) h.1

/-- Two nodes: one is a tail of the other, or they branch. -/
theorem branch {α : Type} (a b : List α) : (∃ l, b = l ++ a) ∨ (∃ l, a = l ++ b) ∨
    ∃ (l l' μ : List α) (i j : α), i ≠ j ∧ a = l ++ i :: μ ∧ b = l' ++ j :: μ := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact Or.inl ⟨b, by simp⟩
  | append_singleton a x ih =>
    rcases List.eq_nil_or_concat b with rfl | ⟨b, y, rfl⟩
    · exact Or.inr (Or.inl ⟨_, (List.append_nil _).symm⟩)
    by_cases hxy : x = y
    · subst hxy
      rcases ih b with ⟨l, h⟩ | ⟨l, h⟩ | ⟨l, l', μ, i, j, hij, h1, h2⟩
      · exact Or.inl ⟨l, by rw [h]; simp⟩
      · exact Or.inr (Or.inl ⟨l, by rw [h]; simp⟩)
      · exact Or.inr (Or.inr ⟨l, l', μ ++ [x], i, j, hij, by rw [h1]; simp, by rw [h2]; simp⟩)
    · exact Or.inr (Or.inr ⟨a, b, [], x, y, hxy, by simp, by simp⟩)

/-- The side of the boundary which is not touched. -/
def ms : Kd → Option Side
  | .P => none
  | .A1 => some .right
  | .A2 => some .right
  | .B1 => some .left
  | .B2 => some .left

theorem opL : Side.opp .left = .right := rfl
theorem opR : Side.opp .right = .left := rfl
theorem seL (a b : ℝ) : Side.select .left a b = a := by simp [Side.select]
theorem seR (a b : ℝ) : Side.select .right a b = b := by simp [Side.select]

/-- The geometry of all nodes. -/
def Geo (T : Tr) (p : Ps) (τ : Nd → Ty) (ω : Om) : Prop := ∀ ν, ¬ p.Leaf (τ ν) →
  LG (T.S ν) (ω ν) ∧ ∀ s, ms (τ ν).k = some s → Miss (T.S ν) s (ω ν)

theorem ae_geo {p : Ps} {τ : Nd → Ty} (hT : Typed T p τ 0) (h : T.Ok B) : ∀ᵐ ω ∂T.P, Geo T p τ ω := by
  have hpr := fun ν => (h ν).prob
  have hl := lm4_pos
  have f1 : ∀ a : ℝ, 0 ≤ -1 + a / lm4 ↔ lm4 ≤ a := fun a => by
    rw [← one_le_div₀ hl]; constructor <;> intro h <;> linarith
  have f2 : ∀ a : ℝ, -1 + a / lm4 < 0 ↔ a < lm4 := fun a => by
    rw [← div_lt_one₀ hl]; constructor <;> intro h <;> linarith
  have f3 : ∀ a : ℝ, 0 ≤ -1 - a / lm4 ↔ lm4 ≤ -a := fun a => by
    rw [← one_le_div₀ hl, neg_div]; constructor <;> intro h <;> linarith
  have f4 : ∀ a : ℝ, -1 - a / lm4 < 0 ↔ -a < lm4 := fun a => by
    rw [← div_lt_one₀ hl, neg_div]; constructor <;> intro h <;> linarith
  refine ae_all_iff.2 fun ν => ?_
  by_cases hν : p.Leaf (τ ν)
  · exact ae_of_all _ fun ω h => absurd hν h
  have e : T.S ν = std (p.yl (τ ν)) (p.ht (τ ν).x) (Pm.sg (τ ν).k) := by
    rw [hT.S ν (Nat.zero_le _)]; exact ite_eq_right hν
  have hv := hT.vt ν (Nat.zero_le _)
  have hf := Ps.fits hv hν
  have hx := Ps.near_ht (hv.nonleaf hν)
  have key : ∀ᵐ c ∂(T.S ν).law, LG (T.S ν) c ∧ ∀ s, ms (τ ν).k = some s → Miss (T.S ν) s c := by
    rw [e]
    refine (ae_LG hf).and (ae_all_iff.2 fun s => ?_)
    by_cases hs : ms (τ ν).k = some s
    swap
    · exact ae_of_all _ fun _ h => absurd h hs
    refine (ae_Miss hf s ?_ ?_).mono fun _ h _ => h
    all_goals
      revert hs hx
      generalize τ ν = t
      obtain ⟨k, x⟩ := t
      unfold Ps.v1 Ps.v2
      intro hx hs
      simp only at hx
      rcases k <;> simp only [ms, reduceCtorEq, Option.some.injEq] at hs <;> subst hs <;>
        simp only [opL, opR, seL, seR, wl, wr, Ps.yl, Ps.v1, Ps.v2, Pm.sg] <;>
        simp only [f1, f2, f3, f4] <;> linarith [hx.1, hx.2]
  exact ((measurePreserving_eval_infinitePi (fun ν => (T.S ν).law) ν).quasiMeasurePreserving.ae key).mono
    fun ω h _ => h

/-- The value along the new side of a child. -/
def nv (p : Ps) (t : Ty) (s : Side) : ℝ := s.select (p.yl (p.stp t s)).2 (p.yl (p.stp t s)).1

/-- **A cell which touches the new side of a child touches the boundary of a node with a constant value.** -/
theorem new_side {p : Ps} {τ : Nd → Ty} (hT : Typed T p τ 0) (h : T.Ok B) {ω : Om} (hG : Geo T p τ ω)
    {z : ℂ} {ν μ : Nd} {i : Ix} (hν : T.bd (Typed.Nf p τ 0) ω ν) (hz : z ∈ V (T.ch ν ω))
    (hμ : ¬ p.Leaf (τ μ)) (hzi : T.on z (i :: μ) ω) {q : Sph} (hq : q ∈ T.ch ν ω '' closure half)
    (hqs : q ∈ T.ch (i :: μ) ω '' shore i.1.opp) :
    ∃ c, (c = i :: μ ∨ ∃ r, c = r :: i :: μ) ∧ τ c = ⟨.P, nv p (τ μ) i.1⟩ ∧ T.on z c ω ∧
      q ∈ T.ch c ω '' bdy := by
  have hτ : τ (i :: μ) = p.stp (τ μ) i.1 := (hT.nx μ (Nat.zero_le _) i).trans (ite_eq_right hμ)
  have hsb : shore i.1.opp ⊆ bdy := by
    rcases i.1 with _ | _
    · exact subset_union_right
    · exact subset_union_left
  by_cases hk : (τ (i :: μ)).k = .P
  · refine ⟨i :: μ, Or.inl rfl, ?_, hzi, image_mono hsb hqs⟩
    rw [hτ] at hk ⊢
    revert hk
    unfold nv
    generalize τ μ = t
    obtain ⟨k, x⟩ := t
    rcases k <;> rcases i.1 <;> simp [Ps.stp, Ps.yl, Side.select]
  · have hnl : ¬ p.Leaf (τ (i :: μ)) := fun hl => hk hl.1
    obtain ⟨l, rfl⟩ := leaf_ext hT h hν hz hzi hnl
    rcases List.eq_nil_or_concat l with rfl | ⟨l, r, rfl⟩
    · exact absurd (Typed.mem_nf.1 hν.1.2) hnl
    rw [show l.concat r ++ i :: μ = l ++ r :: i :: μ by simp] at hν hz hq
    have hon : T.on z (r :: i :: μ) ω := on_sub h ⟨hν.2, hz⟩
    have hr := (h.on_cons.1 hon).2.1
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨b, hb, e⟩ := hqs
    rw [congrFun (sub_ch T (r :: i :: μ) ω l) x] at e ⊢
    have hy := maps_cl ((sub_ok h (r :: i :: μ)).gd l (sb (r :: i :: μ) ω)) hx
    set y := (sub T (r :: i :: μ)).ch l (sb (r :: i :: μ) ω) x with hydef
    have hg := (h (i :: μ)).gd r (ω (i :: μ))
    have e2 : b = (T.S (i :: μ)).kid r (ω (i :: μ)) y :=
      (h.gd (i :: μ) ω).inj (Lib.N5_3Fin.shore_subset hb) (maps_cl hg hy) e
    have hyb : y ∈ bdy := bdy_of hy fun h3 => bdy_off (hsb hb) (e2 ▸ hg.maps h3)
    have hms : ms (τ (i :: μ)).k = some i.1.opp := by
      rw [hτ] at hk ⊢
      revert hk
      generalize τ μ = t
      obtain ⟨k, x⟩ := t
      rcases k <;> rcases i.1 <;> simp [Ps.stp, ms, Side.opp]
    have hr1 : r.1 = i.1.opp := by
      by_contra hne
      have h4 : r.1 = i.1.opp.opp := by
        revert hne; rcases r.1 <;> rcases i.1 <;> simp [Side.opp]
      exact disjoint_left.1 ((hG _ hnl).2 _ hms r hr h4) (mem_image_of_mem _ hy) (e2 ▸ hb)
    refine ⟨r :: i :: μ, Or.inr ⟨r, rfl⟩, ?_, hon, mem_image_of_mem _ hyb⟩
    rw [(hT.nx (i :: μ) (Nat.zero_le _) r).trans (ite_eq_right hnl), hr1, hτ]
    rw [hτ] at hk
    revert hk
    unfold nv
    generalize τ μ = t
    obtain ⟨k, x⟩ := t
    rcases k <;> rcases i.1 <;> simp [Ps.stp, Ps.yl, Side.select, Side.opp, Ps.v1, Ps.v2]

/-- **Two cells whose closures meet.** -/
theorem contact {p : Ps} {τ : Nd → Ty} (h : T.Ok B) {ω : Om} (hG : Geo T p τ ω)
    {z w : ℂ} {ν ν' : Nd} (hν : T.bd (Typed.Nf p τ 0) ω ν) (hz : z ∈ V (T.ch ν ω))
    (hν' : T.bd (Typed.Nf p τ 0) ω ν') (hw : w ∈ V (T.ch ν' ω)) (hne : ν ≠ ν') {q : Sph}
    (hq : q ∈ T.ch ν ω '' closure half) (hq' : q ∈ T.ch ν' ω '' closure half) :
    ∃ (μ : Nd) (i j : Ix), i.1 ≠ j.1 ∧ ¬ p.Leaf (τ μ) ∧ T.on z (i :: μ) ω ∧ T.on w (j :: μ) ω ∧
      q ∈ T.ch (i :: μ) ω '' shore i.1.opp ∧ q ∈ T.ch (j :: μ) ω '' shore j.1.opp := by
  rcases branch ν ν' with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, l', μ, i, j, hij, rfl, rfl⟩
  · exact absurd (tl_mem (fun e => hne (by simp [e])) hν'.1.1) hν.1.2
  · exact absurd (tl_mem (fun e => hne (by simp [e])) hν.1.1) hν'.1.2
  have hzi : T.on z (i :: μ) ω := on_sub h ⟨hν.2, hz⟩
  have hwj : T.on w (j :: μ) ω := on_sub h ⟨hν'.2, hw⟩
  have hμ : ¬ p.Leaf (τ μ) := fun hl => by
    have h1 := tl_mem (l := l ++ [i]) (κ := μ) (A := Typed.Nf p τ 0) (by simp) (by simpa using hν.1.1)
    exact Typed.mem_nf.2 hl h1
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨x', hx', e⟩ := hq'
  rw [congrFun (sub_ch T (i :: μ) ω l) x, congrFun (sub_ch T (j :: μ) ω l') x'] at e
  rw [congrFun (sub_ch T (i :: μ) ω l) x]
  have hy := maps_cl ((sub_ok h (i :: μ)).gd l (sb (i :: μ) ω)) hx
  have hy' := maps_cl ((sub_ok h (j :: μ)).gd l' (sb (j :: μ) ω)) hx'
  set y := (sub T (i :: μ)).ch l (sb (i :: μ) ω) x with hydef
  set y' := (sub T (j :: μ)).ch l' (sb (j :: μ) ω) x' with hydef'
  have gi := (h μ).gd i (ω μ)
  have gj := (h μ).gd j (ω μ)
  have e2 : (T.S μ).kid j (ω μ) y' = (T.S μ).kid i (ω μ) y :=
    (h.gd μ ω).inj (maps_cl gj hy') (maps_cl gi hy) e
  have oi := (h.on_cons.1 hzi).2.1
  have oj := (h.on_cons.1 hwj).2.1
  have hL := (hG μ hμ).1
  have hs : i.1 ≠ j.1 := fun hs => disjoint_left.1 (hL.same i j hij oi oj hs)
    (mem_image_of_mem _ hy) (e2 ▸ mem_image_of_mem _ hy')
  refine ⟨μ, i, j, hs, hμ, hzi, hwj, ?_, ?_⟩
  · obtain ⟨b, hb, e3⟩ := hL.opp i j oi oj hs _ (mem_image_of_mem _ hy) (e2 ▸ mem_image_of_mem _ hy')
    exact ⟨b, hb, congrArg (T.ch μ ω) e3⟩
  · obtain ⟨b, hb, e3⟩ := hL.opp j i oj oi hs.symm _ (mem_image_of_mem _ hy')
      (e2.symm ▸ mem_image_of_mem _ hy)
    exact ⟨b, hb, (congrArg (T.ch μ ω) (e3.trans e2))⟩

end CriticalFK.P201
