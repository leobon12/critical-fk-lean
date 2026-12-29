import CriticalFK.P201Branch
import CriticalFK.P201Contact

/-! P201: **the closures of the cells of the layer `(2λ, 2λ)` are pairwise disjoint.** -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed
open CriticalFK.P25.Tr (rs)

variable {T : Tr} {B : ℝ}

/-- The last step to the node separates the point from the node. -/
def Sep (T : Tr) (w : ℂ) : Nd → Set Om
  | [] => ∅
  | i :: μ => {ω | T.on w μ ω ∧ ¬ T.on w (i :: μ) ω}

theorem meas_sep (h : T.Ok B) (w : ℂ) : ∀ c, MeasurableSet (Sep T w c)
  | [] => MeasurableSet.empty
  | i :: μ => (h.mon w μ).inter (h.mon w (i :: μ)).compl

theorem rs_on (T : Tr) (w : ℂ) (ω : Om) {ν : Nd} {n : ℕ} (hn : ν.length ≤ n) :
    T.on w ν (rs n ω) ↔ T.on w ν ω := by
  unfold Tr.on; rw [rs_ex T ω ν n hn, rs_ch T ω ν n hn]

theorem rs_sep (T : Tr) (w : ℂ) (ω : Om) : ∀ {c : Nd} {n : ℕ}, c.length ≤ n →
    (rs n ω ∈ Sep T w c ↔ ω ∈ Sep T w c)
  | [], _, _ => Iff.rfl
  | i :: μ, n, hn => by
    show (_ ∧ ¬ _) ↔ (_ ∧ ¬ _)
    rw [rs_on T w ω hn, rs_on T w ω (le_trans (by simp) hn)]

theorem sep_unique (h : T.Ok B) {z w : ℂ} {ω : Om} {c c' : Nd} (h1 : T.on z c ω) (h2 : ω ∈ Sep T w c)
    (h3 : T.on z c' ω) (h4 : ω ∈ Sep T w c') : c = c' := by
  wlog hl : c.length ≤ c'.length generalizing c c'
  · exact (this h3 h4 h1 h2 (not_le.1 hl).le).symm
  obtain ⟨l, rfl⟩ := tail_of h h1 h3 hl
  rcases l with _ | ⟨i, l⟩
  · rfl
  · have h5 : T.on w c ω := on_sub h (h4.1 : T.on w (l ++ c) ω)
    rcases c with _ | ⟨j, μ⟩
    · exact absurd h2 (notMem_empty _)
    · exact absurd h5 h2.2

theorem sep_unique' (h : T.Ok B) {z w : ℂ} {ω : Om} {c c' : Nd} (h1 : T.on z c ω)
    (h2 : ω ∈ Sep T w c.tail) (h3 : T.on z c' ω) (h4 : ω ∈ Sep T w c'.tail) : c = c' := by
  rcases c with _ | ⟨j, μ⟩
  · exact absurd h2 (notMem_empty _)
  rcases c' with _ | ⟨j', μ'⟩
  · exact absurd h4 (notMem_empty _)
  obtain rfl := sep_unique h (h.on_cons.1 h1).1 h2 (h.on_cons.1 h3).1 h4
  exact h.same_gen (by simp) h1.1 h3.1 h1.2 h3.2

section
variable {δ : ℝ} (h0 : 0 < δ) (h1 : δ < lm4)

/-- One family of events: below a node `c` with the value `-δ`, on the event `A c`, the cell of `z`
touches the boundary of the node. -/
theorem fam_le {τ : Nd → Ty} (hT : Typed T (Xd δ h0 h1) τ 0) (h : T.Ok B)
    (hN : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)) {z : ℂ} (v : ℝ) {A : Nd → Set Om}
    (hA : ∀ c, MeasurableSet (A c)) (hA' : ∀ c ω, rs c.length ω ∈ A c ↔ ω ∈ A c)
    (hu : ∀ c c' ω, T.on z c ω → ω ∈ A c → T.on z c' ω → ω ∈ A c' → c = c') :
    T.P (⋃ c, {ω | τ c = ⟨.P, -δ⟩ ∧ (T.on z c ω ∧ ω ∈ A c) ∧
      Ev ((sub T c).rg (cut (Typed.Nf (Xd δ h0 h1) τ 0) c) (sb c ω))
        ((sub T c).vf (cut (Typed.Nf (Xd δ h0 h1) τ 0) c) (sb c ω)) (iv (T.ch c ω) z) v bdy}) ≤
      ENNReal.ofReal (δ / (2 * lm4)) := by
  have hP := h.prob
  refine (measure_iUnion_le _).trans ?_
  have key : ∀ c, T.P {ω | τ c = ⟨.P, -δ⟩ ∧ (T.on z c ω ∧ ω ∈ A c) ∧
      Ev ((sub T c).rg (cut (Typed.Nf (Xd δ h0 h1) τ 0) c) (sb c ω))
        ((sub T c).vf (cut (Typed.Nf (Xd δ h0 h1) τ 0) c) (sb c ω)) (iv (T.ch c ω) z) v bdy} ≤
      ENNReal.ofReal (δ / (2 * lm4)) * T.P {ω | T.on z c ω ∧ ω ∈ A c} := fun c => by
    by_cases hc : τ c = ⟨.P, -δ⟩
    swap
    · refine (measure_mono_null (t := ∅) (fun ω hω => hc hω.1) measure_empty).le.trans zero_le
    refine (measure_mono fun ω hω => hω.2).trans (sub_le h _ c z v bdy_closed bdy_ne (hA c) (hA' c)
      fun ω hω _ => ?_)
    have h5 := touch_const h0 h1 (hT.sub (Nat.zero_le c.length)) (sub_ok h c) (fun ν => hN (ν ++ c)) hc
      (iv_mem hω.2).1 v
    rw [cut_nf (Nat.zero_le _)]; exact h5
  refine (ENNReal.tsum_le_tsum key).trans ?_
  have hm : ∀ c, MeasurableSet {ω | T.on z c ω ∧ ω ∈ A c} := fun c => (h.mon z c).inter (hA c)
  rw [ENNReal.tsum_mul_left, ← measure_iUnion (fun c c' hne => disjoint_left.2 fun ω h2 h3 =>
    hne (hu c c' ω h2.1 h2.2 h3.1 h3.2)) hm]
  exact (mul_le_mul' le_rfl prob_le_one).trans (by rw [mul_one])

theorem nv_cases (t : Ty) (ht : (Xd δ h0 h1).Vt t) (hl : ¬ (Xd δ h0 h1).Leaf t) {s s' : Side} (hs : s ≠ s') :
    (nv (Xd δ h0 h1) t s = 0 ∨ nv (Xd δ h0 h1) t s = -δ) ∨
      (nv (Xd δ h0 h1) t s' = 0 ∨ nv (Xd δ h0 h1) t s' = -δ) := by
  have hx := ht.nonleaf hl
  have key : ((Xd δ h0 h1).v1 t.x = 0 ∨ (Xd δ h0 h1).v1 t.x = -δ) ∨
      ((Xd δ h0 h1).v2 t.x = 0 ∨ (Xd δ h0 h1).v2 t.x = -δ) := by
    rcases hx with e | e | e <;> rw [e]
    · left; right; show hd δ 0 - lm4 = _; rw [hd0]; ring
    · right; left; exact v2d h0 h1
    · left; left; show hd δ (2 * lm4 - δ) - lm4 = _; rw [hd2 h0 h1]; ring
  obtain ⟨k, x⟩ := t
  rcases k <;> rcases s <;> rcases s' <;> first | exact absurd rfl hs | skip
  all_goals simp only [nv, Ps.stp, Ps.yl, seL, seR]
  all_goals first | exact key | exact key.symm

/-- **The probability that the cells of two points touch.** -/
theorem contact_le {τ : Nd → Ty} (hT : Typed T (Xd δ h0 h1) τ 0) (h : T.Ok B)
    (hN : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)) (z w : ℂ) :
    T.P {ω | Ct (T.rg (Typed.Nf (Xd δ h0 h1) τ 0) ω) z w} ≤ 8 * ENNReal.ofReal (δ / (2 * lm4)) := by
  have hl := lm4_pos
  let G : ℂ → ℝ → (Nd → Set Om) → Set Om := fun z v A => ⋃ c, {ω | τ c = ⟨.P, -δ⟩ ∧
    (T.on z c ω ∧ ω ∈ A c) ∧ Ev ((sub T c).rg (cut (Typed.Nf (Xd δ h0 h1) τ 0) c) (sb c ω))
        ((sub T c).vf (cut (Typed.Nf (Xd δ h0 h1) τ 0) c) (sb c ω)) (iv (T.ch c ω) z) v bdy}
  let S : ℂ → Nd → Set Om := fun w c => Sep T w c
  let S' : ℂ → Nd → Set Om := fun w c => Sep T w c.tail
  have b1 : ∀ z w v, T.P (G z v (S w)) ≤ ENNReal.ofReal (δ / (2 * lm4)) := fun z w v =>
    fam_le h0 h1 hT h hN v (fun c => meas_sep h w c) (fun c ω => rs_sep T w ω le_rfl)
      fun c c' ω a1 a2 a3 a4 => sep_unique h a1 a2 a3 a4
  have b2 : ∀ z w v, T.P (G z v (S' w)) ≤ ENNReal.ofReal (δ / (2 * lm4)) := fun z w v =>
    fam_le h0 h1 hT h hN v (fun c => meas_sep h w _) (fun c ω => rs_sep T w ω (by simp))
      fun c c' ω a1 a2 a3 a4 => sep_unique' h a1 a2 a3 a4
  -- one of the two cells
  have one : ∀ z w : ℂ, ∀ᵐ ω ∂T.P, ∀ (μ : Nd) (i j : Ix) (ν : Nd) (q : Sph), i.1 ≠ j.1 →
      ¬ (Xd δ h0 h1).Leaf (τ μ) → T.on z (i :: μ) ω → T.on w (j :: μ) ω →
      T.bd (Typed.Nf (Xd δ h0 h1) τ 0) ω ν → z ∈ V (T.ch ν ω) → q ∈ T.ch ν ω '' closure half →
      q ∈ T.ch (i :: μ) ω '' shore i.1.opp →
      (nv (Xd δ h0 h1) (τ μ) i.1 = 0 ∨ nv (Xd δ h0 h1) (τ μ) i.1 = -δ) →
      ω ∈ (G z (2 * lm4) (S w) ∪ G z (-(2 * lm4)) (S w)) ∪ (G z (2 * lm4) (S' w) ∪ G z (-(2 * lm4)) (S' w)) := by
    intro z w
    filter_upwards [ae_geo hT h, ae_zero hT h hN rfl rfl z] with ω hG hz0 μ i j ν q hij hμ hzi hwj hν hz hq hqs hnv
    obtain ⟨c, hc, hcτ, hzc, hqc⟩ := new_side hT h hG hν hz hμ hzi hq hqs
    have hcl : ¬ (Xd δ h0 h1).Leaf (τ c) := by
      rw [hcτ]; rcases hnv with e | e <;> rw [e]
      · exact nl0 h0 h1
      · exact nl1 h0 h1 _
    obtain ⟨l, rfl⟩ := leaf_ext hT h hν hz hzc hcl
    rcases hnv with e | e
    · rw [e] at hcτ
      exact absurd hqc (disjoint_left.1 (hz0 c hcτ l hν hz) hq)
    rw [e] at hcτ
    have hsep : ω ∈ Sep T w (i :: μ) := by
      refine ⟨(h.on_cons.1 hwj).1, fun hwi => hij ?_⟩
      have := h.same_gen (by simp) hwi.1 hwj.1 hwi.2 hwj.2
      exact congrArg Prod.fst (List.cons.inj this).1
    have hlf := Typed.mem_nf.1 hν.1.2
    have hev : ∀ v, (T.vl (l ++ c)).1 = v → Ev ((sub T c).rg (cut (Typed.Nf (Xd δ h0 h1) τ 0) c) (sb c ω))
        ((sub T c).vf (cut (Typed.Nf (Xd δ h0 h1) τ 0) c) (sb c ω)) (iv (T.ch c ω) z) v bdy := fun v hv =>
      (Ev_down h hν hz hv (K := T.ch c ω '' bdy) ⟨q, hq, hqc⟩ fun x hx hx' => by
        obtain ⟨x', hx1, e⟩ := hx'
        have : x' ∈ closure half := by
          rcases hx1 with h | h <;> exact Lib.N5_3Fin.shore_subset h
        rwa [← (h.gd c ω).inj this hx e]).2
    have hA : ω ∈ S w c ∨ ω ∈ S' w c := by
      rcases hc with rfl | ⟨r, rfl⟩
      · exact Or.inl hsep
      · exact Or.inr hsep
    have hvv : (T.vl (l ++ c)).1 = 2 * lm4 ∨ (T.vl (l ++ c)).1 = -(2 * lm4) := by
      rw [hT.vl_leaf hlf]; exact hlf.2.symm
    rcases hA with hA | hA <;> rcases hvv with hv | hv
    · exact Or.inl (Or.inl (mem_iUnion.2 ⟨c, hcτ, ⟨hzc, hA⟩, hev _ hv⟩))
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨c, hcτ, ⟨hzc, hA⟩, hev _ hv⟩))
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨c, hcτ, ⟨hzc, hA⟩, hev _ hv⟩))
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨c, hcτ, ⟨hzc, hA⟩, hev _ hv⟩))
  let F : ℂ → ℂ → Set Om := fun z w =>
    (G z (2 * lm4) (S w) ∪ G z (-(2 * lm4)) (S w)) ∪ (G z (2 * lm4) (S' w) ∪ G z (-(2 * lm4)) (S' w))
  have hF : ∀ z w, T.P (F z w) ≤ 4 * ENNReal.ofReal (δ / (2 * lm4)) := fun z w => by
    refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans ?_)
    refine (add_le_add (add_le_add (b1 _ _ _) (b1 _ _ _)) (add_le_add (b2 _ _ _) (b2 _ _ _))).trans ?_
    refine le_of_eq ?_; ring
  have hcov : ∀ᵐ ω ∂T.P, ω ∈ {ω | Ct (T.rg (Typed.Nf (Xd δ h0 h1) τ 0) ω) z w} → ω ∈ F z w ∪ F w z := by
    filter_upwards [one z w, one w z, ae_geo hT h] with ω o1 o2 hG hω
    obtain ⟨ν, ν', hν, hν', hz, hw, hne, q, hq, hq'⟩ := (Ct_iff h).1 hω
    obtain ⟨μ, i, j, hij, hμ, hzi, hwj, hqi, hqj⟩ := contact h hG hν hz hν' hw hne hq hq'
    rcases nv_cases h0 h1 (τ μ) (hT.vt μ (Nat.zero_le _)) hμ hij with e | e
    · exact Or.inl (o1 μ i j ν q hij hμ hzi hwj hν hz hq hqi e)
    · exact Or.inr (o2 μ j i ν' q hij.symm hμ hwj hzi hν' hw hq' hqj e)
  refine (measure_mono_ae hcov).trans ((measure_union_le _ _).trans ((add_le_add (hF z w) (hF w z)).trans ?_))
  refine le_of_eq ?_; ring

end

/-- The tree of a phase system. -/
def tyT (p : Ps) (t : Ty) : Nd → Ty
  | [] => t
  | i :: ν => p.nx (tyT p t ν) i.1

def Ts (p : Ps) (t : Ty) : Tr := ⟨fun ν => p.St (tyT p t ν), p.yl t⟩

theorem tyT_vt {p : Ps} {t : Ty} (ht : p.Vt t) : ∀ ν, p.Vt (tyT p t ν)
  | [] => ht
  | _ :: ν => (tyT_vt ht ν).nx _

theorem Ts_vl (p : Ps) (t : Ty) : ∀ ν, (Ts p t).vl ν = p.yl (tyT p t ν)
  | [] => rfl
  | i :: _ => p.St_lr _ i

theorem Ts_ok {p : Ps} {t : Ty} (ht : p.Vt t) : (Ts p t).Ok (max p.a p.b) := fun ν => by
  rw [Ts_vl]; exact Ps.St_ok (tyT_vt ht ν)

theorem Ts_typed {p : Ps} {t : Ty} (ht : p.Vt t) : Typed (Ts p t) p (tyT p t) 0 :=
  ⟨fun _ _ => rfl, fun ν _ => tyT_vt ht ν, fun _ _ _ => rfl, fun ν _ => Ts_vl p t ν⟩

theorem Ts_ni {p : Ps} {t : Ty} (ht : p.Vt t) (ν : Nd) :
    ∀ᵐ c ∂((Ts p t).S ν).law, NI H (((Ts p t).S ν).reg c) := Ps.St_ni (tyT_vt ht ν)

section
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}

/-- **The closures of the cells of two points are equal or disjoint.** -/
theorem ct_zero (hR : Rgn P (2 * lm4) (2 * lm4) D m) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    P {ω | Ct (D ω) z w} = 0 := by
  have hl := lm4_pos
  have key : ∀ δ, 0 < δ → δ < lm4 → P {ω | Ct (D ω) z w} ≤ 8 * ENNReal.ofReal (δ / (2 * lm4)) := by
    intro δ h0 h1
    have ht : (Xd δ h0 h1).Vt ⟨.P, 0⟩ := Or.inl (Or.inl rfl)
    have hP := (Ts_ok ht).prob
    have hR' : Rgn (Ts (Xd δ h0 h1) ⟨.P, 0⟩).P (2 * lm4) (2 * lm4) _ _ :=
      (Ts_typed ht).rgn (Ts_ok ht) rfl (Ts_ni ht)
    rw [ct_law hR hR' (by linarith) (by linarith) (show 2 * lm4 ≤ 2 * lm4 + 2 * lm4 by linarith) hz hw]
    exact contact_le h0 h1 (Ts_typed ht) (Ts_ok ht) (Ts_ni ht) z w
  refine le_antisymm (ge_of_tendsto (f := fun δ => 8 * ENNReal.ofReal (δ / (2 * lm4)))
    (x := 𝓝[>] (0 : ℝ)) ?_ ?_) zero_le
  · have h1 : Tendsto (fun δ : ℝ => 8 * ENNReal.ofReal (δ / (2 * lm4))) (𝓝 0)
        (𝓝 (8 * ENNReal.ofReal (0 / (2 * lm4)))) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ((continuous_id.div_const _).tendsto 0))
        (Or.inr (by finiteness))
    rw [zero_div, ENNReal.ofReal_zero, mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT hl] with δ hδ using key δ hδ.1 hδ.2

end
end CriticalFK.P201
