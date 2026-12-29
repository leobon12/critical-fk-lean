import CriticalFK.P1687Class
import CriticalFK.P1645Equal

/-! P1687: a reading which is constant from some size on has no ring numbers, no source, and side minima which cancel. So the length after a bridge
is at no bounded distance from an early reading. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 P965 P1153 P1374 P1513 P1645 P1647
open P1680 (Parent Parts lowsAt Cancels lvVal val)
open P1681 (Word Piece evalW numSum Legit Clock Atom ringNum Reach ringLen ring_limits)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a : S12.Address} {v : S12.PrimaryNode} {h : ℕ}
  {e : MosaicTime → Prop}

/-- **The ring numbers of a constant reading cancel.** -/
theorem num_zero (S : P1681.Site p ω h m) {w : Word} (hw : ∀ a ∈ w, Clock h a.2)
    (hs : Seen false (fun j => p.finite j ω) p.scale h m n (fun j => evalW (p.finite j ω) (p.scale j) h m w)) :
    ∀ (N : ℕ) (l : List Piece), l.length ≤ N → (∀ a ∈ l, Legit p ω h n a) →
      Fixed (fun j => evalW (p.finite j ω) (p.scale j) h m w + numSum (p.finite j ω) (p.scale j) h m l) →
      ∀ᶠ j in atTop, numSum (p.finite j ω) (p.scale j) h m l = 0 := by
  have h0 := S.tame n _ hs
  have hP := S.ready.base.scale
  intro N
  induction N with
  | zero =>
    intro l hl _ _
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact .of_forall fun j => rfl
  | succ N ih =>
    intro l hl hleg hfix
    rcases l with _ | ⟨a₀, l'⟩
    · exact .of_forall fun j => rfl
    set l := a₀ :: l' with hlst
    have hmem : a₀ ∈ l := List.mem_cons_self
    have ha₀ := hleg a₀ hmem
    obtain ⟨lo, hi, k, ht⟩ := ha₀.2.1
    let Q : Piece → Prop := fun a => ∃ lo' hi', a.2.2.2 = .mark lo' hi' k
    set T := l.filter fun a => ¬ Q a with hT
    have hTleg : ∀ a ∈ T, Legit p ω h n a := fun a ha => hleg a (List.mem_filter.1 ha).1
    set E : ℤ := ((l.filter fun a => Q a).map fun a => a.1).sum with hE
    have hsum : ∀ j, numSum (p.finite j ω) (p.scale j) h m l =
        E * (ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 a₀.2.2.2 : ℤ) + numSum (p.finite j ω) (p.scale j) h m T := fun j => by
      rw [P1681.num_split _ _ Q l, P1681.num_const _ _ (ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 a₀.2.2.2 : ℤ) (l.filter fun a => Q a) fun a ha => ?_]
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      obtain ⟨lo', hi', h3⟩ := of_decide_eq_true h2
      exact_mod_cast S.same ha₀ (hleg a h1) ht h3 j
    by_cases hE0 : E = 0
    · have hlen : T.length ≤ N := by
        have h1 : T.length < l.length := by
          refine List.length_filter_lt_length_iff_exists.2 ⟨a₀, hmem, ?_⟩
          simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
          exact ⟨lo, hi, ht⟩
        omega
      simp only [hsum, hE0, zero_mul, zero_add] at hfix ⊢
      exact ih T hlen hTleg hfix
    exfalso
    obtain ⟨c0, hc0⟩ := h0.limit hP
    obtain ⟨L, hL1, hL2⟩ := S.sum T hTleg
    obtain ⟨⟨r, hr, hc, -⟩, -, -⟩ := id ha₀
    obtain ⟨y, hy, hy1, hy2⟩ := ring_limits S.ready S.slice S.legal hr hc
    obtain ⟨t0, t1, t2⟩ := S.times ha₀
    have hlim : Tendsto (fun j => ((evalW (p.finite j ω) (p.scale j) h m w + numSum (p.finite j ω) (p.scale j) h m l : ℤ) : ℝ) / p.scale j) atTop
        (𝓝 (c0 + L + E * (y * mosaicTime m a₀.2.2.2))) :=
      ((hc0.add hL1).add ((hy2 a₀.2.1 a₀.2.2.2 t0 t1).const_mul (E : ℝ))).congr fun j => by rw [hsum]; push_cast; ring
    have hz : c0 + L + E * (y * mosaicTime m a₀.2.2.2) = 0 := tendsto_nhds_unique hlim (fixed_limit hP hfix)
    obtain ⟨η, hη, hη'⟩ := exists_rat_btwn hy
    refine S.free w (T.map fun a => (a.1, a.2.2)) E a₀.2.2.1 lo hi k η (fun a ha => ?_) (fun a ha => ?_) hE0 (t2 lo hi k ht) (by exact_mod_cast hη) ⟨?_, ?_⟩
    · have h1 := hw a ha
      obtain ⟨e, a⟩ := a
      cases a with
      | low n t u s => exact ⟨S.clock ha₀ ht h1.1, S.clock ha₀ ht h1.2⟩
      | _ => trivial
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      have h2 := of_decide_eq_true (List.mem_filter.1 ha').2
      exact fun lo' hi' h3 => h2 ⟨lo', hi', h3⟩
    · rw [← hz]
      refine ((hc0.add hL2).add ((hy1.mul_const (mosaicTime m a₀.2.2.2)).const_mul (E : ℝ))).congr fun j => ?_
      rw [ht]; unfold P1681.rest; ring
    · exact (hy1.eventually (lt_mem_nhds hη')).mono fun j hj => hj.le

/-- The limit of a side minimum. -/
abbrev lim (h : ℕ) (m : MosaicMarks) (v : S12.PrimaryNode) (s : F14.Side) (t u : MosaicTime) : ℝ := limLow h m (path v) s t u

/-- **The parts of a constant reading cancel.** -/
theorem strict (S : P1680.Site p ω h m) (S' : P1681.Site p ω h m) {y w l c f r} (D : Dec p ω h m n y w l c f r) (hy : Fixed y)
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) :
    (f = 0 ∨ ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) ∧
    ∃ d : ℤ, Cancels (fun k => (c.get k).2.1) (fun k => (c.get k).1) (fun k => lim h m v (c.get k).2.1 (c.get k).2.2.1 (c.get k).2.2.2)
      (fun s => sideVal (path v) s 0) d := by
  have hP := S.ready.base.scale
  have hfix : Fixed (fun j => evalW (p.finite j ω) (p.scale j) h m w + numSum (p.finite j ω) (p.scale j) h m l) := by
    obtain ⟨d, hd⟩ := hy
    exact ⟨d, by filter_upwards [hd, D.eq] with j q1 q2; rw [← q2, q1]⟩
  have h0 := num_zero S' D.clock D.seen l.length l le_rfl D.legit hfix
  have hw : Fixed fun j => evalW (p.finite j ω) (p.scale j) h m w := by
    obtain ⟨d, hd⟩ := hfix
    exact ⟨d, by filter_upwards [hd, h0] with j q1 q2; rwa [q2, add_zero] at q1⟩
  obtain ⟨s, b, rfl⟩ : ∃ s b, a = S48.sideAddress s b := ⟨_, _, (P661.sideAddress_sideOf a).symm⟩
  have P := D.parts
  obtain ⟨C, h1, h2⟩ := P1680.rest_code S (fun b' _ => P1680.has_code S s _ b' rfl) hf P
  obtain ⟨v', hv', hg⟩ := P964.present S.ready.conv.good (S48.sideAddress s b)
  cases hv.symm.trans hv'
  obtain ⟨f', h4, h3⟩ : ∃ f' : ℤ, ((f' = 0 ∧ ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) ∨ f' = f) ∧
      Tendsto (fun j => ((lowsAt p ω h m n c j + f * sourceAt (p.finite j ω) n : ℤ) : ℝ) / p.scale j) atTop
        (𝓝 (lvVal h m (pathAt (p.limit ω) (S48.sideAddress s b)) ((p.limit ω).sources (Encodable.encode (S48.sideAddress s b))) (c, f'))) := by
    have k1 := P1680.lows_lim S hv hf c P.cuts
    rw [(P1680.pathAt_eq hv).1]
    rcases P1680.source_lim S hv hf with k2 | k2
    · refine ⟨0, .inl ⟨rfl, k2⟩, ?_⟩
      refine (k1.congr' (k2.mono fun j hj => by simp [hj])).trans_eq ?_
      simp [lvVal]
    · refine ⟨f, .inr rfl, ?_⟩
      refine ((k1.add (k2.const_mul (f : ℝ))).congr fun j => by push_cast; ring).trans_eq ?_
      simp only [lvVal, mul_assoc]
  have lim := (h3.add h2).congr' (f₂ := fun j => (evalW (p.finite j ω) (p.scale j) h m w : ℝ) / p.scale j)
    (P.eq.mono fun j hj => by simp only [hj]; push_cast; ring)
  have h5 := tendsto_nhds_unique lim (fixed_limit hP hw)
  obtain ⟨e1, e2⟩ := P1680.pathAt_eq hv
  have hl : 0 < tot (path v) 0 := hg.start
  have E := S.elim s b (c, f') C h1
  rw [e1, e2] at E
  obtain ⟨hf0, d, -, h6⟩ := E hl (fun k => ⟨(S.lows n _ v hv hf).1 _ (P.cuts _ (List.get_mem c k)).1, (S.lows n _ v hv hf).1 _ (P.cuts _ (List.get_mem c k)).2⟩)
    (by rw [e1] at h5; exact h5)
  have hf0 : f' = 0 := hf0
  refine ⟨?_, d, h6⟩
  rcases h4 with ⟨-, h4⟩ | h4
  · exact .inr h4
  · exact .inl (h4.symm.trans hf0)

end CriticalFK.P1687
