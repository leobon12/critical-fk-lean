import CriticalFK.P1396Record

/-! P1396: the first run which consumes a slot near the target, and which does not start near it,
is a run in the polygon of the target, and it has a strict descending record at the depth of the
target up to the distance of the consumed slot (p. 184). -/
noncomputable section
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1396
open I01 F14 S19 P587 P580 S20

variable (J : S08.Filling) (seed : ℕ → Option ℕ) (c : ℕ → List Bool)

/-- Rotated position in a polygon. -/
lemma rot_shift {F a slot s b : ℕ} (hslot : slot < F)
    (hb : b = (a+s) % F ∨ b = (a+s*(F-1)) % F)
    (hf : ∀ s' ≤ s, (a+s') % F ≠ slot) (hg : ∀ s' ≤ s, (a+s'*(F-1)) % F ≠ slot) :
    0 < (b+F-slot) % F ∧ 0 < (a+F-slot) % F ∧
      |(((b+F-slot) % F : ℕ) : ℤ) - ((a+F-slot) % F : ℕ)| ≤ s := by
  have hF0 : 0 < F := by omega
  have hbF : b < F := by rcases hb with h | h <;> rw [h] <;> exact Nat.mod_lt _ hF0
  obtain ⟨l,hl⟩ : ∃ l, l = (a+F-slot) % F := ⟨_,rfl⟩
  obtain ⟨m,hm⟩ : ∃ m, m = (b+F-slot) % F := ⟨_,rfl⟩
  have hlF : l < F := hl ▸ Nat.mod_lt _ hF0
  have hmF : m < F := hm ▸ Nat.mod_lt _ hF0
  have cl : (l : ZMod F) = a - slot := by rw [hl, rot_cast hslot]
  have cm : (m : ZMod F) = b - slot := by rw [hm, rot_cast hslot]
  have hl0 : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · exfalso
      refine hf 0 (Nat.zero_le _) (slot_eq hslot ?_).symm
      rw [h, Nat.cast_zero] at cl
      rw [add_zero]; exact (sub_eq_zero.1 cl.symm).symm
    · exact h
  -- no wrap upwards
  have hup : l + s < F := by
    by_contra hn
    refine hf (F-l) (by omega) (slot_eq hslot ?_).symm
    rw [Nat.cast_add, Nat.cast_sub hlF.le, ZMod.natCast_self, cl]; ring
  have hdn : s < l := by
    by_contra hn
    refine hg l (by omega) (slot_eq hslot ?_).symm
    rw [cast_pred hF0, cl]; ring
  rw [← hl, ← hm]
  rcases hb with h | h
  · have h1 : m = (l+s) % F := slot_eq hmF (by
      rw [cm, h, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, cl]; ring)
    rw [Nat.mod_eq_of_lt hup] at h1
    refine ⟨by omega,hl0,?_⟩
    rw [h1]; push_cast; rw [abs_of_nonneg (by omega)]; omega
  · have h1 : m = (l-s) % F := slot_eq hmF (by
      rw [cm, h, ZMod.natCast_mod, cast_pred hF0, Nat.cast_sub hdn.le, cl]; ring)
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    refine ⟨by omega,hl0,?_⟩
    rw [h1, Nat.cast_sub hdn.le, abs_of_nonpos (by omega)]; omega

lemma rot_back {F a slot : ℕ} (ha : a < F) (hslot : slot < F) (h : 0 < (a+F-slot) % F) :
    (((slot+F-a) % F : ℕ) : ℤ) = F - ((a+F-slot) % F : ℕ) := by
  rw [rot_lt hslot ha]
  rw [rot_lt ha hslot] at h ⊢
  split_ifs at h ⊢ <;> omega

theorem run_record {k y x M : ℕ} (hy : y < J.1) (hx : x < J.1)
    (hU : ∀ k' < k, ∀ x < J.1, ((polygonsBefore J seed c k').place x).isSome →
      (polygonsBefore J seed c (k'+1)).place x = none → (M:ℝ) < cyclicSeparation J.1 y x)
    (hseed : ∀ x₀, seed k = some x₀ → (M:ℝ) < cyclicSeparation J.1 y x₀)
    (hin : ((polygonsBefore J seed c k).place x).isSome)
    (hout : (polygonsBefore J seed c (k+1)).place x = none)
    (hM : cyclicSeparation J.1 y x ≤ M) :
    ∃ (q : HelperRun) (a : ℕ), helperRun J seed c k = some q ∧
      (polygonsBefore J seed c k).place y = some (q.key,a) ∧
      ∀ tail, ∃ (i : Fin 2) (v : ℕ), (0 < v ∧ v ≤ q.trace.steps.length ∧
          ∀ w < v, q.path tail v i < q.path tail w i) ∧
        |((-q.path tail v i : ℤ) : ℝ) - ((if i = 0 then (a+q.filling.1-q.slot) % q.filling.1
          else (q.slot+q.filling.1-a) % q.filling.1 : ℕ) : ℝ)| ≤ cyclicSeparation J.1 y x + 1 := by
  have hG := good_before J seed c k
  have hUn := untouched_of J seed c hy hU
  have hys : ((polygonsBefore J seed c k).place y).isSome := by
    have := (hUn 0 (Nat.zero_le _)).1
    rwa [add_zero, Nat.mod_eq_of_lt hy] at this
  obtain ⟨⟨key,a⟩,hya⟩ := Option.isSome_iff_exists.1 hys
  obtain ⟨⟨key',b⟩,hxb⟩ := Option.isSome_iff_exists.1 hin
  obtain ⟨F,hF,haF⟩ := hG.bound _ _ hya
  dsimp only at hF haF
  obtain ⟨s,hs,_,-,hxs⟩ := sep_exact hy hx
  have hsM : s ≤ M := by exact_mod_cast hs.le.trans hM
  have hA := arc J seed c hy hF hya hUn
  have hxb' : key' = key ∧ (b = (a+s) % F.1 ∨ b = (a+s*(F.1-1)) % F.1) := by
    rcases hxs with ⟨h,-⟩ | ⟨h,-⟩
    · have := (hA s hsM).1
      rw [← h, hxb] at this
      obtain ⟨h1,h2⟩ := Prod.ext_iff.1 (Option.some.inj this)
      exact ⟨h1,Or.inl h2⟩
    · have := (hA s hsM).2
      rw [← h, hxb] at this
      obtain ⟨h1,h2⟩ := Prod.ext_iff.1 (Option.some.inj this)
      exact ⟨h1,Or.inr h2⟩
  obtain ⟨rfl,hbs⟩ := hxb'
  cases hr : (polygonsBefore J seed c k).run (seed k) (c k) with
  | none =>
    simp only [polygonsBefore, hr] at hout
    rw [hout] at hxb; exact absurd hxb (by simp)
  | some q =>
    simp only [polygonsBefore, hr, PolygonState.after, hxb, Option.bind_some] at hout
    have hk : key' = q.key := by
      by_contra h
      rw [ite_eq_right h] at hout; exact absurd hout (by simp)
    rw [ite_eq_left hk, Option.map_eq_none_iff] at hout
    subst hk
    obtain ⟨hqF,hT⟩ := P574.run_some hr
    rw [hF] at hqF
    obtain rfl := Option.some.inj hqF
    obtain ⟨x₀,hx₀,hplace⟩ := run_from hr
    have hslot : q.slot < q.filling.1 := by
      obtain ⟨F',f1,f2⟩ := hG.bound _ _ hplace
      dsimp only at f1 f2
      rw [hF] at f1; rw [Option.some.inj f1]; exact f2
    have hfar := hseed _ hx₀
    have hne : ∀ s' ≤ s, (a+s') % q.filling.1 ≠ q.slot ∧ (a+s'*(q.filling.1-1)) % q.filling.1 ≠ q.slot := by
      intro s' hs'
      have hs'' : (s':ℝ) ≤ M := by exact_mod_cast hs'.trans hsM
      obtain ⟨g1,g2⟩ := hA s' (hs'.trans hsM)
      constructor <;> intro h
      · rw [h] at g1
        have := hG.inj _ _ _ hplace g1
        exact absurd ((sep_le hy (Or.inl this)).trans hs'') (not_le.2 hfar)
      · rw [h] at g2
        have := hG.inj _ _ _ hplace g2
        exact absurd ((sep_le hy (Or.inr this)).trans hs'') (not_le.2 hfar)
    obtain ⟨p1,p2,p3⟩ := rot_shift hslot hbs (fun s' h => (hne s' h).1) (fun s' h => (hne s' h).2)
    refine ⟨q,a,hr,hya,fun tail => ?_⟩
    obtain ⟨i,v,v1,v2,v3,v4,v5⟩ := consumed_record _ _ (segment_valid hT) _ p1
      (Nat.mod_lt _ (by omega)) hout
    rw [List.length_map] at v2
    have hpath : ∀ u ≤ q.trace.steps.length, q.path tail (u:ℤ) i =
        wpath (q.trace.steps.map Prod.fst) u i := fun u hu => by
      rw [run_path q tail hu, trace_path_nat]; rfl
    refine ⟨i,v,⟨v1,v2,fun w hw => ?_⟩,?_⟩
    · rw [hpath v v2, hpath w (by omega)]
      have := v3 w hw
      omega
    · rw [hpath v v2, ← hs]
      have hd : |(-wpath (q.trace.steps.map Prod.fst) v i) - ((if i = 0 then
          (a+q.filling.1-q.slot) % q.filling.1 else (q.slot+q.filling.1-a) % q.filling.1 : ℕ) : ℤ)| ≤
          (s:ℤ) + 1 := by
        have hback := rot_back haF hslot p2
        obtain ⟨e1,e2⟩ := abs_le.1 p3
        rw [abs_le]
        unfold depth at v4 v5
        split_ifs at v4 v5 ⊢ <;> constructor <;> omega
      have hd' := (Int.cast_le (R := ℝ)).2 hd
      push_cast at hd' ⊢
      exact hd'

end CriticalFK.P1396
