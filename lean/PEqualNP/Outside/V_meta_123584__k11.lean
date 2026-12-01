import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123584__k11

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 144
def M60 : ℕ := ((281474976710655 * 2^48 + 281474976710655) * 2^48 + 281474976710655)
def P60 : ℕ := ((281474976710656 * 2^48 + 0) * 2^48 + 0)
def M2 : ℕ := ((281474976710655 * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^144 + ((281474976710655 * 2^48 + 281474976710655) * 2^48 + 281474976710655)
def NGOAL : ℕ := ((281474976710655 * 2^48 + 281474976710655) * 2^48 + 281474976710655) * 2^144
def NT : Bool := true

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

end CircP

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [13, 5]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [18, 16]⟩, ⟨.or, [19, 17]⟩], 20⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1, passed.2⟩

def samplePairs : List (Fin 5 × Fin 5) := [(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,1),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(0,0),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,1),(2,3),(2,4),(3,3),(3,4),(4,0),(4,1),(4,2),(4,4),(0,0),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,1),(2,3),(2,4),(3,3),(3,4),(4,0),(4,1),(4,2),(4,4),(0,0),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,1),(2,3),(2,4),(3,3),(3,4),(4,0),(4,1),(4,2),(4,4),(0,0),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,1),(2,3),(2,4),(3,3),(3,4),(4,0),(4,1),(4,2),(4,4),(0,0),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,1),(2,3),(2,4),(3,3),(3,4),(4,0),(4,1),(4,2),(4,4),(0,0),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,1),(2,3),(2,4),(3,3),(3,4),(4,0),(4,1),(4,2),(4,4),(0,0),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,1),(2,3),(2,4),(3,3),(3,4),(4,0),(4,1),(4,2),(4,4),(0,0),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,1),(2,3),(2,4),(3,3),(3,4),(4,0),(4,1),(4,2),(4,4),(0,0),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,1),(2,3),(2,4),(3,3),(3,4),(4,0),(4,1),(4,2),(4,4)]
def sampleInputs : List (List Bool) := samplePairs.map oneRow

def inputCodes : List ℕ := [
  ((64425492495 * 2^48 + 64425492495) * 2^48 + 64425492495) * 2^144 + 65535,
  ((481043677296 * 2^48 + 481043677296) * 2^48 + 481043677296) * 2^144 + 281474976645120,
  ((3848349418368 * 2^48 + 3848349418368) * 2^48 + 3848349418368) * 2^144 + (4294967295 * 2^48 + 0),
  ((5652263208228 * 2^48 + 5652263208228) * 2^48 + 5652263208228) * 2^144 + ((281470681743360 * 2^48 + 0) * 2^48 + 0),
  ((13194340862976 * 2^48 + 13194340862976) * 2^48 + 13194340862976) * 2^144 + ((4294967295 * 2^48 + 281470681743360) * 2^48 + 0),
  ((17596749516801 * 2^48 + 17596749516801) * 2^48 + 17596749516801) * 2^144 + (281470681808895 * 2^48 + 4294901760),
  ((35734673170560 * 2^48 + 35734673170560) * 2^48 + 35734673170560) * 2^144 + ((65535 * 2^48 + 0) * 2^48 + 281470681808895),
  ((70447128526866 * 2^48 + 70447128526866) * 2^48 + 70447128526866) * 2^144 + ((4294901760 * 2^48 + 4294901760) * 2^48 + 0),
  ((152044162288200 * 2^48 + 152044162288200) * 2^48 + 152044162288200) * 2^144 + 0,
  ((263886817259520 * 2^48 + 263886817259520) * 2^48 + 263886817259520) * 2^144 + ((281470681743360 * 2^48 + 0) * 2^48 + 0)]

def eligibleStart (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (10 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 10 then disjPair l else true)
def initialStates : List (List ℕ) := inputCodes.sublists.filter eligibleStart

lemma sampleCount : sampleInputs.length = 2 * P := by decide +kernel
lemma inputWidth : ∀ w ∈ sampleInputs, w.length = 10 := by decide +kernel
lemma codesDistinct : inputCodes.Nodup := by decide +kernel
lemma codesCover : (List.range 10).all (fun i =>
    let x := beh sampleInputs i
    Nat.beq x 0 || Nat.beq x M2 || inputCodes.contains x) = true := by decide +kernel
lemma sampleTarget : enc (samplePairs.map (fun p => (8623202 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

def separatesAt (w p n : ℕ) : Prop := w.testBit p = true ∧ w.testBit n = false

def uniqueAt (s : Finset ℕ) (x p n : ℕ) : Prop :=
  ∀ w ∈ s, separatesAt w p n → w = x

lemma sepGate (p n a b z : ℕ) (hz : z ∈ bopP a b) (h : separatesAt z p n) :
    separatesAt a p n ∨ separatesAt b p n := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert h <;>
    simp only [separatesAt, Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit n <;> cases b.testBit p <;> cases b.testBit n <;> simp

lemma forceInTight {s : Finset ℕ} {k x p n : ℕ} (h : live bopP uopP M60 k s)
    (hc : s.card = k+1) (hg : separatesAt M60 p n) (hu : uniqueAt s x p n) :
    separatesAt x p n := by
  obtain ⟨w, hw, hsep⟩ := live_tight (fun w => separatesAt w p n) hg (sepGate p n) h hc
  rwa [← hu w hw hsep]

def afterGate (a b z w : ℕ) : ℕ := if w = a ∨ w = b then z else w

lemma afterMem {r : Finset ℕ} {a b z x : ℕ} (hx : x ∈ insert a (insert b r)) :
    afterGate a b z x ∈ insert z r := by
  by_cases h : x = a ∨ x = b
  · simp [afterGate,h]
  · simp only [Finset.mem_insert] at hx
    simpa [afterGate,h] using Or.inr (b := x ∈ r) (a := x = z) (by tauto)

lemma afterUnique {r : Finset ℕ} {a b z x p n : ℕ} (ha : a ∉ r) (hb : b ∉ r)
    (hz : z ∈ bopP a b) (hu : uniqueAt (insert a (insert b r)) x p n) :
    uniqueAt (insert z r) (afterGate a b z x) p n := by
  intro v hv hsep
  rcases Finset.mem_insert.mp hv with rfl | hv
  · rcases sepGate p n a b v hz hsep with h | h
    · have he := hu a (by simp) h
      simp [afterGate, ← he]
    · have he := hu b (by simp) h
      simp [afterGate, ← he]
  · have he := hu v (by simp [hv]) hsep
    subst x
    have h : ¬(v = a ∨ v = b) := by rintro (rfl | rfl) <;> contradiction
    simp [afterGate,h]

lemma afterCoincide {a b z x y : ℕ} (x0 : x ≠ z) (y0 : y ≠ z) (hxy : x ≠ y)
    (eqv : afterGate a b z x = afterGate a b z y) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases hx : x = a ∨ x = b <;> by_cases hy : y = a ∨ y = b <;>
    simp only [afterGate, hx, hy, ite_true, ite_false] at eqv <;> grind

lemma crossingBlock (p pa pb n na nb : ℕ)
    (ga : separatesAt M60 p na) (gb : separatesAt M60 p nb)
    (gc : separatesAt M60 pa n) (gd : separatesAt M60 pb n) :
    ∀ (k : ℕ) (s : Finset ℕ) (x y : ℕ), live bopP uopP M60 k s → s.card = k+1 →
      x ∈ s → y ∈ s → x ≠ y →
      uniqueAt s x p na → uniqueAt s y p nb → uniqueAt s x pa n → uniqueAt s y pb n → False := by
  intro k
  induction k with
  | zero =>
    intro s x y h _ hx hy hn _ _ _ _
    change s = {M60} at h
    rw [h, Finset.mem_singleton] at hx hy
    exact hn (hx.trans hy.symm)
  | succ k ih =>
    intro s x y h hc hx hy hn xa yb xc yd
    have original := h
    rcases h with skip | ⟨a, _, b, _, _, z, hz, hout, r, hs, tail⟩ | ⟨a, _, z, _, hout, r, hs, tail⟩
    · have ht := live_card skip
      omega
    · subst s
      have zr : z ∉ r := fun hm => hout (by simp [hm])
      have ht := live_card tail
      have hr := Finset.card_insert_le a (insert b r)
      have hr' := Finset.card_insert_le b r
      rw [Finset.card_insert_of_notMem zr] at ht
      have hnew : (insert z r).card = k + 1 := by rw [Finset.card_insert_of_notMem zr]; omega
      have an : a ∉ r := by
        intro ha
        have ai : a ∈ insert b r := by simp [ha]
        rw [Finset.insert_eq_of_mem ai] at hc
        omega
      have bn : b ∉ r := by
        intro hb
        rw [Finset.insert_eq_of_mem hb] at hc
        have hh := Finset.card_insert_le a r
        omega
      have hxa := afterUnique an bn hz xa
      have hyb := afterUnique an bn hz yb
      have hxc := afterUnique an bn hz xc
      have hyd := afterUnique an bn hz yd
      by_cases he : afterGate a b z x = afterGate a b z y
      · have se : (x=a ∧ y=b) ∨ (x=b ∧ y=a) :=
          afterCoincide (a := a) (b := b) (z := z) (x := x) (y := y) (fun e => hout (e ▸ hx)) (fun e => hout (e ▸ hy)) hn he
        have binary : z = x &&& y ∨ z = x ||| y := by
          simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases se with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact hz.1
          · simpa only [Nat.and_comm, Nat.or_comm] using hz.1
        have ex : afterGate a b z x = z := by
          rcases se with ⟨h,_⟩ | ⟨h,_⟩ <;> simp [afterGate,h]
        have yv : y.testBit p = true := (forceInTight original hc gb yb).1
        have yn : y.testBit n = false := (forceInTight original hc gd yd).2
        have za := forceInTight tail hnew ga hxa
        have zc := forceInTight tail hnew gc hxc
        rw [ex] at za zc
        rcases binary with andGate | orGate
        · have ha := zc.1
          rw [andGate,Nat.testBit_land,Bool.and_eq_true] at ha
          exact hn (xc y hy ⟨ha.2,yn⟩).symm
        · have hb := za.2
          rw [orGate,Nat.testBit_lor,Bool.or_eq_false_iff] at hb
          exact hn (xa y hy ⟨yv,hb.2⟩).symm
      · exact ih _ _ _ tail hnew (afterMem hx) (afterMem hy) he hxa hyb hxc hyd
    · subst s
      have zr : z ∉ r := fun hm => hout (by simp [hm])
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem zr] at ht
      have hh := Finset.card_insert_le a r
      omega

structure Crossing where
  x : ℕ
  y : ℕ
  p : ℕ
  pa : ℕ
  pb : ℕ
  n : ℕ
  na : ℕ
  nb : ℕ

def sepBool (w p n : ℕ) : Bool := w.testBit p && !(w.testBit n)
def onlyBool (ws : List ℕ) (x p n : ℕ) : Bool :=
  ws.all (fun w => w == x || !(sepBool w p n))

lemma sepBool_true {w p n : ℕ} (h : sepBool w p n = true) : separatesAt w p n := by
  simpa only [sepBool, separatesAt, Bool.and_eq_true, Bool.not_eq_true'] using h

lemma onlyBool_true {ws : List ℕ} {x p n : ℕ} (h : onlyBool ws x p n = true) :
    uniqueAt ws.toFinset x p n := by
  intro w hw sep
  have ok := List.all_eq_true.mp h w (List.mem_toFinset.mp hw)
  have sep' : sepBool w p n = true := by simp [sepBool, sep.1, sep.2]
  simpa [sep'] using ok

def validCross (ws : List ℕ) (c : Crossing) : Bool :=
  ws.contains c.x && ws.contains c.y && !(c.x == c.y) &&
  sepBool M60 c.p c.na && sepBool M60 c.p c.nb &&
  sepBool M60 c.pa c.n && sepBool M60 c.pb c.n &&
  onlyBool ws c.x c.p c.na && onlyBool ws c.y c.p c.nb &&
  onlyBool ws c.x c.pa c.n && onlyBool ws c.y c.pb c.n

lemma validCross_sound {ws : List ℕ} {c : Crossing} {k : ℕ} (nd : ws.Nodup)
    (tight : ws.length = k+1) (h : validCross ws c = true) :
    ¬ live bopP uopP M60 k ws.toFinset := by
  intro hl
  simp only [validCross,Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,hne⟩,ga⟩,gb⟩,gc⟩,gd⟩,xa⟩,yb⟩,xc⟩,yd⟩ := h
  exact crossingBlock c.p c.pa c.pb c.n c.na c.nb (sepBool_true ga) (sepBool_true gb)
    (sepBool_true gc) (sepBool_true gd) k _ c.x c.y hl
    (by simpa only [List.toFinset_card_of_nodup nd] using tight)
    (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) hne
    (onlyBool_true xa) (onlyBool_true yb) (onlyBool_true xc) (onlyBool_true yd)

structure SeparationProfile where
  wire : ℕ
  bits : ℕ
  rows : ℕ
  cols : ℕ

def rowStarts : ℕ := ((4295032833 * 2^48 + 4295032833) * 2^48 + 4295032833)

def makeProfile (w u : ℕ) : SeparationProfile :=
  let a := u ||| (u >>> 1)
  let b := a ||| (a >>> 2)
  let c := b ||| (b >>> 4)
  let rows := (c ||| (c >>> 8)) &&& rowStarts
  let a := u ||| (u >>> 16)
  let b := a ||| (a >>> 32)
  let c := b ||| (b >>> 64)
  let cols := (c ||| (c >>> 128)) &&& 65535
  ⟨w,u,rows,cols⟩

def profiles : List ℕ → ℕ → List SeparationProfile
  | [], _ => []
  | w::rest, prev =>
    let bits := nsep0 w
    let u := bits &&& (M60 ^^^ (prev ||| ncuts false rest))
    let next := profiles rest (prev ||| bits)
    if u == 0 then next else makeProfile w u :: next

def findPartner (x : SeparationProfile) : List SeparationProfile → Option Crossing
  | [] => none
  | y::rest =>
    let rows := x.rows &&& y.rows
    let cols := x.cols &&& y.cols
    if rows == 0 || cols == 0 then findPartner x rest else
    let p := rows.log2
    let col := cols.log2
    let column := rowStarts <<< col
    some ⟨x.wire, y.wire, p, (x.bits &&& column).log2 - col,
      (y.bits &&& column).log2 - col, P + col,
      P + ((x.bits >>> p) &&& 65535).log2, P + ((y.bits >>> p) &&& 65535).log2⟩

def findCross : List SeparationProfile → Option Crossing
  | [] => none
  | x::rest => match findPartner x rest with
    | some c => some c
    | none => findCross rest

def blocked (k : ℕ) (ws : List ℕ) : Bool :=
  if ws.length == k+1 then
    match findCross (profiles ws 0) with
    | none => false
    | some c => validCross ws c
  else false

lemma blocked_sound {k : ℕ} {ws : List ℕ} (nd : ws.Nodup) (h : blocked k ws = true) :
    ¬ live bopP uopP M60 k ws.toFinset := by
  unfold blocked at h
  split at h
  next tight =>
    cases hc : findCross (profiles ws 0) with
    | none => simp [hc] at h
    | some c => exact validCross_sound nd (beq_iff_eq.mp tight) (by simpa [hc] using h)
  next => contradiction

def boundedSearch : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | 1, ws => reach1 ws
  | k+2, ws =>
    if blocked (k+2) ws then false else stepF (k+1) (boundedSearch (k+1)) ws

theorem boundedSearch_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    boundedSearch k ws = true := by
  intro k
  induction k with
  | zero => intro ws nd h; simpa [boundedSearch,nopt] using nopt_complete 0 ws nd h
  | succ k ih =>
    cases k with
    | zero => exact fun ws nd h => reach1_complete nd h
    | succ k =>
      intro ws nd h
      have hb : blocked (k+2) ws = false := by
        cases hc : blocked (k+2) ws
        · rfl
        · exact (blocked_sound nd hc h).elim
      simp only [boundedSearch, hb, Bool.false_eq_true, ↓reduceIte, stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right
        obtain ⟨c,hc,hnd,hcl⟩ := step_kidsL nd h hg
        exact List.any_eq_true.mpr ⟨c,hc,ih c hnd hcl⟩

theorem fromChildren (k : ℕ) (s : List ℕ) (hg : (s == [M60]) = false)
    (hc : (kidsL (k+1) s).all (fun c => !(boundedSearch (k+1) c)) = true) :
    (!(boundedSearch (k+2) s)) = true := by
  simp only [boundedSearch]
  split
  · rfl
  · rw [stepF_eq,hg,Bool.false_or]
    cases h : (kidsL (k+1) s).any (boundedSearch (k+1))
    · rfl
    · obtain ⟨t,ht,hy⟩ := List.any_eq_true.mp h
      have no := List.all_eq_true.mp hc t ht
      simp [hy] at no

def signal0 : ℕ := ((64425492495 * 2^48 + 64425492495) * 2^48 + 64425492495) * 2^144 + 65535

def signal1 : ℕ := ((481043677296 * 2^48 + 481043677296) * 2^48 + 481043677296) * 2^144 + 281474976645120

def signal2 : ℕ := ((3848349418368 * 2^48 + 3848349418368) * 2^48 + 3848349418368) * 2^144 + (4294967295 * 2^48 + 0)

def signal3 : ℕ := ((5652263208228 * 2^48 + 5652263208228) * 2^48 + 5652263208228) * 2^144 + ((281470681743360 * 2^48 + 0) * 2^48 + 0)

def signal4 : ℕ := ((13194340862976 * 2^48 + 13194340862976) * 2^48 + 13194340862976) * 2^144 + ((4294967295 * 2^48 + 281470681743360) * 2^48 + 0)

def signal5 : ℕ := ((17596749516801 * 2^48 + 17596749516801) * 2^48 + 17596749516801) * 2^144 + (281470681808895 * 2^48 + 4294901760)

def signal6 : ℕ := ((35734673170560 * 2^48 + 35734673170560) * 2^48 + 35734673170560) * 2^144 + ((65535 * 2^48 + 0) * 2^48 + 281470681808895)

def signal7 : ℕ := ((70447128526866 * 2^48 + 70447128526866) * 2^48 + 70447128526866) * 2^144 + ((4294901760 * 2^48 + 4294901760) * 2^48 + 0)

def signal8 : ℕ := ((152044162288200 * 2^48 + 152044162288200) * 2^48 + 152044162288200) * 2^144 + 0

def signal9 : ℕ := ((263886817259520 * 2^48 + 263886817259520) * 2^48 + 263886817259520) * 2^144 + ((281470681743360 * 2^48 + 0) * 2^48 + 0)

def start0 : List ℕ := [signal0,signal1,signal2,signal3,signal4,signal5,signal6,signal7]

def start1 : List ℕ := [signal0,signal1,signal2,signal3,signal4,signal5,signal6,signal8]

def start2 : List ℕ := [signal0,signal1,signal2,signal3,signal4,signal5,signal7,signal8]

def start3 : List ℕ := [signal0,signal1,signal2,signal3,signal4,signal6,signal7,signal8]

def start4 : List ℕ := [signal0,signal1,signal2,signal4,signal5,signal6,signal7,signal8]

def start5 : List ℕ := [signal0,signal1,signal2,signal3,signal4,signal5,signal6,signal7,signal8]

def start6 : List ℕ := [signal0,signal1,signal2,signal3,signal5,signal6,signal7,signal9]

def start7 : List ℕ := [signal0,signal1,signal3,signal4,signal5,signal6,signal7,signal9]

def start8 : List ℕ := [signal0,signal2,signal3,signal4,signal5,signal6,signal7,signal9]

def start9 : List ℕ := [signal1,signal2,signal3,signal4,signal5,signal6,signal7,signal9]

def start10 : List ℕ := [signal0,signal1,signal2,signal3,signal4,signal5,signal6,signal7,signal9]

def start11 : List ℕ := [signal0,signal1,signal2,signal3,signal5,signal6,signal8,signal9]

def start12 : List ℕ := [signal0,signal1,signal3,signal4,signal5,signal6,signal8,signal9]

def start13 : List ℕ := [signal0,signal2,signal3,signal4,signal5,signal6,signal8,signal9]

def start14 : List ℕ := [signal1,signal2,signal3,signal4,signal5,signal6,signal8,signal9]

def start15 : List ℕ := [signal0,signal1,signal2,signal3,signal4,signal5,signal6,signal8,signal9]

def start16 : List ℕ := [signal0,signal1,signal2,signal3,signal5,signal7,signal8,signal9]

def start17 : List ℕ := [signal0,signal1,signal3,signal4,signal5,signal7,signal8,signal9]

def start18 : List ℕ := [signal0,signal2,signal3,signal4,signal5,signal7,signal8,signal9]

def start19 : List ℕ := [signal1,signal2,signal3,signal4,signal5,signal7,signal8,signal9]

def start20 : List ℕ := [signal0,signal1,signal2,signal3,signal4,signal5,signal7,signal8,signal9]

def start21 : List ℕ := [signal0,signal1,signal2,signal3,signal6,signal7,signal8,signal9]

def start22 : List ℕ := [signal0,signal1,signal3,signal4,signal6,signal7,signal8,signal9]

def start23 : List ℕ := [signal0,signal2,signal3,signal4,signal6,signal7,signal8,signal9]

def start24 : List ℕ := [signal1,signal2,signal3,signal4,signal6,signal7,signal8,signal9]

def start25 : List ℕ := [signal0,signal1,signal2,signal3,signal4,signal6,signal7,signal8,signal9]

def start26 : List ℕ := [signal0,signal1,signal2,signal5,signal6,signal7,signal8,signal9]

def start27 : List ℕ := [signal0,signal1,signal2,signal3,signal5,signal6,signal7,signal8,signal9]

def start28 : List ℕ := [signal0,signal1,signal4,signal5,signal6,signal7,signal8,signal9]

def start29 : List ℕ := [signal0,signal2,signal4,signal5,signal6,signal7,signal8,signal9]

def start30 : List ℕ := [signal1,signal2,signal4,signal5,signal6,signal7,signal8,signal9]

def start31 : List ℕ := [signal0,signal1,signal2,signal4,signal5,signal6,signal7,signal8,signal9]

def start32 : List ℕ := [signal0,signal1,signal3,signal4,signal5,signal6,signal7,signal8,signal9]

def start33 : List ℕ := [signal0,signal2,signal3,signal4,signal5,signal6,signal7,signal8,signal9]

def start34 : List ℕ := [signal1,signal2,signal3,signal4,signal5,signal6,signal7,signal8,signal9]

def start35 : List ℕ := [signal0,signal1,signal2,signal3,signal4,signal5,signal6,signal7,signal8,signal9]

def starts : List (List ℕ) := [start0,start1,start2,start3,start4,start5,start6,start7,start8,start9,start10,start11,start12,start13,start14,start15,start16,start17,start18,start19,start20,start21,start22,start23,start24,start25,start26,start27,start28,start29,start30,start31,start32,start33,start34,start35]

lemma starts_exact : initialStates = starts := by decide +kernel

def children0 : List (List ℕ) := kidsL 9 start0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b0_0_w : {_u : Unit // ((children0.drop 0).take 16).all (fun t => !(boundedSearch 9 t)) = true} := ⟨(), by decide +kernel⟩

lemma b0_0 : ((children0.drop 0).take 16).all (fun t => !(boundedSearch 9 t)) = true := b0_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b0_1_w : {_u : Unit // ((children0.drop 16).take 11).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b0_0_w.1, by decide +kernel⟩

lemma b0_1 : ((children0.drop 16).take 11).all (fun t => !(boundedSearch 9 t)) = true := b0_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b0_2_w : {_u : Unit // (children0.drop 27).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b0_1_w.1, by decide +kernel⟩

lemma b0_2 : (children0.drop 27).all (fun t => !(boundedSearch 9 t)) = true := b0_2_w.2

lemma tail0_2 : (children0.drop 27).all (fun t => !(boundedSearch 9 t)) = true := b0_2

lemma tail0_1 : (children0.drop 16).all (fun t => !(boundedSearch 9 t)) = true := all_next children0 (fun t => !(boundedSearch 9 t)) 16 11 b0_1 tail0_2

lemma tail0_0 : (children0.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children0 (fun t => !(boundedSearch 9 t)) 0 16 b0_0 tail0_1

lemma startChecked0 : (!(boundedSearch 10 start0)) = true := fromChildren 8 start0 (by decide +kernel) (by simpa only [List.drop_zero, children0] using tail0_0)

def children1 : List (List ℕ) := kidsL 9 start1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b1_0_w : {_u : Unit // ((children1.drop 0).take 23).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b0_2_w.1, by decide +kernel⟩

lemma b1_0 : ((children1.drop 0).take 23).all (fun t => !(boundedSearch 9 t)) = true := b1_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b1_1_w : {_u : Unit // (children1.drop 23).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b1_0_w.1, by decide +kernel⟩

lemma b1_1 : (children1.drop 23).all (fun t => !(boundedSearch 9 t)) = true := b1_1_w.2

lemma tail1_1 : (children1.drop 23).all (fun t => !(boundedSearch 9 t)) = true := b1_1

lemma tail1_0 : (children1.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children1 (fun t => !(boundedSearch 9 t)) 0 23 b1_0 tail1_1

lemma startChecked1 : (!(boundedSearch 10 start1)) = true := fromChildren 8 start1 (by decide +kernel) (by simpa only [List.drop_zero, children1] using tail1_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked2_w : {_u : Unit // (!(boundedSearch 10 start2)) = true} := ⟨b1_1_w.1, by decide +kernel⟩

lemma startChecked2 : (!(boundedSearch 10 start2)) = true := startChecked2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked3_w : {_u : Unit // (!(boundedSearch 10 start3)) = true} := ⟨startChecked2_w.1, by decide +kernel⟩

lemma startChecked3 : (!(boundedSearch 10 start3)) = true := startChecked3_w.2

def children4 : List (List ℕ) := kidsL 9 start4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b4_0_w : {_u : Unit // ((children4.drop 0).take 9).all (fun t => !(boundedSearch 9 t)) = true} := ⟨startChecked3_w.1, by decide +kernel⟩

lemma b4_0 : ((children4.drop 0).take 9).all (fun t => !(boundedSearch 9 t)) = true := b4_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b4_1_w : {_u : Unit // ((children4.drop 9).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b4_0_w.1, by decide +kernel⟩

lemma b4_1 : ((children4.drop 9).take 8).all (fun t => !(boundedSearch 9 t)) = true := b4_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b4_2_w : {_u : Unit // ((children4.drop 17).take 7).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b4_1_w.1, by decide +kernel⟩

lemma b4_2 : ((children4.drop 17).take 7).all (fun t => !(boundedSearch 9 t)) = true := b4_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b4_3_w : {_u : Unit // ((children4.drop 24).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b4_2_w.1, by decide +kernel⟩

lemma b4_3 : ((children4.drop 24).take 6).all (fun t => !(boundedSearch 9 t)) = true := b4_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b4_4_w : {_u : Unit // ((children4.drop 30).take 14).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b4_3_w.1, by decide +kernel⟩

lemma b4_4 : ((children4.drop 30).take 14).all (fun t => !(boundedSearch 9 t)) = true := b4_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b4_5_w : {_u : Unit // (children4.drop 44).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b4_4_w.1, by decide +kernel⟩

lemma b4_5 : (children4.drop 44).all (fun t => !(boundedSearch 9 t)) = true := b4_5_w.2

lemma tail4_5 : (children4.drop 44).all (fun t => !(boundedSearch 9 t)) = true := b4_5

lemma tail4_4 : (children4.drop 30).all (fun t => !(boundedSearch 9 t)) = true := all_next children4 (fun t => !(boundedSearch 9 t)) 30 14 b4_4 tail4_5

lemma tail4_3 : (children4.drop 24).all (fun t => !(boundedSearch 9 t)) = true := all_next children4 (fun t => !(boundedSearch 9 t)) 24 6 b4_3 tail4_4

lemma tail4_2 : (children4.drop 17).all (fun t => !(boundedSearch 9 t)) = true := all_next children4 (fun t => !(boundedSearch 9 t)) 17 7 b4_2 tail4_3

lemma tail4_1 : (children4.drop 9).all (fun t => !(boundedSearch 9 t)) = true := all_next children4 (fun t => !(boundedSearch 9 t)) 9 8 b4_1 tail4_2

lemma tail4_0 : (children4.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children4 (fun t => !(boundedSearch 9 t)) 0 9 b4_0 tail4_1

lemma startChecked4 : (!(boundedSearch 10 start4)) = true := fromChildren 8 start4 (by decide +kernel) (by simpa only [List.drop_zero, children4] using tail4_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked5_w : {_u : Unit // (!(boundedSearch 10 start5)) = true} := ⟨b4_5_w.1, by decide +kernel⟩

lemma startChecked5 : (!(boundedSearch 10 start5)) = true := startChecked5_w.2

def children6 : List (List ℕ) := kidsL 9 start6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b6_0_w : {_u : Unit // ((children6.drop 0).take 20).all (fun t => !(boundedSearch 9 t)) = true} := ⟨startChecked5_w.1, by decide +kernel⟩

lemma b6_0 : ((children6.drop 0).take 20).all (fun t => !(boundedSearch 9 t)) = true := b6_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b6_1_w : {_u : Unit // ((children6.drop 20).take 21).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b6_0_w.1, by decide +kernel⟩

lemma b6_1 : ((children6.drop 20).take 21).all (fun t => !(boundedSearch 9 t)) = true := b6_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b6_2_w : {_u : Unit // ((children6.drop 41).take 14).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b6_1_w.1, by decide +kernel⟩

lemma b6_2 : ((children6.drop 41).take 14).all (fun t => !(boundedSearch 9 t)) = true := b6_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b6_3_w : {_u : Unit // (children6.drop 55).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b6_2_w.1, by decide +kernel⟩

lemma b6_3 : (children6.drop 55).all (fun t => !(boundedSearch 9 t)) = true := b6_3_w.2

lemma tail6_3 : (children6.drop 55).all (fun t => !(boundedSearch 9 t)) = true := b6_3

lemma tail6_2 : (children6.drop 41).all (fun t => !(boundedSearch 9 t)) = true := all_next children6 (fun t => !(boundedSearch 9 t)) 41 14 b6_2 tail6_3

lemma tail6_1 : (children6.drop 20).all (fun t => !(boundedSearch 9 t)) = true := all_next children6 (fun t => !(boundedSearch 9 t)) 20 21 b6_1 tail6_2

lemma tail6_0 : (children6.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children6 (fun t => !(boundedSearch 9 t)) 0 20 b6_0 tail6_1

lemma startChecked6 : (!(boundedSearch 10 start6)) = true := fromChildren 8 start6 (by decide +kernel) (by simpa only [List.drop_zero, children6] using tail6_0)

def children7 : List (List ℕ) := kidsL 9 start7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b7_0_w : {_u : Unit // ((children7.drop 0).take 11).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b6_3_w.1, by decide +kernel⟩

lemma b7_0 : ((children7.drop 0).take 11).all (fun t => !(boundedSearch 9 t)) = true := b7_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b7_1_w : {_u : Unit // ((children7.drop 11).take 13).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b7_0_w.1, by decide +kernel⟩

lemma b7_1 : ((children7.drop 11).take 13).all (fun t => !(boundedSearch 9 t)) = true := b7_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b7_2_w : {_u : Unit // ((children7.drop 24).take 18).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b7_1_w.1, by decide +kernel⟩

lemma b7_2 : ((children7.drop 24).take 18).all (fun t => !(boundedSearch 9 t)) = true := b7_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b7_3_w : {_u : Unit // (children7.drop 42).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b7_2_w.1, by decide +kernel⟩

lemma b7_3 : (children7.drop 42).all (fun t => !(boundedSearch 9 t)) = true := b7_3_w.2

lemma tail7_3 : (children7.drop 42).all (fun t => !(boundedSearch 9 t)) = true := b7_3

lemma tail7_2 : (children7.drop 24).all (fun t => !(boundedSearch 9 t)) = true := all_next children7 (fun t => !(boundedSearch 9 t)) 24 18 b7_2 tail7_3

lemma tail7_1 : (children7.drop 11).all (fun t => !(boundedSearch 9 t)) = true := all_next children7 (fun t => !(boundedSearch 9 t)) 11 13 b7_1 tail7_2

lemma tail7_0 : (children7.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children7 (fun t => !(boundedSearch 9 t)) 0 11 b7_0 tail7_1

lemma startChecked7 : (!(boundedSearch 10 start7)) = true := fromChildren 8 start7 (by decide +kernel) (by simpa only [List.drop_zero, children7] using tail7_0)

def children8 : List (List ℕ) := kidsL 9 start8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b8_0_w : {_u : Unit // ((children8.drop 0).take 15).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b7_3_w.1, by decide +kernel⟩

lemma b8_0 : ((children8.drop 0).take 15).all (fun t => !(boundedSearch 9 t)) = true := b8_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b8_1_w : {_u : Unit // ((children8.drop 15).take 10).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b8_0_w.1, by decide +kernel⟩

lemma b8_1 : ((children8.drop 15).take 10).all (fun t => !(boundedSearch 9 t)) = true := b8_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b8_2_w : {_u : Unit // ((children8.drop 25).take 16).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b8_1_w.1, by decide +kernel⟩

lemma b8_2 : ((children8.drop 25).take 16).all (fun t => !(boundedSearch 9 t)) = true := b8_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b8_3_w : {_u : Unit // ((children8.drop 41).take 7).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b8_2_w.1, by decide +kernel⟩

lemma b8_3 : ((children8.drop 41).take 7).all (fun t => !(boundedSearch 9 t)) = true := b8_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b8_4_w : {_u : Unit // (children8.drop 48).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b8_3_w.1, by decide +kernel⟩

lemma b8_4 : (children8.drop 48).all (fun t => !(boundedSearch 9 t)) = true := b8_4_w.2

lemma tail8_4 : (children8.drop 48).all (fun t => !(boundedSearch 9 t)) = true := b8_4

lemma tail8_3 : (children8.drop 41).all (fun t => !(boundedSearch 9 t)) = true := all_next children8 (fun t => !(boundedSearch 9 t)) 41 7 b8_3 tail8_4

lemma tail8_2 : (children8.drop 25).all (fun t => !(boundedSearch 9 t)) = true := all_next children8 (fun t => !(boundedSearch 9 t)) 25 16 b8_2 tail8_3

lemma tail8_1 : (children8.drop 15).all (fun t => !(boundedSearch 9 t)) = true := all_next children8 (fun t => !(boundedSearch 9 t)) 15 10 b8_1 tail8_2

lemma tail8_0 : (children8.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children8 (fun t => !(boundedSearch 9 t)) 0 15 b8_0 tail8_1

lemma startChecked8 : (!(boundedSearch 10 start8)) = true := fromChildren 8 start8 (by decide +kernel) (by simpa only [List.drop_zero, children8] using tail8_0)

def children9 : List (List ℕ) := kidsL 9 start9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b9_0_w : {_u : Unit // ((children9.drop 0).take 7).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b8_4_w.1, by decide +kernel⟩

lemma b9_0 : ((children9.drop 0).take 7).all (fun t => !(boundedSearch 9 t)) = true := b9_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b9_1_w : {_u : Unit // ((children9.drop 7).take 7).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b9_0_w.1, by decide +kernel⟩

lemma b9_1 : ((children9.drop 7).take 7).all (fun t => !(boundedSearch 9 t)) = true := b9_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b9_2_w : {_u : Unit // ((children9.drop 14).take 4).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b9_1_w.1, by decide +kernel⟩

lemma b9_2 : ((children9.drop 14).take 4).all (fun t => !(boundedSearch 9 t)) = true := b9_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b9_3_w : {_u : Unit // ((children9.drop 18).take 7).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b9_2_w.1, by decide +kernel⟩

lemma b9_3 : ((children9.drop 18).take 7).all (fun t => !(boundedSearch 9 t)) = true := b9_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b9_4_w : {_u : Unit // ((children9.drop 25).take 15).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b9_3_w.1, by decide +kernel⟩

lemma b9_4 : ((children9.drop 25).take 15).all (fun t => !(boundedSearch 9 t)) = true := b9_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b9_5_w : {_u : Unit // ((children9.drop 40).take 3).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b9_4_w.1, by decide +kernel⟩

lemma b9_5 : ((children9.drop 40).take 3).all (fun t => !(boundedSearch 9 t)) = true := b9_5_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b9_6_w : {_u : Unit // ((children9.drop 43).take 4).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b9_5_w.1, by decide +kernel⟩

lemma b9_6 : ((children9.drop 43).take 4).all (fun t => !(boundedSearch 9 t)) = true := b9_6_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b9_7_w : {_u : Unit // (children9.drop 47).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b9_6_w.1, by decide +kernel⟩

lemma b9_7 : (children9.drop 47).all (fun t => !(boundedSearch 9 t)) = true := b9_7_w.2

lemma tail9_7 : (children9.drop 47).all (fun t => !(boundedSearch 9 t)) = true := b9_7

lemma tail9_6 : (children9.drop 43).all (fun t => !(boundedSearch 9 t)) = true := all_next children9 (fun t => !(boundedSearch 9 t)) 43 4 b9_6 tail9_7

lemma tail9_5 : (children9.drop 40).all (fun t => !(boundedSearch 9 t)) = true := all_next children9 (fun t => !(boundedSearch 9 t)) 40 3 b9_5 tail9_6

lemma tail9_4 : (children9.drop 25).all (fun t => !(boundedSearch 9 t)) = true := all_next children9 (fun t => !(boundedSearch 9 t)) 25 15 b9_4 tail9_5

lemma tail9_3 : (children9.drop 18).all (fun t => !(boundedSearch 9 t)) = true := all_next children9 (fun t => !(boundedSearch 9 t)) 18 7 b9_3 tail9_4

lemma tail9_2 : (children9.drop 14).all (fun t => !(boundedSearch 9 t)) = true := all_next children9 (fun t => !(boundedSearch 9 t)) 14 4 b9_2 tail9_3

lemma tail9_1 : (children9.drop 7).all (fun t => !(boundedSearch 9 t)) = true := all_next children9 (fun t => !(boundedSearch 9 t)) 7 7 b9_1 tail9_2

lemma tail9_0 : (children9.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children9 (fun t => !(boundedSearch 9 t)) 0 7 b9_0 tail9_1

lemma startChecked9 : (!(boundedSearch 10 start9)) = true := fromChildren 8 start9 (by decide +kernel) (by simpa only [List.drop_zero, children9] using tail9_0)

def children10 : List (List ℕ) := kidsL 9 start10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_0_w : {_u : Unit // ((children10.drop 0).take 13).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b9_7_w.1, by decide +kernel⟩

lemma b10_0 : ((children10.drop 0).take 13).all (fun t => !(boundedSearch 9 t)) = true := b10_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_1_w : {_u : Unit // ((children10.drop 13).take 4).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_0_w.1, by decide +kernel⟩

lemma b10_1 : ((children10.drop 13).take 4).all (fun t => !(boundedSearch 9 t)) = true := b10_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_2_w : {_u : Unit // ((children10.drop 17).take 5).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_1_w.1, by decide +kernel⟩

lemma b10_2 : ((children10.drop 17).take 5).all (fun t => !(boundedSearch 9 t)) = true := b10_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_3_w : {_u : Unit // ((children10.drop 22).take 2).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_2_w.1, by decide +kernel⟩

lemma b10_3 : ((children10.drop 22).take 2).all (fun t => !(boundedSearch 9 t)) = true := b10_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_4_w : {_u : Unit // ((children10.drop 24).take 10).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_3_w.1, by decide +kernel⟩

lemma b10_4 : ((children10.drop 24).take 10).all (fun t => !(boundedSearch 9 t)) = true := b10_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_5_w : {_u : Unit // ((children10.drop 34).take 9).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_4_w.1, by decide +kernel⟩

lemma b10_5 : ((children10.drop 34).take 9).all (fun t => !(boundedSearch 9 t)) = true := b10_5_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_6_w : {_u : Unit // ((children10.drop 43).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_5_w.1, by decide +kernel⟩

lemma b10_6 : ((children10.drop 43).take 6).all (fun t => !(boundedSearch 9 t)) = true := b10_6_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_7_w : {_u : Unit // ((children10.drop 49).take 11).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_6_w.1, by decide +kernel⟩

lemma b10_7 : ((children10.drop 49).take 11).all (fun t => !(boundedSearch 9 t)) = true := b10_7_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_8_w : {_u : Unit // ((children10.drop 60).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_7_w.1, by decide +kernel⟩

lemma b10_8 : ((children10.drop 60).take 1).all (fun t => !(boundedSearch 9 t)) = true := b10_8_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_9_w : {_u : Unit // ((children10.drop 61).take 11).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_8_w.1, by decide +kernel⟩

lemma b10_9 : ((children10.drop 61).take 11).all (fun t => !(boundedSearch 9 t)) = true := b10_9_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_10_w : {_u : Unit // ((children10.drop 72).take 5).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_9_w.1, by decide +kernel⟩

lemma b10_10 : ((children10.drop 72).take 5).all (fun t => !(boundedSearch 9 t)) = true := b10_10_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_11_w : {_u : Unit // ((children10.drop 77).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_10_w.1, by decide +kernel⟩

lemma b10_11 : ((children10.drop 77).take 1).all (fun t => !(boundedSearch 9 t)) = true := b10_11_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_12_w : {_u : Unit // ((children10.drop 78).take 20).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_11_w.1, by decide +kernel⟩

lemma b10_12 : ((children10.drop 78).take 20).all (fun t => !(boundedSearch 9 t)) = true := b10_12_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_13_w : {_u : Unit // ((children10.drop 98).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_12_w.1, by decide +kernel⟩

lemma b10_13 : ((children10.drop 98).take 6).all (fun t => !(boundedSearch 9 t)) = true := b10_13_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_14_w : {_u : Unit // ((children10.drop 104).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_13_w.1, by decide +kernel⟩

lemma b10_14 : ((children10.drop 104).take 6).all (fun t => !(boundedSearch 9 t)) = true := b10_14_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b10_15_w : {_u : Unit // (children10.drop 110).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_14_w.1, by decide +kernel⟩

lemma b10_15 : (children10.drop 110).all (fun t => !(boundedSearch 9 t)) = true := b10_15_w.2

lemma tail10_15 : (children10.drop 110).all (fun t => !(boundedSearch 9 t)) = true := b10_15

lemma tail10_14 : (children10.drop 104).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 104 6 b10_14 tail10_15

lemma tail10_13 : (children10.drop 98).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 98 6 b10_13 tail10_14

lemma tail10_12 : (children10.drop 78).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 78 20 b10_12 tail10_13

lemma tail10_11 : (children10.drop 77).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 77 1 b10_11 tail10_12

lemma tail10_10 : (children10.drop 72).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 72 5 b10_10 tail10_11

lemma tail10_9 : (children10.drop 61).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 61 11 b10_9 tail10_10

lemma tail10_8 : (children10.drop 60).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 60 1 b10_8 tail10_9

lemma tail10_7 : (children10.drop 49).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 49 11 b10_7 tail10_8

lemma tail10_6 : (children10.drop 43).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 43 6 b10_6 tail10_7

lemma tail10_5 : (children10.drop 34).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 34 9 b10_5 tail10_6

lemma tail10_4 : (children10.drop 24).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 24 10 b10_4 tail10_5

lemma tail10_3 : (children10.drop 22).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 22 2 b10_3 tail10_4

lemma tail10_2 : (children10.drop 17).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 17 5 b10_2 tail10_3

lemma tail10_1 : (children10.drop 13).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 13 4 b10_1 tail10_2

lemma tail10_0 : (children10.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children10 (fun t => !(boundedSearch 9 t)) 0 13 b10_0 tail10_1

lemma startChecked10 : (!(boundedSearch 10 start10)) = true := fromChildren 8 start10 (by decide +kernel) (by simpa only [List.drop_zero, children10] using tail10_0)

def children11 : List (List ℕ) := kidsL 9 start11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b11_0_w : {_u : Unit // ((children11.drop 0).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b10_15_w.1, by decide +kernel⟩

lemma b11_0 : ((children11.drop 0).take 6).all (fun t => !(boundedSearch 9 t)) = true := b11_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b11_1_w : {_u : Unit // ((children11.drop 6).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b11_0_w.1, by decide +kernel⟩

lemma b11_1 : ((children11.drop 6).take 6).all (fun t => !(boundedSearch 9 t)) = true := b11_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b11_2_w : {_u : Unit // ((children11.drop 12).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b11_1_w.1, by decide +kernel⟩

lemma b11_2 : ((children11.drop 12).take 8).all (fun t => !(boundedSearch 9 t)) = true := b11_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b11_3_w : {_u : Unit // ((children11.drop 20).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b11_2_w.1, by decide +kernel⟩

lemma b11_3 : ((children11.drop 20).take 8).all (fun t => !(boundedSearch 9 t)) = true := b11_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b11_4_w : {_u : Unit // ((children11.drop 28).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b11_3_w.1, by decide +kernel⟩

lemma b11_4 : ((children11.drop 28).take 6).all (fun t => !(boundedSearch 9 t)) = true := b11_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b11_5_w : {_u : Unit // ((children11.drop 34).take 12).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b11_4_w.1, by decide +kernel⟩

lemma b11_5 : ((children11.drop 34).take 12).all (fun t => !(boundedSearch 9 t)) = true := b11_5_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b11_6_w : {_u : Unit // ((children11.drop 46).take 10).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b11_5_w.1, by decide +kernel⟩

lemma b11_6 : ((children11.drop 46).take 10).all (fun t => !(boundedSearch 9 t)) = true := b11_6_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b11_7_w : {_u : Unit // (children11.drop 56).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b11_6_w.1, by decide +kernel⟩

lemma b11_7 : (children11.drop 56).all (fun t => !(boundedSearch 9 t)) = true := b11_7_w.2

lemma tail11_7 : (children11.drop 56).all (fun t => !(boundedSearch 9 t)) = true := b11_7

lemma tail11_6 : (children11.drop 46).all (fun t => !(boundedSearch 9 t)) = true := all_next children11 (fun t => !(boundedSearch 9 t)) 46 10 b11_6 tail11_7

lemma tail11_5 : (children11.drop 34).all (fun t => !(boundedSearch 9 t)) = true := all_next children11 (fun t => !(boundedSearch 9 t)) 34 12 b11_5 tail11_6

lemma tail11_4 : (children11.drop 28).all (fun t => !(boundedSearch 9 t)) = true := all_next children11 (fun t => !(boundedSearch 9 t)) 28 6 b11_4 tail11_5

lemma tail11_3 : (children11.drop 20).all (fun t => !(boundedSearch 9 t)) = true := all_next children11 (fun t => !(boundedSearch 9 t)) 20 8 b11_3 tail11_4

lemma tail11_2 : (children11.drop 12).all (fun t => !(boundedSearch 9 t)) = true := all_next children11 (fun t => !(boundedSearch 9 t)) 12 8 b11_2 tail11_3

lemma tail11_1 : (children11.drop 6).all (fun t => !(boundedSearch 9 t)) = true := all_next children11 (fun t => !(boundedSearch 9 t)) 6 6 b11_1 tail11_2

lemma tail11_0 : (children11.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children11 (fun t => !(boundedSearch 9 t)) 0 6 b11_0 tail11_1

lemma startChecked11 : (!(boundedSearch 10 start11)) = true := fromChildren 8 start11 (by decide +kernel) (by simpa only [List.drop_zero, children11] using tail11_0)

def children12 : List (List ℕ) := kidsL 9 start12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_0_w : {_u : Unit // ((children12.drop 0).take 2).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b11_7_w.1, by decide +kernel⟩

lemma b12_0 : ((children12.drop 0).take 2).all (fun t => !(boundedSearch 9 t)) = true := b12_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_1_w : {_u : Unit // ((children12.drop 2).take 2).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_0_w.1, by decide +kernel⟩

lemma b12_1 : ((children12.drop 2).take 2).all (fun t => !(boundedSearch 9 t)) = true := b12_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_2_w : {_u : Unit // ((children12.drop 4).take 5).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_1_w.1, by decide +kernel⟩

lemma b12_2 : ((children12.drop 4).take 5).all (fun t => !(boundedSearch 9 t)) = true := b12_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_3_w : {_u : Unit // ((children12.drop 9).take 4).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_2_w.1, by decide +kernel⟩

lemma b12_3 : ((children12.drop 9).take 4).all (fun t => !(boundedSearch 9 t)) = true := b12_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_4_w : {_u : Unit // ((children12.drop 13).take 4).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_3_w.1, by decide +kernel⟩

lemma b12_4 : ((children12.drop 13).take 4).all (fun t => !(boundedSearch 9 t)) = true := b12_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_5_w : {_u : Unit // ((children12.drop 17).take 5).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_4_w.1, by decide +kernel⟩

lemma b12_5 : ((children12.drop 17).take 5).all (fun t => !(boundedSearch 9 t)) = true := b12_5_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_6_w : {_u : Unit // ((children12.drop 22).take 10).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_5_w.1, by decide +kernel⟩

lemma b12_6 : ((children12.drop 22).take 10).all (fun t => !(boundedSearch 9 t)) = true := b12_6_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_7_w : {_u : Unit // ((children12.drop 32).take 3).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_6_w.1, by decide +kernel⟩

lemma b12_7 : ((children12.drop 32).take 3).all (fun t => !(boundedSearch 9 t)) = true := b12_7_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_8_w : {_u : Unit // ((children12.drop 35).take 9).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_7_w.1, by decide +kernel⟩

lemma b12_8 : ((children12.drop 35).take 9).all (fun t => !(boundedSearch 9 t)) = true := b12_8_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_9_w : {_u : Unit // ((children12.drop 44).take 4).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_8_w.1, by decide +kernel⟩

lemma b12_9 : ((children12.drop 44).take 4).all (fun t => !(boundedSearch 9 t)) = true := b12_9_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_10_w : {_u : Unit // ((children12.drop 48).take 9).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_9_w.1, by decide +kernel⟩

lemma b12_10 : ((children12.drop 48).take 9).all (fun t => !(boundedSearch 9 t)) = true := b12_10_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b12_11_w : {_u : Unit // (children12.drop 57).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_10_w.1, by decide +kernel⟩

lemma b12_11 : (children12.drop 57).all (fun t => !(boundedSearch 9 t)) = true := b12_11_w.2

lemma tail12_11 : (children12.drop 57).all (fun t => !(boundedSearch 9 t)) = true := b12_11

lemma tail12_10 : (children12.drop 48).all (fun t => !(boundedSearch 9 t)) = true := all_next children12 (fun t => !(boundedSearch 9 t)) 48 9 b12_10 tail12_11

lemma tail12_9 : (children12.drop 44).all (fun t => !(boundedSearch 9 t)) = true := all_next children12 (fun t => !(boundedSearch 9 t)) 44 4 b12_9 tail12_10

lemma tail12_8 : (children12.drop 35).all (fun t => !(boundedSearch 9 t)) = true := all_next children12 (fun t => !(boundedSearch 9 t)) 35 9 b12_8 tail12_9

lemma tail12_7 : (children12.drop 32).all (fun t => !(boundedSearch 9 t)) = true := all_next children12 (fun t => !(boundedSearch 9 t)) 32 3 b12_7 tail12_8

lemma tail12_6 : (children12.drop 22).all (fun t => !(boundedSearch 9 t)) = true := all_next children12 (fun t => !(boundedSearch 9 t)) 22 10 b12_6 tail12_7

lemma tail12_5 : (children12.drop 17).all (fun t => !(boundedSearch 9 t)) = true := all_next children12 (fun t => !(boundedSearch 9 t)) 17 5 b12_5 tail12_6

lemma tail12_4 : (children12.drop 13).all (fun t => !(boundedSearch 9 t)) = true := all_next children12 (fun t => !(boundedSearch 9 t)) 13 4 b12_4 tail12_5

lemma tail12_3 : (children12.drop 9).all (fun t => !(boundedSearch 9 t)) = true := all_next children12 (fun t => !(boundedSearch 9 t)) 9 4 b12_3 tail12_4

lemma tail12_2 : (children12.drop 4).all (fun t => !(boundedSearch 9 t)) = true := all_next children12 (fun t => !(boundedSearch 9 t)) 4 5 b12_2 tail12_3

lemma tail12_1 : (children12.drop 2).all (fun t => !(boundedSearch 9 t)) = true := all_next children12 (fun t => !(boundedSearch 9 t)) 2 2 b12_1 tail12_2

lemma tail12_0 : (children12.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children12 (fun t => !(boundedSearch 9 t)) 0 2 b12_0 tail12_1

lemma startChecked12 : (!(boundedSearch 10 start12)) = true := fromChildren 8 start12 (by decide +kernel) (by simpa only [List.drop_zero, children12] using tail12_0)

def children13 : List (List ℕ) := kidsL 9 start13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b13_0_w : {_u : Unit // ((children13.drop 0).take 5).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b12_11_w.1, by decide +kernel⟩

lemma b13_0 : ((children13.drop 0).take 5).all (fun t => !(boundedSearch 9 t)) = true := b13_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b13_1_w : {_u : Unit // ((children13.drop 5).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b13_0_w.1, by decide +kernel⟩

lemma b13_1 : ((children13.drop 5).take 6).all (fun t => !(boundedSearch 9 t)) = true := b13_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b13_2_w : {_u : Unit // ((children13.drop 11).take 7).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b13_1_w.1, by decide +kernel⟩

lemma b13_2 : ((children13.drop 11).take 7).all (fun t => !(boundedSearch 9 t)) = true := b13_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b13_3_w : {_u : Unit // ((children13.drop 18).take 5).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b13_2_w.1, by decide +kernel⟩

lemma b13_3 : ((children13.drop 18).take 5).all (fun t => !(boundedSearch 9 t)) = true := b13_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b13_4_w : {_u : Unit // ((children13.drop 23).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b13_3_w.1, by decide +kernel⟩

lemma b13_4 : ((children13.drop 23).take 8).all (fun t => !(boundedSearch 9 t)) = true := b13_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b13_5_w : {_u : Unit // ((children13.drop 31).take 3).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b13_4_w.1, by decide +kernel⟩

lemma b13_5 : ((children13.drop 31).take 3).all (fun t => !(boundedSearch 9 t)) = true := b13_5_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b13_6_w : {_u : Unit // ((children13.drop 34).take 11).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b13_5_w.1, by decide +kernel⟩

lemma b13_6 : ((children13.drop 34).take 11).all (fun t => !(boundedSearch 9 t)) = true := b13_6_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b13_7_w : {_u : Unit // ((children13.drop 45).take 3).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b13_6_w.1, by decide +kernel⟩

lemma b13_7 : ((children13.drop 45).take 3).all (fun t => !(boundedSearch 9 t)) = true := b13_7_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b13_8_w : {_u : Unit // ((children13.drop 48).take 2).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b13_7_w.1, by decide +kernel⟩

lemma b13_8 : ((children13.drop 48).take 2).all (fun t => !(boundedSearch 9 t)) = true := b13_8_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b13_9_w : {_u : Unit // (children13.drop 50).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b13_8_w.1, by decide +kernel⟩

lemma b13_9 : (children13.drop 50).all (fun t => !(boundedSearch 9 t)) = true := b13_9_w.2

lemma tail13_9 : (children13.drop 50).all (fun t => !(boundedSearch 9 t)) = true := b13_9

lemma tail13_8 : (children13.drop 48).all (fun t => !(boundedSearch 9 t)) = true := all_next children13 (fun t => !(boundedSearch 9 t)) 48 2 b13_8 tail13_9

lemma tail13_7 : (children13.drop 45).all (fun t => !(boundedSearch 9 t)) = true := all_next children13 (fun t => !(boundedSearch 9 t)) 45 3 b13_7 tail13_8

lemma tail13_6 : (children13.drop 34).all (fun t => !(boundedSearch 9 t)) = true := all_next children13 (fun t => !(boundedSearch 9 t)) 34 11 b13_6 tail13_7

lemma tail13_5 : (children13.drop 31).all (fun t => !(boundedSearch 9 t)) = true := all_next children13 (fun t => !(boundedSearch 9 t)) 31 3 b13_5 tail13_6

lemma tail13_4 : (children13.drop 23).all (fun t => !(boundedSearch 9 t)) = true := all_next children13 (fun t => !(boundedSearch 9 t)) 23 8 b13_4 tail13_5

lemma tail13_3 : (children13.drop 18).all (fun t => !(boundedSearch 9 t)) = true := all_next children13 (fun t => !(boundedSearch 9 t)) 18 5 b13_3 tail13_4

lemma tail13_2 : (children13.drop 11).all (fun t => !(boundedSearch 9 t)) = true := all_next children13 (fun t => !(boundedSearch 9 t)) 11 7 b13_2 tail13_3

lemma tail13_1 : (children13.drop 5).all (fun t => !(boundedSearch 9 t)) = true := all_next children13 (fun t => !(boundedSearch 9 t)) 5 6 b13_1 tail13_2

lemma tail13_0 : (children13.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children13 (fun t => !(boundedSearch 9 t)) 0 5 b13_0 tail13_1

lemma startChecked13 : (!(boundedSearch 10 start13)) = true := fromChildren 8 start13 (by decide +kernel) (by simpa only [List.drop_zero, children13] using tail13_0)

def children14 : List (List ℕ) := kidsL 9 start14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_0_w : {_u : Unit // ((children14.drop 0).take 7).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b13_9_w.1, by decide +kernel⟩

lemma b14_0 : ((children14.drop 0).take 7).all (fun t => !(boundedSearch 9 t)) = true := b14_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_1_w : {_u : Unit // ((children14.drop 7).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_0_w.1, by decide +kernel⟩

lemma b14_1 : ((children14.drop 7).take 1).all (fun t => !(boundedSearch 9 t)) = true := b14_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_2_w : {_u : Unit // ((children14.drop 8).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_1_w.1, by decide +kernel⟩

lemma b14_2 : ((children14.drop 8).take 8).all (fun t => !(boundedSearch 9 t)) = true := b14_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_3_w : {_u : Unit // ((children14.drop 16).take 2).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_2_w.1, by decide +kernel⟩

lemma b14_3 : ((children14.drop 16).take 2).all (fun t => !(boundedSearch 9 t)) = true := b14_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_4_w : {_u : Unit // ((children14.drop 18).take 5).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_3_w.1, by decide +kernel⟩

lemma b14_4 : ((children14.drop 18).take 5).all (fun t => !(boundedSearch 9 t)) = true := b14_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_5_w : {_u : Unit // ((children14.drop 23).take 3).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_4_w.1, by decide +kernel⟩

lemma b14_5 : ((children14.drop 23).take 3).all (fun t => !(boundedSearch 9 t)) = true := b14_5_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_6_w : {_u : Unit // ((children14.drop 26).take 3).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_5_w.1, by decide +kernel⟩

lemma b14_6 : ((children14.drop 26).take 3).all (fun t => !(boundedSearch 9 t)) = true := b14_6_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_7_w : {_u : Unit // ((children14.drop 29).take 2).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_6_w.1, by decide +kernel⟩

lemma b14_7 : ((children14.drop 29).take 2).all (fun t => !(boundedSearch 9 t)) = true := b14_7_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_8_w : {_u : Unit // ((children14.drop 31).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_7_w.1, by decide +kernel⟩

lemma b14_8 : ((children14.drop 31).take 1).all (fun t => !(boundedSearch 9 t)) = true := b14_8_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_9_w : {_u : Unit // ((children14.drop 32).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_8_w.1, by decide +kernel⟩

lemma b14_9 : ((children14.drop 32).take 8).all (fun t => !(boundedSearch 9 t)) = true := b14_9_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_10_w : {_u : Unit // ((children14.drop 40).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_9_w.1, by decide +kernel⟩

lemma b14_10 : ((children14.drop 40).take 6).all (fun t => !(boundedSearch 9 t)) = true := b14_10_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_11_w : {_u : Unit // ((children14.drop 46).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_10_w.1, by decide +kernel⟩

lemma b14_11 : ((children14.drop 46).take 1).all (fun t => !(boundedSearch 9 t)) = true := b14_11_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_12_w : {_u : Unit // ((children14.drop 47).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_11_w.1, by decide +kernel⟩

lemma b14_12 : ((children14.drop 47).take 1).all (fun t => !(boundedSearch 9 t)) = true := b14_12_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b14_13_w : {_u : Unit // (children14.drop 48).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b14_12_w.1, by decide +kernel⟩

lemma b14_13 : (children14.drop 48).all (fun t => !(boundedSearch 9 t)) = true := b14_13_w.2

lemma tail14_13 : (children14.drop 48).all (fun t => !(boundedSearch 9 t)) = true := b14_13

lemma tail14_12 : (children14.drop 47).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 47 1 b14_12 tail14_13

lemma tail14_11 : (children14.drop 46).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 46 1 b14_11 tail14_12

lemma tail14_10 : (children14.drop 40).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 40 6 b14_10 tail14_11

lemma tail14_9 : (children14.drop 32).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 32 8 b14_9 tail14_10

lemma tail14_8 : (children14.drop 31).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 31 1 b14_8 tail14_9

lemma tail14_7 : (children14.drop 29).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 29 2 b14_7 tail14_8

lemma tail14_6 : (children14.drop 26).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 26 3 b14_6 tail14_7

lemma tail14_5 : (children14.drop 23).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 23 3 b14_5 tail14_6

lemma tail14_4 : (children14.drop 18).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 18 5 b14_4 tail14_5

lemma tail14_3 : (children14.drop 16).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 16 2 b14_3 tail14_4

lemma tail14_2 : (children14.drop 8).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 8 8 b14_2 tail14_3

lemma tail14_1 : (children14.drop 7).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 7 1 b14_1 tail14_2

lemma tail14_0 : (children14.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children14 (fun t => !(boundedSearch 9 t)) 0 7 b14_0 tail14_1

lemma startChecked14 : (!(boundedSearch 10 start14)) = true := fromChildren 8 start14 (by decide +kernel) (by simpa only [List.drop_zero, children14] using tail14_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked15_w : {_u : Unit // (!(boundedSearch 10 start15)) = true} := ⟨b14_13_w.1, by decide +kernel⟩

lemma startChecked15 : (!(boundedSearch 10 start15)) = true := startChecked15_w.2

def children16 : List (List ℕ) := kidsL 9 start16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b16_0_w : {_u : Unit // ((children16.drop 0).take 17).all (fun t => !(boundedSearch 9 t)) = true} := ⟨startChecked15_w.1, by decide +kernel⟩

lemma b16_0 : ((children16.drop 0).take 17).all (fun t => !(boundedSearch 9 t)) = true := b16_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b16_1_w : {_u : Unit // ((children16.drop 17).take 19).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b16_0_w.1, by decide +kernel⟩

lemma b16_1 : ((children16.drop 17).take 19).all (fun t => !(boundedSearch 9 t)) = true := b16_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b16_2_w : {_u : Unit // (children16.drop 36).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b16_1_w.1, by decide +kernel⟩

lemma b16_2 : (children16.drop 36).all (fun t => !(boundedSearch 9 t)) = true := b16_2_w.2

lemma tail16_2 : (children16.drop 36).all (fun t => !(boundedSearch 9 t)) = true := b16_2

lemma tail16_1 : (children16.drop 17).all (fun t => !(boundedSearch 9 t)) = true := all_next children16 (fun t => !(boundedSearch 9 t)) 17 19 b16_1 tail16_2

lemma tail16_0 : (children16.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children16 (fun t => !(boundedSearch 9 t)) 0 17 b16_0 tail16_1

lemma startChecked16 : (!(boundedSearch 10 start16)) = true := fromChildren 8 start16 (by decide +kernel) (by simpa only [List.drop_zero, children16] using tail16_0)

def children17 : List (List ℕ) := kidsL 9 start17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b17_0_w : {_u : Unit // ((children17.drop 0).take 17).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b16_2_w.1, by decide +kernel⟩

lemma b17_0 : ((children17.drop 0).take 17).all (fun t => !(boundedSearch 9 t)) = true := b17_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b17_1_w : {_u : Unit // ((children17.drop 17).take 12).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b17_0_w.1, by decide +kernel⟩

lemma b17_1 : ((children17.drop 17).take 12).all (fun t => !(boundedSearch 9 t)) = true := b17_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b17_2_w : {_u : Unit // ((children17.drop 29).take 14).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b17_1_w.1, by decide +kernel⟩

lemma b17_2 : ((children17.drop 29).take 14).all (fun t => !(boundedSearch 9 t)) = true := b17_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b17_3_w : {_u : Unit // (children17.drop 43).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b17_2_w.1, by decide +kernel⟩

lemma b17_3 : (children17.drop 43).all (fun t => !(boundedSearch 9 t)) = true := b17_3_w.2

lemma tail17_3 : (children17.drop 43).all (fun t => !(boundedSearch 9 t)) = true := b17_3

lemma tail17_2 : (children17.drop 29).all (fun t => !(boundedSearch 9 t)) = true := all_next children17 (fun t => !(boundedSearch 9 t)) 29 14 b17_2 tail17_3

lemma tail17_1 : (children17.drop 17).all (fun t => !(boundedSearch 9 t)) = true := all_next children17 (fun t => !(boundedSearch 9 t)) 17 12 b17_1 tail17_2

lemma tail17_0 : (children17.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children17 (fun t => !(boundedSearch 9 t)) 0 17 b17_0 tail17_1

lemma startChecked17 : (!(boundedSearch 10 start17)) = true := fromChildren 8 start17 (by decide +kernel) (by simpa only [List.drop_zero, children17] using tail17_0)

def children18 : List (List ℕ) := kidsL 9 start18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b18_0_w : {_u : Unit // ((children18.drop 0).take 10).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b17_3_w.1, by decide +kernel⟩

lemma b18_0 : ((children18.drop 0).take 10).all (fun t => !(boundedSearch 9 t)) = true := b18_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b18_1_w : {_u : Unit // ((children18.drop 10).take 12).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b18_0_w.1, by decide +kernel⟩

lemma b18_1 : ((children18.drop 10).take 12).all (fun t => !(boundedSearch 9 t)) = true := b18_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b18_2_w : {_u : Unit // ((children18.drop 22).take 15).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b18_1_w.1, by decide +kernel⟩

lemma b18_2 : ((children18.drop 22).take 15).all (fun t => !(boundedSearch 9 t)) = true := b18_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b18_3_w : {_u : Unit // ((children18.drop 37).take 9).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b18_2_w.1, by decide +kernel⟩

lemma b18_3 : ((children18.drop 37).take 9).all (fun t => !(boundedSearch 9 t)) = true := b18_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b18_4_w : {_u : Unit // (children18.drop 46).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b18_3_w.1, by decide +kernel⟩

lemma b18_4 : (children18.drop 46).all (fun t => !(boundedSearch 9 t)) = true := b18_4_w.2

lemma tail18_4 : (children18.drop 46).all (fun t => !(boundedSearch 9 t)) = true := b18_4

lemma tail18_3 : (children18.drop 37).all (fun t => !(boundedSearch 9 t)) = true := all_next children18 (fun t => !(boundedSearch 9 t)) 37 9 b18_3 tail18_4

lemma tail18_2 : (children18.drop 22).all (fun t => !(boundedSearch 9 t)) = true := all_next children18 (fun t => !(boundedSearch 9 t)) 22 15 b18_2 tail18_3

lemma tail18_1 : (children18.drop 10).all (fun t => !(boundedSearch 9 t)) = true := all_next children18 (fun t => !(boundedSearch 9 t)) 10 12 b18_1 tail18_2

lemma tail18_0 : (children18.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children18 (fun t => !(boundedSearch 9 t)) 0 10 b18_0 tail18_1

lemma startChecked18 : (!(boundedSearch 10 start18)) = true := fromChildren 8 start18 (by decide +kernel) (by simpa only [List.drop_zero, children18] using tail18_0)

def children19 : List (List ℕ) := kidsL 9 start19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b19_0_w : {_u : Unit // ((children19.drop 0).take 10).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b18_4_w.1, by decide +kernel⟩

lemma b19_0 : ((children19.drop 0).take 10).all (fun t => !(boundedSearch 9 t)) = true := b19_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b19_1_w : {_u : Unit // ((children19.drop 10).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b19_0_w.1, by decide +kernel⟩

lemma b19_1 : ((children19.drop 10).take 6).all (fun t => !(boundedSearch 9 t)) = true := b19_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b19_2_w : {_u : Unit // ((children19.drop 16).take 17).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b19_1_w.1, by decide +kernel⟩

lemma b19_2 : ((children19.drop 16).take 17).all (fun t => !(boundedSearch 9 t)) = true := b19_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b19_3_w : {_u : Unit // ((children19.drop 33).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b19_2_w.1, by decide +kernel⟩

lemma b19_3 : ((children19.drop 33).take 8).all (fun t => !(boundedSearch 9 t)) = true := b19_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b19_4_w : {_u : Unit // ((children19.drop 41).take 11).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b19_3_w.1, by decide +kernel⟩

lemma b19_4 : ((children19.drop 41).take 11).all (fun t => !(boundedSearch 9 t)) = true := b19_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b19_5_w : {_u : Unit // (children19.drop 52).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b19_4_w.1, by decide +kernel⟩

lemma b19_5 : (children19.drop 52).all (fun t => !(boundedSearch 9 t)) = true := b19_5_w.2

lemma tail19_5 : (children19.drop 52).all (fun t => !(boundedSearch 9 t)) = true := b19_5

lemma tail19_4 : (children19.drop 41).all (fun t => !(boundedSearch 9 t)) = true := all_next children19 (fun t => !(boundedSearch 9 t)) 41 11 b19_4 tail19_5

lemma tail19_3 : (children19.drop 33).all (fun t => !(boundedSearch 9 t)) = true := all_next children19 (fun t => !(boundedSearch 9 t)) 33 8 b19_3 tail19_4

lemma tail19_2 : (children19.drop 16).all (fun t => !(boundedSearch 9 t)) = true := all_next children19 (fun t => !(boundedSearch 9 t)) 16 17 b19_2 tail19_3

lemma tail19_1 : (children19.drop 10).all (fun t => !(boundedSearch 9 t)) = true := all_next children19 (fun t => !(boundedSearch 9 t)) 10 6 b19_1 tail19_2

lemma tail19_0 : (children19.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children19 (fun t => !(boundedSearch 9 t)) 0 10 b19_0 tail19_1

lemma startChecked19 : (!(boundedSearch 10 start19)) = true := fromChildren 8 start19 (by decide +kernel) (by simpa only [List.drop_zero, children19] using tail19_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked20_w : {_u : Unit // (!(boundedSearch 10 start20)) = true} := ⟨b19_5_w.1, by decide +kernel⟩

lemma startChecked20 : (!(boundedSearch 10 start20)) = true := startChecked20_w.2

def children21 : List (List ℕ) := kidsL 9 start21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_0_w : {_u : Unit // ((children21.drop 0).take 2).all (fun t => !(boundedSearch 9 t)) = true} := ⟨startChecked20_w.1, by decide +kernel⟩

lemma b21_0 : ((children21.drop 0).take 2).all (fun t => !(boundedSearch 9 t)) = true := b21_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_1_w : {_u : Unit // ((children21.drop 2).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_0_w.1, by decide +kernel⟩

lemma b21_1 : ((children21.drop 2).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_2_w : {_u : Unit // ((children21.drop 3).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_1_w.1, by decide +kernel⟩

lemma b21_2 : ((children21.drop 3).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_3_w : {_u : Unit // ((children21.drop 4).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_2_w.1, by decide +kernel⟩

lemma b21_3 : ((children21.drop 4).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_4_w : {_u : Unit // ((children21.drop 5).take 3).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_3_w.1, by decide +kernel⟩

lemma b21_4 : ((children21.drop 5).take 3).all (fun t => !(boundedSearch 9 t)) = true := b21_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_5_w : {_u : Unit // ((children21.drop 8).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_4_w.1, by decide +kernel⟩

lemma b21_5 : ((children21.drop 8).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_5_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_6_w : {_u : Unit // ((children21.drop 9).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_5_w.1, by decide +kernel⟩

lemma b21_6 : ((children21.drop 9).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_6_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_7_w : {_u : Unit // ((children21.drop 10).take 3).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_6_w.1, by decide +kernel⟩

lemma b21_7 : ((children21.drop 10).take 3).all (fun t => !(boundedSearch 9 t)) = true := b21_7_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_8_w : {_u : Unit // ((children21.drop 13).take 4).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_7_w.1, by decide +kernel⟩

lemma b21_8 : ((children21.drop 13).take 4).all (fun t => !(boundedSearch 9 t)) = true := b21_8_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_9_w : {_u : Unit // ((children21.drop 17).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_8_w.1, by decide +kernel⟩

lemma b21_9 : ((children21.drop 17).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_9_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_10_w : {_u : Unit // ((children21.drop 18).take 2).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_9_w.1, by decide +kernel⟩

lemma b21_10 : ((children21.drop 18).take 2).all (fun t => !(boundedSearch 9 t)) = true := b21_10_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_11_w : {_u : Unit // ((children21.drop 20).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_10_w.1, by decide +kernel⟩

lemma b21_11 : ((children21.drop 20).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_11_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_12_w : {_u : Unit // ((children21.drop 21).take 5).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_11_w.1, by decide +kernel⟩

lemma b21_12 : ((children21.drop 21).take 5).all (fun t => !(boundedSearch 9 t)) = true := b21_12_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_13_w : {_u : Unit // ((children21.drop 26).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_12_w.1, by decide +kernel⟩

lemma b21_13 : ((children21.drop 26).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_13_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_14_w : {_u : Unit // ((children21.drop 27).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_13_w.1, by decide +kernel⟩

lemma b21_14 : ((children21.drop 27).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_14_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_15_w : {_u : Unit // ((children21.drop 28).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_14_w.1, by decide +kernel⟩

lemma b21_15 : ((children21.drop 28).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_15_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_16_w : {_u : Unit // ((children21.drop 29).take 4).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_15_w.1, by decide +kernel⟩

lemma b21_16 : ((children21.drop 29).take 4).all (fun t => !(boundedSearch 9 t)) = true := b21_16_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_17_w : {_u : Unit // ((children21.drop 33).take 3).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_16_w.1, by decide +kernel⟩

lemma b21_17 : ((children21.drop 33).take 3).all (fun t => !(boundedSearch 9 t)) = true := b21_17_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_18_w : {_u : Unit // ((children21.drop 36).take 7).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_17_w.1, by decide +kernel⟩

lemma b21_18 : ((children21.drop 36).take 7).all (fun t => !(boundedSearch 9 t)) = true := b21_18_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_19_w : {_u : Unit // ((children21.drop 43).take 4).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_18_w.1, by decide +kernel⟩

lemma b21_19 : ((children21.drop 43).take 4).all (fun t => !(boundedSearch 9 t)) = true := b21_19_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_20_w : {_u : Unit // ((children21.drop 47).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_19_w.1, by decide +kernel⟩

lemma b21_20 : ((children21.drop 47).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_20_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_21_w : {_u : Unit // ((children21.drop 48).take 1).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_20_w.1, by decide +kernel⟩

lemma b21_21 : ((children21.drop 48).take 1).all (fun t => !(boundedSearch 9 t)) = true := b21_21_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_22_w : {_u : Unit // ((children21.drop 49).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_21_w.1, by decide +kernel⟩

lemma b21_22 : ((children21.drop 49).take 8).all (fun t => !(boundedSearch 9 t)) = true := b21_22_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b21_23_w : {_u : Unit // (children21.drop 57).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_22_w.1, by decide +kernel⟩

lemma b21_23 : (children21.drop 57).all (fun t => !(boundedSearch 9 t)) = true := b21_23_w.2

lemma tail21_23 : (children21.drop 57).all (fun t => !(boundedSearch 9 t)) = true := b21_23

lemma tail21_22 : (children21.drop 49).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 49 8 b21_22 tail21_23

lemma tail21_21 : (children21.drop 48).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 48 1 b21_21 tail21_22

lemma tail21_20 : (children21.drop 47).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 47 1 b21_20 tail21_21

lemma tail21_19 : (children21.drop 43).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 43 4 b21_19 tail21_20

lemma tail21_18 : (children21.drop 36).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 36 7 b21_18 tail21_19

lemma tail21_17 : (children21.drop 33).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 33 3 b21_17 tail21_18

lemma tail21_16 : (children21.drop 29).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 29 4 b21_16 tail21_17

lemma tail21_15 : (children21.drop 28).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 28 1 b21_15 tail21_16

lemma tail21_14 : (children21.drop 27).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 27 1 b21_14 tail21_15

lemma tail21_13 : (children21.drop 26).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 26 1 b21_13 tail21_14

lemma tail21_12 : (children21.drop 21).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 21 5 b21_12 tail21_13

lemma tail21_11 : (children21.drop 20).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 20 1 b21_11 tail21_12

lemma tail21_10 : (children21.drop 18).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 18 2 b21_10 tail21_11

lemma tail21_9 : (children21.drop 17).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 17 1 b21_9 tail21_10

lemma tail21_8 : (children21.drop 13).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 13 4 b21_8 tail21_9

lemma tail21_7 : (children21.drop 10).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 10 3 b21_7 tail21_8

lemma tail21_6 : (children21.drop 9).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 9 1 b21_6 tail21_7

lemma tail21_5 : (children21.drop 8).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 8 1 b21_5 tail21_6

lemma tail21_4 : (children21.drop 5).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 5 3 b21_4 tail21_5

lemma tail21_3 : (children21.drop 4).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 4 1 b21_3 tail21_4

lemma tail21_2 : (children21.drop 3).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 3 1 b21_2 tail21_3

lemma tail21_1 : (children21.drop 2).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 2 1 b21_1 tail21_2

lemma tail21_0 : (children21.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children21 (fun t => !(boundedSearch 9 t)) 0 2 b21_0 tail21_1

lemma startChecked21 : (!(boundedSearch 10 start21)) = true := fromChildren 8 start21 (by decide +kernel) (by simpa only [List.drop_zero, children21] using tail21_0)

def children22 : List (List ℕ) := kidsL 9 start22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b22_0_w : {_u : Unit // ((children22.drop 0).take 5).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b21_23_w.1, by decide +kernel⟩

lemma b22_0 : ((children22.drop 0).take 5).all (fun t => !(boundedSearch 9 t)) = true := b22_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b22_1_w : {_u : Unit // ((children22.drop 5).take 9).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b22_0_w.1, by decide +kernel⟩

lemma b22_1 : ((children22.drop 5).take 9).all (fun t => !(boundedSearch 9 t)) = true := b22_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b22_2_w : {_u : Unit // ((children22.drop 14).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b22_1_w.1, by decide +kernel⟩

lemma b22_2 : ((children22.drop 14).take 8).all (fun t => !(boundedSearch 9 t)) = true := b22_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b22_3_w : {_u : Unit // ((children22.drop 22).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b22_2_w.1, by decide +kernel⟩

lemma b22_3 : ((children22.drop 22).take 8).all (fun t => !(boundedSearch 9 t)) = true := b22_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b22_4_w : {_u : Unit // ((children22.drop 30).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b22_3_w.1, by decide +kernel⟩

lemma b22_4 : ((children22.drop 30).take 6).all (fun t => !(boundedSearch 9 t)) = true := b22_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b22_5_w : {_u : Unit // ((children22.drop 36).take 9).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b22_4_w.1, by decide +kernel⟩

lemma b22_5 : ((children22.drop 36).take 9).all (fun t => !(boundedSearch 9 t)) = true := b22_5_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b22_6_w : {_u : Unit // (children22.drop 45).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b22_5_w.1, by decide +kernel⟩

lemma b22_6 : (children22.drop 45).all (fun t => !(boundedSearch 9 t)) = true := b22_6_w.2

lemma tail22_6 : (children22.drop 45).all (fun t => !(boundedSearch 9 t)) = true := b22_6

lemma tail22_5 : (children22.drop 36).all (fun t => !(boundedSearch 9 t)) = true := all_next children22 (fun t => !(boundedSearch 9 t)) 36 9 b22_5 tail22_6

lemma tail22_4 : (children22.drop 30).all (fun t => !(boundedSearch 9 t)) = true := all_next children22 (fun t => !(boundedSearch 9 t)) 30 6 b22_4 tail22_5

lemma tail22_3 : (children22.drop 22).all (fun t => !(boundedSearch 9 t)) = true := all_next children22 (fun t => !(boundedSearch 9 t)) 22 8 b22_3 tail22_4

lemma tail22_2 : (children22.drop 14).all (fun t => !(boundedSearch 9 t)) = true := all_next children22 (fun t => !(boundedSearch 9 t)) 14 8 b22_2 tail22_3

lemma tail22_1 : (children22.drop 5).all (fun t => !(boundedSearch 9 t)) = true := all_next children22 (fun t => !(boundedSearch 9 t)) 5 9 b22_1 tail22_2

lemma tail22_0 : (children22.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children22 (fun t => !(boundedSearch 9 t)) 0 5 b22_0 tail22_1

lemma startChecked22 : (!(boundedSearch 10 start22)) = true := fromChildren 8 start22 (by decide +kernel) (by simpa only [List.drop_zero, children22] using tail22_0)

def children23 : List (List ℕ) := kidsL 9 start23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b23_0_w : {_u : Unit // ((children23.drop 0).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b22_6_w.1, by decide +kernel⟩

lemma b23_0 : ((children23.drop 0).take 8).all (fun t => !(boundedSearch 9 t)) = true := b23_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b23_1_w : {_u : Unit // ((children23.drop 8).take 3).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b23_0_w.1, by decide +kernel⟩

lemma b23_1 : ((children23.drop 8).take 3).all (fun t => !(boundedSearch 9 t)) = true := b23_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b23_2_w : {_u : Unit // ((children23.drop 11).take 8).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b23_1_w.1, by decide +kernel⟩

lemma b23_2 : ((children23.drop 11).take 8).all (fun t => !(boundedSearch 9 t)) = true := b23_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b23_3_w : {_u : Unit // ((children23.drop 19).take 11).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b23_2_w.1, by decide +kernel⟩

lemma b23_3 : ((children23.drop 19).take 11).all (fun t => !(boundedSearch 9 t)) = true := b23_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b23_4_w : {_u : Unit // ((children23.drop 30).take 5).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b23_3_w.1, by decide +kernel⟩

lemma b23_4 : ((children23.drop 30).take 5).all (fun t => !(boundedSearch 9 t)) = true := b23_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b23_5_w : {_u : Unit // ((children23.drop 35).take 13).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b23_4_w.1, by decide +kernel⟩

lemma b23_5 : ((children23.drop 35).take 13).all (fun t => !(boundedSearch 9 t)) = true := b23_5_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b23_6_w : {_u : Unit // ((children23.drop 48).take 5).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b23_5_w.1, by decide +kernel⟩

lemma b23_6 : ((children23.drop 48).take 5).all (fun t => !(boundedSearch 9 t)) = true := b23_6_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b23_7_w : {_u : Unit // (children23.drop 53).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b23_6_w.1, by decide +kernel⟩

lemma b23_7 : (children23.drop 53).all (fun t => !(boundedSearch 9 t)) = true := b23_7_w.2

lemma tail23_7 : (children23.drop 53).all (fun t => !(boundedSearch 9 t)) = true := b23_7

lemma tail23_6 : (children23.drop 48).all (fun t => !(boundedSearch 9 t)) = true := all_next children23 (fun t => !(boundedSearch 9 t)) 48 5 b23_6 tail23_7

lemma tail23_5 : (children23.drop 35).all (fun t => !(boundedSearch 9 t)) = true := all_next children23 (fun t => !(boundedSearch 9 t)) 35 13 b23_5 tail23_6

lemma tail23_4 : (children23.drop 30).all (fun t => !(boundedSearch 9 t)) = true := all_next children23 (fun t => !(boundedSearch 9 t)) 30 5 b23_4 tail23_5

lemma tail23_3 : (children23.drop 19).all (fun t => !(boundedSearch 9 t)) = true := all_next children23 (fun t => !(boundedSearch 9 t)) 19 11 b23_3 tail23_4

lemma tail23_2 : (children23.drop 11).all (fun t => !(boundedSearch 9 t)) = true := all_next children23 (fun t => !(boundedSearch 9 t)) 11 8 b23_2 tail23_3

lemma tail23_1 : (children23.drop 8).all (fun t => !(boundedSearch 9 t)) = true := all_next children23 (fun t => !(boundedSearch 9 t)) 8 3 b23_1 tail23_2

lemma tail23_0 : (children23.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children23 (fun t => !(boundedSearch 9 t)) 0 8 b23_0 tail23_1

lemma startChecked23 : (!(boundedSearch 10 start23)) = true := fromChildren 8 start23 (by decide +kernel) (by simpa only [List.drop_zero, children23] using tail23_0)

def children24 : List (List ℕ) := kidsL 9 start24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b24_0_w : {_u : Unit // ((children24.drop 0).take 6).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b23_7_w.1, by decide +kernel⟩

lemma b24_0 : ((children24.drop 0).take 6).all (fun t => !(boundedSearch 9 t)) = true := b24_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b24_1_w : {_u : Unit // ((children24.drop 6).take 9).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b24_0_w.1, by decide +kernel⟩

lemma b24_1 : ((children24.drop 6).take 9).all (fun t => !(boundedSearch 9 t)) = true := b24_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b24_2_w : {_u : Unit // ((children24.drop 15).take 12).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b24_1_w.1, by decide +kernel⟩

lemma b24_2 : ((children24.drop 15).take 12).all (fun t => !(boundedSearch 9 t)) = true := b24_2_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b24_3_w : {_u : Unit // ((children24.drop 27).take 14).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b24_2_w.1, by decide +kernel⟩

lemma b24_3 : ((children24.drop 27).take 14).all (fun t => !(boundedSearch 9 t)) = true := b24_3_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b24_4_w : {_u : Unit // ((children24.drop 41).take 3).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b24_3_w.1, by decide +kernel⟩

lemma b24_4 : ((children24.drop 41).take 3).all (fun t => !(boundedSearch 9 t)) = true := b24_4_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b24_5_w : {_u : Unit // (children24.drop 44).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b24_4_w.1, by decide +kernel⟩

lemma b24_5 : (children24.drop 44).all (fun t => !(boundedSearch 9 t)) = true := b24_5_w.2

lemma tail24_5 : (children24.drop 44).all (fun t => !(boundedSearch 9 t)) = true := b24_5

lemma tail24_4 : (children24.drop 41).all (fun t => !(boundedSearch 9 t)) = true := all_next children24 (fun t => !(boundedSearch 9 t)) 41 3 b24_4 tail24_5

lemma tail24_3 : (children24.drop 27).all (fun t => !(boundedSearch 9 t)) = true := all_next children24 (fun t => !(boundedSearch 9 t)) 27 14 b24_3 tail24_4

lemma tail24_2 : (children24.drop 15).all (fun t => !(boundedSearch 9 t)) = true := all_next children24 (fun t => !(boundedSearch 9 t)) 15 12 b24_2 tail24_3

lemma tail24_1 : (children24.drop 6).all (fun t => !(boundedSearch 9 t)) = true := all_next children24 (fun t => !(boundedSearch 9 t)) 6 9 b24_1 tail24_2

lemma tail24_0 : (children24.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children24 (fun t => !(boundedSearch 9 t)) 0 6 b24_0 tail24_1

lemma startChecked24 : (!(boundedSearch 10 start24)) = true := fromChildren 8 start24 (by decide +kernel) (by simpa only [List.drop_zero, children24] using tail24_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked25_w : {_u : Unit // (!(boundedSearch 10 start25)) = true} := ⟨b24_5_w.1, by decide +kernel⟩

lemma startChecked25 : (!(boundedSearch 10 start25)) = true := startChecked25_w.2

def children26 : List (List ℕ) := kidsL 9 start26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b26_0_w : {_u : Unit // ((children26.drop 0).take 24).all (fun t => !(boundedSearch 9 t)) = true} := ⟨startChecked25_w.1, by decide +kernel⟩

lemma b26_0 : ((children26.drop 0).take 24).all (fun t => !(boundedSearch 9 t)) = true := b26_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b26_1_w : {_u : Unit // (children26.drop 24).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b26_0_w.1, by decide +kernel⟩

lemma b26_1 : (children26.drop 24).all (fun t => !(boundedSearch 9 t)) = true := b26_1_w.2

lemma tail26_1 : (children26.drop 24).all (fun t => !(boundedSearch 9 t)) = true := b26_1

lemma tail26_0 : (children26.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children26 (fun t => !(boundedSearch 9 t)) 0 24 b26_0 tail26_1

lemma startChecked26 : (!(boundedSearch 10 start26)) = true := fromChildren 8 start26 (by decide +kernel) (by simpa only [List.drop_zero, children26] using tail26_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked27_w : {_u : Unit // (!(boundedSearch 10 start27)) = true} := ⟨b26_1_w.1, by decide +kernel⟩

lemma startChecked27 : (!(boundedSearch 10 start27)) = true := startChecked27_w.2

def children28 : List (List ℕ) := kidsL 9 start28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b28_0_w : {_u : Unit // ((children28.drop 0).take 23).all (fun t => !(boundedSearch 9 t)) = true} := ⟨startChecked27_w.1, by decide +kernel⟩

lemma b28_0 : ((children28.drop 0).take 23).all (fun t => !(boundedSearch 9 t)) = true := b28_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b28_1_w : {_u : Unit // (children28.drop 23).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b28_0_w.1, by decide +kernel⟩

lemma b28_1 : (children28.drop 23).all (fun t => !(boundedSearch 9 t)) = true := b28_1_w.2

lemma tail28_1 : (children28.drop 23).all (fun t => !(boundedSearch 9 t)) = true := b28_1

lemma tail28_0 : (children28.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children28 (fun t => !(boundedSearch 9 t)) 0 23 b28_0 tail28_1

lemma startChecked28 : (!(boundedSearch 10 start28)) = true := fromChildren 8 start28 (by decide +kernel) (by simpa only [List.drop_zero, children28] using tail28_0)

def children29 : List (List ℕ) := kidsL 9 start29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b29_0_w : {_u : Unit // ((children29.drop 0).take 22).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b28_1_w.1, by decide +kernel⟩

lemma b29_0 : ((children29.drop 0).take 22).all (fun t => !(boundedSearch 9 t)) = true := b29_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b29_1_w : {_u : Unit // ((children29.drop 22).take 28).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b29_0_w.1, by decide +kernel⟩

lemma b29_1 : ((children29.drop 22).take 28).all (fun t => !(boundedSearch 9 t)) = true := b29_1_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b29_2_w : {_u : Unit // (children29.drop 50).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b29_1_w.1, by decide +kernel⟩

lemma b29_2 : (children29.drop 50).all (fun t => !(boundedSearch 9 t)) = true := b29_2_w.2

lemma tail29_2 : (children29.drop 50).all (fun t => !(boundedSearch 9 t)) = true := b29_2

lemma tail29_1 : (children29.drop 22).all (fun t => !(boundedSearch 9 t)) = true := all_next children29 (fun t => !(boundedSearch 9 t)) 22 28 b29_1 tail29_2

lemma tail29_0 : (children29.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children29 (fun t => !(boundedSearch 9 t)) 0 22 b29_0 tail29_1

lemma startChecked29 : (!(boundedSearch 10 start29)) = true := fromChildren 8 start29 (by decide +kernel) (by simpa only [List.drop_zero, children29] using tail29_0)

def children30 : List (List ℕ) := kidsL 9 start30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b30_0_w : {_u : Unit // ((children30.drop 0).take 21).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b29_2_w.1, by decide +kernel⟩

lemma b30_0 : ((children30.drop 0).take 21).all (fun t => !(boundedSearch 9 t)) = true := b30_0_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def b30_1_w : {_u : Unit // (children30.drop 21).all (fun t => !(boundedSearch 9 t)) = true} := ⟨b30_0_w.1, by decide +kernel⟩

lemma b30_1 : (children30.drop 21).all (fun t => !(boundedSearch 9 t)) = true := b30_1_w.2

lemma tail30_1 : (children30.drop 21).all (fun t => !(boundedSearch 9 t)) = true := b30_1

lemma tail30_0 : (children30.drop 0).all (fun t => !(boundedSearch 9 t)) = true := all_next children30 (fun t => !(boundedSearch 9 t)) 0 21 b30_0 tail30_1

lemma startChecked30 : (!(boundedSearch 10 start30)) = true := fromChildren 8 start30 (by decide +kernel) (by simpa only [List.drop_zero, children30] using tail30_0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked31_w : {_u : Unit // (!(boundedSearch 10 start31)) = true} := ⟨b30_1_w.1, by decide +kernel⟩

lemma startChecked31 : (!(boundedSearch 10 start31)) = true := startChecked31_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked32_w : {_u : Unit // (!(boundedSearch 10 start32)) = true} := ⟨startChecked31_w.1, by decide +kernel⟩

lemma startChecked32 : (!(boundedSearch 10 start32)) = true := startChecked32_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked33_w : {_u : Unit // (!(boundedSearch 10 start33)) = true} := ⟨startChecked32_w.1, by decide +kernel⟩

lemma startChecked33 : (!(boundedSearch 10 start33)) = true := startChecked33_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked34_w : {_u : Unit // (!(boundedSearch 10 start34)) = true} := ⟨startChecked33_w.1, by decide +kernel⟩

lemma startChecked34 : (!(boundedSearch 10 start34)) = true := startChecked34_w.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def startChecked35_w : {_u : Unit // (!(boundedSearch 10 start35)) = true} := ⟨startChecked34_w.1, by decide +kernel⟩

lemma startChecked35 : (!(boundedSearch 10 start35)) = true := startChecked35_w.2

theorem initialStatesChecked : initialStates.all (fun s => !(boundedSearch 10 s)) = true := by
  rw [starts_exact]
  simp only [starts, List.all_cons, List.all_nil, startChecked0,startChecked1,startChecked2,startChecked3,startChecked4,startChecked5,startChecked6,startChecked7,startChecked8,startChecked9,startChecked10,startChecked11,startChecked12,startChecked13,startChecked14,startChecked15,startChecked16,startChecked17,startChecked18,startChecked19,startChecked20,startChecked21,startChecked22,startChecked23,startChecked24,startChecked25,startChecked26,startChecked27,startChecked28,startChecked29,startChecked30,startChecked31,startChecked32,startChecked33,startChecked34,startChecked35, Bool.and_self]

theorem initialStatesExcluded (s : List ℕ) (hs : s ∈ initialStates) (hd : s.Nodup) :
    ¬ live bopP uopP M60 10 s.toFinset := by
  intro h
  have impossible := List.all_eq_true.mp initialStatesChecked s hs
  rw [boundedSearch_complete 10 s hd h] at impossible
  exact Bool.noConfusion impossible

theorem excludeSmaller (C : Circuit) (hF : FanInTwo C) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (8623202 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have gatesOk : ∀ g ∈ C.gates, okGateN g := by
    intro g hg
    exact ⟨(hF g hg).1, (hF g hg).2, by simp [NT]⟩
  have hinv : ∀ i, inAvail inputCodes.toFinset (beh sampleInputs i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp codesCover i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond inputWidth (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates sampleInputs) C.output = M60 := by
    rw [← sampleTarget, beh, stepAll_eq, List.map_map]
    congr 1; unfold sampleInputs; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates gatesOk 10 sampleInputs inputCodes.toFinset inputWidth sampleCount hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := inputCodes.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ inputCodes.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := codesDistinct.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 10 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 10 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : eligibleStart l = true := by
    unfold eligibleStart
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (10 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ initialStates := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact initialStatesExcluded l hl_root hl_nd hlive'

end PEqualNP.Outside.V_meta_123584__k11

theorem PEqualNP.Outside.V_meta_123584__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8623202 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8623202 (5 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_123584__k11.witness, PEqualNP.Outside.V_meta_123584__k11.witnessFit, by decide, by decide, by decide +kernel⟩
  · intro C hfan _ hrep
    by_contra! small
    exact PEqualNP.Outside.V_meta_123584__k11.excludeSmaller C hfan (by omega) hrep
