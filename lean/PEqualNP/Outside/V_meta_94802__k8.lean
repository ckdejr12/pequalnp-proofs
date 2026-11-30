import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_94802__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

variable {n : ℕ}

-- The support-counting argument adapts the Apache-2.0 circuit Support helper in open-goat/pequalnp-proofs.
-- The contribution is to charge only binary gates and normalize the effective reads of NOT via its semantics.

def activeInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def gateCost (g : Gate) : ℕ :=
  match g.op with
  | .not => 0
  | _ => 1

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem active_eval (g : Gate) (w : List Bool) :
    g.op.eval (g.inputs.map fun i => w.getD i false) =
      g.op.eval ((activeInputs g).map fun i => w.getD i false) := by
  rcases g with ⟨op, ins⟩
  cases op <;> try rfl
  cases ins <;> rfl

theorem active_bound (g : Gate) (hlen : g.inputs.length ≤ 2) :
    (activeInputs g).length ≤ gateCost g + 1 := by
  rcases g with ⟨op, ins⟩
  cases op <;> try exact hlen
  simp [activeInputs, gateCost]

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

/-- The support of a gate: the union of the supports of the wires it reads. -/
def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  ((activeInputs g).map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ activeInputs g, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

/-- The supports of all wires, starting from the supports `L` of the wires present. -/
def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

/-- The supports of the input wires: input `i` has support `{i}`. -/
def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

/-- Wire lists `w`, `w'` (for the inputs `x`, `y`) agree on every wire whose support `x` and
`y` agree on. -/
def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      rw [active_eval g w, active_eval g w']
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

/-- Any set `W` of wires has a joint support of size at most `t + |W|`. -/
def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : (activeInputs g).length ≤ gateCost g + 1)
    (h : Cnt t L) : Cnt (t + gateCost g) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ (activeInputs g).toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ (activeInputs g).toFinset).card ≤ (W.card - 1) + (gateCost g + 1) := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ (activeInputs g).toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

def weight : List Gate → ℕ
  | [] => 0
  | g :: gs => gateCost g + weight gs

theorem all_branch (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, g.inputs.length ≤ 2) → Cnt t L → Cnt (t + weight gs) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; simpa [weight, suppsFrom] using h
  | cons g gs ih =>
    intro t L hlen h
    have hs := cnt_step t L g (active_bound g (hlen g (by simp))) h
    have hr := ih (t + gateCost g) (L ++ [gateSupp L g])
      (fun a ha => hlen a (List.mem_cons_of_mem _ ha)) hs
    change Cnt (t + weight (g :: gs)) (suppsFrom gs (L ++ [gateSupp L g]))
    simpa [weight, Nat.add_assoc] using hr

theorem gate_cost_le (g : Gate) : gateCost g ≤ 1 := by
  unfold gateCost
  split <;> decide

theorem weight_le (gs : List Gate) : weight gs ≤ gs.length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    have hg := gate_cost_le g
    simp only [weight, List.length_cons]
    omega

theorem weight_lt (gs : List Gate) (h : ∃ g ∈ gs, g.op = .not) :
    weight gs < gs.length := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    obtain ⟨b, hb, op⟩ := h
    rcases List.mem_cons.mp hb with eq | tail
    · subst b
      have hs := weight_le gs
      simp only [weight, gateCost, op, zero_add, List.length_cons]
      omega
    · have ht := ih ⟨b, tail, op⟩
      have hg := gate_cost_le g
      simp only [weight, List.length_cons]
      omega

theorem n_le_weight (C : Circuit) (f : (Fin n → Bool) → Bool) (hC : FanInTwo C)
    (ev : ∀ x, C.eval (List.ofFn x) = f x)
    (dep : ∀ i, ∃ x, f (Function.update x i (!x i)) ≠ f x) :
    n ≤ weight C.gates + 1 := by
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := dep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← ev, ← ev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]
    simp
  have hc := all_branch C.gates 0 (inputSupps n) (fun g hg => (hC g hg).2)
    cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  exact hc

theorem and_or_non_decreasing (g : Gate) (u v : List Bool)
    (hop : g.op = .and ∨ g.op = .or)
    (mono : ∀ i, u.getD i false = true → v.getD i false = true)
    (ht : g.op.eval (g.inputs.map fun i => u.getD i false) = true) :
    g.op.eval (g.inputs.map fun i => v.getD i false) = true := by
  have hMap :
      ∀ i ∈ g.inputs, u.getD i false = true → v.getD i false = true :=
    fun i _ => mono i
  rcases hop with h | h
  · simp only [h, GateOp.eval, List.all_map, Function.comp_apply, id_eq, List.all_eq_true] at ht ⊢
    exact fun i hi => hMap i hi (ht i hi)
  · simp only [h, GateOp.eval, List.any_map, Function.comp_apply, id_eq, List.any_eq_true] at ht ⊢
    obtain ⟨i, hi, hv⟩ := ht
    exact ⟨i, hi, hMap i hi hv⟩

theorem monotone_wires (gs : List Gate) (u v : List Bool)
    (hop : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) (hlen : u.length = v.length)
    (mono : ∀ i, u.getD i false = true → v.getD i false = true) :
    ∀ i, (wiresFrom gs u).getD i false = true → (wiresFrom gs v).getD i false = true := by
  induction gs generalizing u v with
  | nil => exact mono
  | cons g gs ih =>
    simp only [wiresFrom, List.foldl_cons]
    apply ih _ _ (fun b hb => hop b (List.mem_cons_of_mem _ hb)) (by simp [hlen])
    intro i he
    by_cases h : i = u.length
    · subst i
      rw [getD_snoc_eq] at he
      rw [hlen, getD_snoc_eq]
      exact and_or_non_decreasing g u v (hop g (by simp)) mono he
    · rw [getD_snoc_ne _ _ _ _ h] at he
      rw [getD_snoc_ne _ _ _ _ (by simpa [← hlen] using h)]
      exact mono _ he

def f (x : Fin 7 → Bool) : Bool :=
  (286332245 * 2 ^ 96 + 290788693 * 2 ^ 64 + 353703253 * 2 ^ 32 + 357897557 : ℕ).testBit
    (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [4,5]⟩, ⟨.or, [3,7]⟩, ⟨.and, [4,6]⟩, ⟨.or, [2,9]⟩, ⟨.and, [8,10]⟩, ⟨.and, [1,11]⟩, ⟨.or, [0,12]⟩, ⟨.not, [13]⟩],14⟩

theorem basis : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem works : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = f x := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem dependent : ∀ i : Fin 7, ∃ x : Fin 7 → Bool,
    f (Function.update x i (!x i)) ≠ f x := by decide +kernel

theorem has_not (C : Circuit) (hC : FanInTwo C)
    (he : ∀ x, C.eval (List.ofFn x) = f x) :
    ∃ g ∈ C.gates, g.op = .not := by
  by_contra h
  have andOr : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    obtain ⟨hop, _⟩ := hC g hg
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at hop
    rcases hop with ha | ho | hn
    · exact Or.inl ha
    · exact Or.inr ho
    · exact False.elim (h ⟨g, hg, hn⟩)
  let w : List Bool := List.ofFn (fun _ : Fin 7 => false)
  let v : List Bool := List.ofFn (fun _ : Fin 7 => true)
  have h0 : (wiresFrom C.gates w).getD C.output false = true :=
    (he (fun _ => false)).trans (by decide)
  have h1 : (wiresFrom C.gates v).getD C.output false = false :=
    (he (fun _ => true)).trans (by decide)
  have starts : ∀ i, w.getD i false = true → v.getD i false = true := by
    intro i hi
    have hz : w.getD i false = false := by
      change (List.ofFn (fun _ : Fin 7 => false)).getD i false = false
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      split <;> rfl
    rw [hz] at hi
    contradiction
  have hmono := monotone_wires C.gates w v andOr (by simp [w,v]) starts C.output h0
  rw [h1] at hmono
  contradiction

/-- A frontier replaces an output request by a set of wires before the gates.
A gate with at most two effective inputs grows this set by at most one. -/
theorem frontier (gs : List Gate) (hlen : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (m : ℕ) (W : Finset ℕ) : ∃ U : Finset ℕ, U.card ≤ weight gs + W.card ∧
    ∀ u v : List Bool, u.length = m → v.length = m →
      (∀ j ∈ U, u.getD j false = v.getD j false) →
      ∀ j ∈ W, (wiresFrom gs u).getD j false = (wiresFrom gs v).getD j false := by
  induction gs generalizing m W with
  | nil => exact ⟨W, by simp [weight], fun u v _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨V, hV, useV⟩ := ih (fun b hb => hlen b (List.mem_cons_of_mem _ hb)) (m + 1) W
    by_cases hm : m ∈ V
    · refine ⟨V.erase m ∪ (activeInputs g).toFinset, ?_, ?_⟩
      · have hp := Finset.card_pos.mpr ⟨m, hm⟩
        have h := Finset.card_union_le (V.erase m) (activeInputs g).toFinset
        rw [Finset.card_erase_of_mem hm] at h
        have := (List.toFinset_card_le (activeInputs g)).trans (active_bound g (hlen g (by simp)))
        simp only [weight]
        omega
      · intro u v hu hv h
        simp only [wiresFrom, List.foldl_cons]
        apply useV _ _ (by simp [hu]) (by simp [hv])
        intro j hj
        by_cases he : j = m
        · rw [he, ← hu, getD_snoc_eq, hu, ← hv, getD_snoc_eq]
          rw [active_eval g u, active_eval g v]
          congr 1
          exact List.map_congr_left fun a ha => h a (Finset.mem_union_right _ (List.mem_toFinset.mpr ha))
        · rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
          exact h j (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he, hj⟩))
    · refine ⟨V, by have := gate_cost_le g; simp only [weight]; omega, ?_⟩
      intro u v hu hv h
      simp only [wiresFrom, List.foldl_cons]
      apply useV _ _ (by simp [hu]) (by simp [hv])
      intro j hj
      have hn : j ≠ m := fun e => hm (e ▸ hj)
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h j hj

/-- A wire before the first AND or OR is either a signed input or a constant. -/
abbrev Atom (n : ℕ) := Option (Fin n) × Bool

def atomDefault : Atom n := (none, false)

def Atom.read (x : Fin n → Bool) (a : Atom n) : Bool :=
  match a.1 with
  | none => a.2
  | some i => x i != a.2

def Atom.flip (a : Atom n) : Atom n := (a.1, !a.2)

theorem read_flip (x : Fin n → Bool) (a : Atom n) : a.flip.read x = !a.read x := by
  rcases a with ⟨i, b⟩
  cases i <;> cases b <;> simp [Atom.flip, Atom.read]

def headAtom (v : List (Atom n)) : List ℕ → Atom n
  | [] => atomDefault
  | j :: _ => v.getD j atomDefault

def atomWires (gs : List Gate) (v : List (Atom n)) : List (Atom n) :=
  gs.foldl (fun v g => v ++ [(headAtom v g.inputs).flip]) v

def atoms (n : ℕ) : List (Atom n) := List.ofFn fun i => (some i, false)

theorem read_getD (x : Fin n → Bool) (v : List (Atom n)) (j : ℕ) :
    (v.map (Atom.read x)).getD j false = (v.getD j atomDefault).read x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases v[j]? <;> rfl

theorem read_atoms (x : Fin n → Bool) : (atoms n).map (Atom.read x) = List.ofFn x := by
  rw [atoms, List.map_ofFn]
  congr 1
  funext i
  simp [Function.comp_apply, Atom.read]

theorem read_atomWires (gs : List Gate) (hn : ∀ g ∈ gs, g.op = .not)
    (x : Fin n → Bool) (v : List (Atom n)) :
    (atomWires gs v).map (Atom.read x) = wiresFrom gs (v.map (Atom.read x)) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    have ho := hn g (by simp)
    simp only [atomWires, wiresFrom, List.foldl_cons]
    change (atomWires gs _).map _ = wiresFrom gs _
    rw [ih (fun b hb => hn b (List.mem_cons_of_mem _ hb))]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, ho, GateOp.eval, read_flip]
    cases hi : g.inputs with
    | nil => rfl
    | cons j l =>
      change v.map (Atom.read x) ++ [!(v.getD j atomDefault).read x] =
        v.map (Atom.read x) ++ [!((v.map (Atom.read x)).getD j false)]
      rw [read_getD]

theorem first_binary (gs : List Gate) (h : 0 < weight gs) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ b ∈ pre, b.op = .not) ∧ g.op ≠ .not := by
  induction gs with
  | nil => simp [weight] at h
  | cons g gs ih =>
    by_cases hnot : g.op = .not
    · have hp : 0 < weight gs := by simpa [weight, gateCost, hnot] using h
      obtain ⟨pre,b,post,hgs,hn,hb⟩ := ih hp
      exact ⟨g :: pre,b,post,congrArg (g :: ·) hgs, by simpa [hnot] using hn,hb⟩
    · exact ⟨[], g, gs, rfl, by simp, hnot⟩

theorem weight_append (xs ys : List Gate) : weight (xs ++ ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons g gs ih => simp [weight, ih, Nat.add_assoc]

theorem eval_eq_if_unused (x y : Fin n → Bool) (a : Atom n)
    (h : ∀ i, a.1 = some i → x i = y i) : a.read x = a.read y := by
  rcases a with ⟨i,b⟩
  cases i with
  | none => rfl
  | some i => have := h i rfl; simp [Atom.read, this]

/-- Toggling both inputs with opposite signed values exchanges the two values. -/
def togglePair (i j : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun k => if k = i ∨ k = j then ! x k else x k

def PairCollision (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (i j : Fin n), i ≠ j → ∀ (s t : Bool), ∃ x,
    f x ≠ f (togglePair i j x) ∧ (x i != s) ≠ (x j != t)

theorem eval_same_after_toggle (x : Fin n → Bool) (i j : Fin n) (s t : Bool) (op : GateOp)
    (hop : op = .and ∨ op = .or) (h : (x i != s) ≠ (x j != t)) :
    op.eval [(x i != s), (x j != t)] =
      op.eval [((togglePair i j x) i != s), ((togglePair i j x) j != t)] := by
  simp only [togglePair, true_or, or_true, ite_true]
  rcases hop with rfl | rfl <;> cases hx : x i <;> cases hy : x j <;> cases s <;> cases t <;>
    simp_all [GateOp.eval]

theorem two_atoms (A : List (Atom n)) (hlen : A.length ≤ 2) (i j : Fin n) (hij : i ≠ j)
    (hi : ∃ a ∈ A, a.1 = some i) (hj : ∃ a ∈ A, a.1 = some j) :
    ∃ a b, A = [a,b] ∧ ((a.1 = some i ∧ b.1 = some j) ∨ (a.1 = some j ∧ b.1 = some i)) := by
  rcases A with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hi
  · simp at hi hj
    exact (hij (Option.some.inj (hi.symm.trans hj))).elim
  · have he : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at hlen
      omega
    subst rest
    obtain ⟨a₁, h₁, hᵢ⟩ := hi
    obtain ⟨a₂, h₂, hⱼ⟩ := hj
    have hmem : ∀ z ∈ [a,b], z = a ∨ z = b := by simp
    refine ⟨a,b,rfl,?_⟩
    rcases hmem a₁ h₁ with rfl | rfl <;> rcases hmem a₂ h₂ with rfl | rfl
    · exact (hij (Option.some.inj (hᵢ.symm.trans hⱼ))).elim
    · exact Or.inl ⟨hᵢ,hⱼ⟩
    · exact Or.inr ⟨hⱼ,hᵢ⟩
    · exact (hij (Option.some.inj (hᵢ.symm.trans hⱼ))).elim

def origin (a : Atom n) : Finset (Fin n) :=
  match a.1 with
  | none => ∅
  | some i => {i}

theorem mem_origin (a : Atom n) (i : Fin n) : i ∈ origin a ↔ a.1 = some i := by
  rcases a with ⟨u,b⟩
  cases u <;> simp [origin, eq_comm]

theorem origin_card (a : Atom n) : (origin a).card ≤ 1 := by
  rcases a with ⟨u,b⟩
  cases u <;> simp [origin]

/-- Six binary gates cannot distinguish every signed swap of seven essential inputs.
After the first binary gate, a six-wire frontier has room for at most five ordinary
input sources besides that gate's output. Its two remaining input sources are
therefore combined into a single wire before the rest of the circuit can read them. -/
theorem lower_by_collision (C : Circuit) (f : (Fin 7 → Bool) → Bool) (hC : FanInTwo C)
    (ev : ∀ x, C.eval (List.ofFn x) = f x)
    (dep : ∀ i, ∃ x, f (Function.update x i (!x i)) ≠ f x)
    (asymm : PairCollision f) : 7 ≤ weight C.gates := by
  by_contra! small
  have many := n_le_weight C f hC ev dep
  obtain ⟨pre,g,post,hgates,hpre,hg⟩ := first_binary C.gates (by omega)
  have gm : g ∈ C.gates := by rw [hgates]; simp
  have go : g.op = .and ∨ g.op = .or := by
    have hh := (hC g gm).1
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at hh
    rcases hh with ha | ho | hn
    · exact Or.inl ha
    · exact Or.inr ho
    · exact (hg hn).elim
  have gc : gateCost g = 1 := by rcases go with ho | ho <;> simp [gateCost, ho]
  have costPost : weight post ≤ 5 := by
    rw [hgates, weight_append, weight, gc] at small
    omega
  have hpost : ∀ b ∈ post, b.inputs.length ≤ 2 := by
    intro b hb
    apply (hC b ?_).2
    rw [hgates]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  let V := atomWires pre (atoms 7)
  let r := V.length
  obtain ⟨U,hU,useU⟩ := frontier post hpost (r + 1) {C.output}
  have hUs : U.card ≤ 6 := by
    simp at hU
    omega
  let A := g.inputs.map fun j => V.getD j atomDefault
  let newValue (x : Fin 7 → Bool) := g.op.eval (A.map (Atom.read x))
  let finalPrefix (x : Fin 7 → Bool) := V.map (Atom.read x) ++ [newValue x]
  have prefixLen (x : Fin 7 → Bool) : (finalPrefix x).length = r+1 := by simp [finalPrefix, r]
  have prefixEq (x : Fin 7 → Bool) :
      f x = (wiresFrom post (finalPrefix x)).getD C.output false := by
    rw [← ev]
    change (wiresFrom C.gates (List.ofFn x)).getD C.output false = _
    rw [hgates]
    have he := read_atomWires pre hpre x (atoms 7)
    rw [read_atoms] at he
    change V.map (Atom.read x) = _ at he
    have happ : wiresFrom (pre ++ g :: post) (List.ofFn x) =
        wiresFrom post (wiresFrom pre (List.ofFn x) ++
          [g.op.eval (g.inputs.map fun j => (wiresFrom pre (List.ofFn x)).getD j false)]) := by
      simp [wiresFrom]
    rw [happ, ← he]
    have eq_g : g.op.eval (g.inputs.map fun j => (V.map (Atom.read x)).getD j false) = newValue x := by
      unfold newValue A
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      exact read_getD x V j
    rw [eq_g]
  let S (W : Finset ℕ) := W.biUnion fun j => origin (V.getD j atomDefault)
  have supportCard (W : Finset ℕ) : (S W).card ≤ W.card := by
    apply Finset.card_biUnion_le.trans
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a _ => origin_card (V.getD a atomDefault)
  have combine (x y : Fin 7 → Bool)
      (same : ∀ i ∈ S (U.erase r), x i = y i)
      (gateSame : r ∈ U → newValue x = newValue y) : f x = f y := by
    rw [prefixEq x, prefixEq y]
    apply useU _ _ (prefixLen x) (prefixLen y) _ C.output (by simp)
    intro j hj
    by_cases e : j = r
    · rw [e]
      simpa [finalPrefix, r] using gateSame (e ▸ hj)
    · simp only [finalPrefix]
      rw [getD_snoc_ne _ _ _ _ (by simpa [r] using e),
        getD_snoc_ne _ _ _ _ (by simpa [r] using e), read_getD, read_getD]
      apply eval_eq_if_unused
      intro i hi
      apply same
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨e,hj⟩, (mem_origin _ _).2 hi⟩
  have bg_needed : r ∈ U := by
    by_contra hb
    have hcard := supportCard (U.erase r)
    obtain ⟨i, hi⟩ : ∃ i, i ∉ S (U.erase r) := by
      by_contra! hall
      have hh : S (U.erase r) = Finset.univ := Finset.eq_univ_of_forall hall
      rw [hh, Finset.erase_eq_of_notMem hb] at hcard
      simp at hcard
      omega
    obtain ⟨x,hx⟩ := dep i
    exact hx (combine _ x (fun j hj => Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) (!x i) x) (fun hr => (hb hr).elim))
  have represent (i : Fin 7) (hi : i ∉ S (U.erase r)) : ∃ a ∈ A, a.1 = some i := by
    by_contra! hh
    obtain ⟨x,hx⟩ := dep i
    apply hx
    apply combine _ x (fun j hj => Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) (!x i) x)
    intro _
    unfold newValue
    congr 1
    apply List.map_congr_left
    intro a ha
    apply eval_eq_if_unused
    intro j hja
    exact Function.update_of_ne (show j ≠ i from fun e => hh a ha (e ▸ hja)) (!x i) x
  have hSmall : (S (U.erase r)).card ≤ 5 := by
    have h := supportCard (U.erase r)
    rw [Finset.card_erase_of_mem bg_needed] at h
    omega
  have hs : ((S (U.erase r))ᶜ).card > 1 := by
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i,j,hi,hj,hij⟩ := Finset.one_lt_card_iff.mp hs
  change i ∈ (S (U.erase r))ᶜ at hi
  change j ∈ (S (U.erase r))ᶜ at hj
  have hi' := Finset.mem_compl.mp hi
  have hj' := Finset.mem_compl.mp hj
  have haLen : A.length ≤ 2 := by simpa [A] using (hC g gm).2
  obtain ⟨a,b,hA,split⟩ := two_atoms A haLen i j hij (represent i hi') (represent j hj')
  have contradict (i j : Fin 7) (hij : i ≠ j) (hi : i ∉ S (U.erase r))
      (hj : j ∉ S (U.erase r)) (ha : a.1 = some i) (hb : b.1 = some j) : False := by
    obtain ⟨x,hx,hs⟩ := asymm i j hij a.2 b.2
    apply hx
    apply combine x (togglePair i j x)
    · intro k hk
      simp [togglePair, show k ≠ i from fun e => hi (e ▸ hk), show k ≠ j from fun e => hj (e ▸ hk)]
    · intro _
      simpa [newValue, hA, Atom.read, ha, hb] using eval_same_after_toggle x i j a.2 b.2 g.op go hs
  rcases split with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact contradict i j hij hi' hj' ha hb
  · exact contradict j i hij.symm hj' hi' ha hb

/-- An input certificate for each ordered pair and each required input parity. -/
def collisionRows : List ℕ :=
  [
    0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1,
    0, 1, 0, 0, 8, 90, 4, 54, 12, 14, 12, 14, 12, 14,
    0, 1, 8, 90, 0, 0, 2, 54, 10, 14, 10, 14, 10, 14,
    0, 1, 4, 54, 2, 54, 0, 0, 6, 14, 6, 14, 6, 14,
    0, 1, 12, 14, 10, 14, 6, 14, 0, 0, 6, 90, 10, 54,
    0, 1, 12, 14, 10, 14, 6, 14, 6, 90, 0, 0, 18, 54,
    0, 1, 12, 14, 10, 14, 6, 14, 10, 54, 18, 54, 0, 0]

def collisionInput (i j : Fin 7) (s t : Bool) : Fin 7 → Bool :=
  fun k => (collisionRows.getD (14 * i.val + 2 * j.val + (if s = t then 1 else 0)) 0).testBit k.val

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem certifiedCollisions : ∀ (i j : Fin 7), i ≠ j → ∀ (s t : Bool),
    f (collisionInput i j s t) ≠ f (togglePair i j (collisionInput i j s t)) ∧
      (collisionInput i j s t i != s) ≠ (collisionInput i j s t j != t) := by decide +kernel

theorem collision : PairCollision f := by
  intro i j h s t
  exact ⟨collisionInput i j s t, certifiedCollisions i j h s t⟩

theorem exact_size : HasCircuitSize 7 f 8 ∧ ∀ t, HasCircuitSize 7 f t → 8 ≤ t := by
  refine ⟨⟨witness, basis, by decide, works⟩, ?_⟩
  rintro t ⟨C, hC, hsize, heval⟩
  have b := lower_by_collision C f hC heval dependent collision
  have g := weight_lt C.gates (has_not C hC heval)
  have sz : C.gates.length = C.size := rfl
  omega

end PEqualNP.Outside.V_meta_94802__k8

theorem PEqualNP.Outside.V_meta_94802__k8 :
    PEqualNP.MetaComplexity.HasCircuitSize 7
      (fun x : Fin 7 → Bool => (286332245 * 2 ^ 96 + 290788693 * 2 ^ 64 + 353703253 * 2 ^ 32 + 357897557 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7
      (fun x : Fin 7 → Bool => (286332245 * 2 ^ 96 + 290788693 * 2 ^ 64 + 353703253 * 2 ^ 32 + 357897557 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  PEqualNP.Outside.V_meta_94802__k8.exact_size
