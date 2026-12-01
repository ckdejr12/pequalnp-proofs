import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119199

namespace CertificateWords
def fromWords (words : List ℕ) : ℕ :=
  words.foldl (fun value limb => value * 2 ^ 64 + limb) 0
end CertificateWords

namespace Known
namespace Core

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''

def fix {n : ℕ} (f : BFn n) (p : Fin n) (b : Bool) : BFn n :=
  fun x => f (Function.update x p b)

def depends {n : ℕ} (f : BFn n) (p : Fin n) : Prop :=
  ∃ x : Fin n → Bool, fix f p (!x p) x ≠ f x

def nonconstant {n : ℕ} (f : BFn n) : Prop :=
  ∃ x y : Fin n → Bool, f x ≠ f y

namespace Leaf5446
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool), P s (inv a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section LocalProof
variable {α : Type} {inv : α → α} {meet join : α → α → α} {y : α}

theorem Run.done : Run inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : Run inv meet join y s xs) :
    Run inv meet join y s zs := fun P d q u b => q p (h P d q u b)

theorem Run.one {s a r} (save : Bool)
    (h : Run inv meet join y s (inv a :: kept save a r)) :
    Run inv meet join y (s + 1) (a :: r) := fun P d q u b => u save (h P d q u b)

theorem Run.two {s a b r} (c ka kb : Bool)
    (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s + 1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {P : ∀ t ws, Run inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h : Run inv meet join y s (inv a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k ⟨h', ih⟩ => ⟨Run.one k h', one k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

end LocalProof
theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by
  cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by
  cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest save _ ih =>
    have e1 : (inv a :: kept save a rest).map e
        = inv' (e a) :: kept save (e a) (rest.map e) := by
      simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

theorem wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) :=
  List.foldl_append

theorem length_wiresFrom (gs : List Gate) : ∀ w : List Bool,
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wiresFrom]
  | cons g gs ih =>
    intro w
    rw [wiresFrom_cons, ih]
    simp
    omega

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    exact ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ t, by
      rw [wiresFrom_cons, ht, List.append_assoc]⟩

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht⟩ := wiresFrom_prefix gs w
  rw [ht]
  exact List.getD_append _ _ _ _ h

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem split_at (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hgp : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp [hlt.le]⟩
  calc gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
    _ = gs.take p ++ gs[p] :: gs.drop (p + 1) := by rw [List.drop_eq_getElem_cons hlt]
    _ = gs.take p ++ g :: gs.drop (p + 1) := by rw [hgp]

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def SCleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ j ≠ k ∧ g.inputs = [j, k])

theorem SCleanGate.lt {m : ℕ} {g : Gate} (h : SCleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, _, hin⟩ <;> rw [hin] <;> simp_all

def SCleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → SCleanGate (n + p) g

def statVal (w : List Bool) : Sum Bool ℕ → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Sum Bool ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Sum Bool ℕ, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Sum Bool ℕ, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def simpNot (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, if c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, if c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] =>
      if j = k then (none, Sum.inr j) else (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, if c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, if c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] =>
      if j = k then (none, Sum.inr j) else (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List (Sum Bool ℕ)) : Option Gate × Sum Bool ℕ :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List (Sum Bool ℕ))
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, SCleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [simpAnd] at hg
    · cases a <;> simp [simpAnd] at hg
    · cases a <;> cases b <;> simp only [simpAnd, Option.mem_def] at hg
      all_goals try contradiction
      rename_i j k
      by_cases hjk : j = k
      · simp [hjk] at hg
      · simp only [hjk, ite_false, Option.some.injEq] at hg
        subst hg
        exact Or.inr ⟨Or.inl rfl, j, k, hv (Sum.inr j) (by simp), hv (Sum.inr k) (by simp), hjk, rfl⟩
    · simp [simpAnd] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [simpOr] at hg
    · cases a <;> simp [simpOr] at hg
    · cases a <;> cases b <;> simp only [simpOr, Option.mem_def] at hg
      all_goals try contradiction
      rename_i j k
      by_cases hjk : j = k
      · simp [hjk] at hg
      · simp only [hjk, ite_false, Option.some.injEq] at hg
        subst hg
        exact Or.inr ⟨Or.inr rfl, j, k, hv (Sum.inr j) (by simp), hv (Sum.inr k) (by simp), hjk, rfl⟩
    · simp [simpOr] at hg
  · rcases ins with _ | ⟨a, l⟩
    · simp [simpNot] at hg
    · cases a <;> simp only [simpNot, Option.mem_def] at hg
      · contradiction
      · rename_i j
        cases hg
        exact Or.inl ⟨rfl, j, hv (Sum.inr j) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_sound (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List (Sum Bool ℕ)) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b
      · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
      · rename_i c j; cases c <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j c; cases c <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j k
        by_cases hjk : j = k
        · subst hjk
          simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
        · simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b
      · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
      · rename_i c j; cases c <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j c; cases c <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j k
        by_cases hjk : j = k
        · subst hjk
          simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
        · simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def simpStep (n : ℕ) (acc : List (Sum Bool ℕ) × List Gate) (g : Gate) :
    List (Sum Bool ℕ) × List Gate :=
  let r := simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
  (acc.1 ++ [r.2], acc.2 ++ r.1.toList)

def simpPass (n : ℕ) (gs : List Gate) (acc : List (Sum Bool ℕ) × List Gate) :
    List (Sum Bool ℕ) × List Gate :=
  gs.foldl (simpStep n) acc

theorem simpPass_len (n : ℕ) (gs : List Gate) : ∀ acc : List (Sum Bool ℕ) × List Gate,
    (simpPass n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [simpPass]
  | cons g gs ih =>
    intro acc
    have h1 := ih (simpStep n acc g)
    have h2 : (simpStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [simpStep, List.length_append]
      cases (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 <;> simp
    have h3 : simpPass n (g :: gs) acc = simpPass n gs (simpStep n acc g) := rfl
    rw [h3, List.length_cons]
    omega

def SimpInv (n : ℕ) (x : List Bool) (w : List Bool) (acc : List (Sum Bool ℕ) × List Gate) : Prop :=
  acc.1.length = w.length ∧
  SCleanL n acc.2 ∧
  ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 x) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem simpPass_inv (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List (Sum Bool ℕ) × List Gate),
      (∀ g ∈ gs,
        (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      SimpInv n x w acc →
      SimpInv n x (wiresFrom gs w) (simpPass n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (simpStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hcl, hi⟩ := h
    set w' := wiresFrom acc.2 x with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hx]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hvins : ∀ s ∈ ins, statValid (n + acc.2.length) s := by
      intro s hs
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
      exact (hi a).1
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by rw [lw']; exact hvins)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) x = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht⟩ := wiresFrom_prefix r.1.toList w'
    have hcl' : SCleanL n (acc.2 ++ r.1.toList) := by
      intro p g' hpg'
      cases hr1 : r.1 with
      | none =>
        rw [hr1] at hpg'
        simp only [Option.toList_none, List.append_nil] at hpg'
        exact hcl p g' hpg'
      | some g0 =>
        rw [hr1] at hpg'
        simp only [Option.toList_some] at hpg'
        by_cases hp : p < acc.2.length
        · rw [List.getElem?_append_left hp] at hpg'
          exact hcl p g' hpg'
        · have hpe : p = acc.2.length := by
            have := (List.getElem?_eq_some_iff.1 hpg').1
            simp at this
            omega
          subst hpe
          rw [List.getElem?_append_right le_rfl] at hpg'
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hpg'
          subst hpg'
          exact simplify_clean g.op (n + acc.2.length) ins hvins g0 (by simp [← hr, hr1])
    refine ⟨by simp [simpStep, hl], hcl', ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) x) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_len _ _ _ _ rfl, hl, getD_snoc_len _ _ _ _ rfl]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem exists_sclean {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ gs o, gs.length ≤ s ∧ SCleanL n gs ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hok : ∀ g ∈ C.gates,
      (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    refine ⟨?_, hlen⟩
    rcases hop with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  set init : List (Sum Bool ℕ) := List.ofFn fun i : Fin n => Sum.inr i.val
  set acc := simpPass n C.gates (init, [])
  have hinit : ∀ x : Fin n → Bool, SimpInv n (List.ofFn x) (List.ofFn x) (init, []) := by
    intro x
    refine ⟨by simp [init], by intro p g hg; simp at hg, ?_⟩
    intro i
    by_cases hi : i < n
    · simp [init, hi, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by simp [init]; omega),
          List.getD_eq_default _ _ (by simp; omega)]
      exact ⟨trivial, rfl⟩
  have hinv : ∀ x : Fin n → Bool,
      SimpInv n (List.ofFn x) (wiresFrom C.gates (List.ofFn x)) acc := fun x =>
    simpPass_inv n (List.ofFn x) (by simp) C.gates (List.ofFn x) (init, []) hok (hinit x)
  have hlen : acc.2.length ≤ s := by
    have := simpPass_len n C.gates (init, [])
    simp only [List.length_nil, zero_add] at this
    exact le_trans this hsz
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have h1 := ((hinv y).2.2 C.output).2
    have h2 := ((hinv y').2.2 C.output).2
    rw [hst] at h1 h2
    have e1 : wiresFrom C.gates (List.ofFn y) = C.wires (List.ofFn y) := rfl
    have e2 : wiresFrom C.gates (List.ofFn y') = C.wires (List.ofFn y') := rfl
    rw [← hev y, ← hev y']
    show (C.wires (List.ofFn y)).getD C.output false = (C.wires (List.ofFn y')).getD C.output false
    rw [← e1, ← e2, ← h1, ← h2]
    rfl
  | inr o =>
    obtain ⟨y, _, _⟩ := hnc
    have ho : o < n + acc.2.length := by
      have hv := ((hinv y).2.2 C.output).1
      rw [hst] at hv
      exact hv
    refine ⟨acc.2, o, hlen, (hinv y).2.1, ho, ?_⟩
    intro x
    have hv := ((hinv x).2.2 C.output).2
    rw [hst] at hv
    have e1 : wiresFrom C.gates (List.ofFn x) = C.wires (List.ofFn x) := rfl
    rw [← hev x]
    show (wiresFrom acc.2 (List.ofFn x)).getD o false = (C.wires (List.ofFn x)).getD C.output false
    rw [← e1, ← hv]
    rfl

def redir (m a : ℕ) : ℕ := if m < a then a - 1 else a

theorem redir_lt {m b a : ℕ} (hm : m ≤ b) (ha : a < b + 1) (hne : a ≠ m) : redir m a < b := by
  unfold redir
  split <;> omega

theorem redir_inj {m a b : ℕ} (ha : a ≠ m) (hb : b ≠ m) (heq : redir m a = redir m b) :
    a = b := by
  unfold redir at heq
  split at heq <;> split at heq <;> omega

theorem getD_drop_wire (w₁ u : List Bool) (b : Bool) (a : ℕ) (hne : a ≠ w₁.length) :
    (w₁ ++ u).getD (redir w₁.length a) false = (w₁ ++ [b] ++ u).getD a false := by
  unfold redir
  by_cases hlt : w₁.length < a
  · simp only [hlt, ite_true]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    have hlen : (w₁ ++ [b]).length = w₁.length + 1 := by simp
    rw [List.getElem?_append_right (by omega), hlen]
    congr 2
    omega
  · simp only [hlt, ite_false]
    have ha : a < w₁.length := by omega
    rw [List.getD_append _ _ _ _ ha]
    rw [List.append_assoc, List.getD_append _ _ _ _ ha]

theorem wiresFrom_drop_dead (w₁ : List Bool) (b : Bool) (post : List Gate) :
    ∀ u : List Bool,
      (∀ g ∈ post, w₁.length ∉ g.inputs) →
      ∃ u',
        wiresFrom (post.map fun g => ⟨g.op, g.inputs.map (redir w₁.length)⟩) (w₁ ++ u) = w₁ ++ u' ∧
        wiresFrom post (w₁ ++ [b] ++ u) = w₁ ++ [b] ++ u' := by
  induction post with
  | nil => intro u _; exact ⟨u, rfl, rfl⟩
  | cons g gs ih =>
    intro u hdead
    have hg : w₁.length ∉ g.inputs := hdead g List.mem_cons_self
    have hmap : (g.inputs.map (redir w₁.length)).map (fun i => (w₁ ++ u).getD i false)
        = g.inputs.map (fun i => (w₁ ++ [b] ++ u).getD i false) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      exact getD_drop_wire w₁ u b a (fun e => hg (e ▸ ha))
    set c := g.op.eval (g.inputs.map fun i => (w₁ ++ [b] ++ u).getD i false)
    obtain ⟨u', h1, h2⟩ := ih (u ++ [c]) (fun g' hg' => hdead g' (List.mem_cons_of_mem _ hg'))
    refine ⟨u', ?_, ?_⟩
    · simp only [List.map_cons, wiresFrom_cons, hmap]
      rw [List.append_assoc]
      exact h1
    · rw [wiresFrom_cons, List.append_assoc, List.append_assoc]
      rw [← List.append_assoc w₁ [b] (u ++ [c])]
      exact h2

theorem erase_dead (n : ℕ) (gs : List Gate) (o p : ℕ) (hcl : SCleanL n gs)
    (ho : o < n + gs.length) (hp : p < gs.length) (hne : n + p ≠ o)
    (hdead : ∀ (q : ℕ) (g : Gate), gs[q]? = some g → n + p ∉ g.inputs) :
    ∃ gs' o', gs'.length + 1 = gs.length ∧ SCleanL n gs' ∧ o' < n + gs'.length ∧
      ∀ x, val gs' n o' x = val gs n o x := by
  let gs' := gs.take p ++ (gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (redir (n + p))⟩
  let o' := redir (n + p) o
  have hlen' : gs'.length + 1 = gs.length := by
    simp [gs']
    omega
  have ho' : o' < n + gs'.length := redir_lt (by omega) (by omega) (Ne.symm hne)
  have hcl' : SCleanL n gs' := by
    intro q g hqg
    by_cases hqp : q < p
    · have h1 : gs'[q]? = gs[q]? := by
        simp only [gs']
        rw [List.getElem?_append_left (by simp; omega)]
        exact List.getElem?_take_of_lt hqp
      rw [h1] at hqg
      exact hcl q g hqg
    · have hlt' : q < gs'.length := (List.getElem?_eq_some_iff.1 hqg).1
      have hq1 : q + 1 < gs.length := by omega
      have h1 : gs'[q]? = ((gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (redir (n + p))⟩)[q - p]? := by
        simp only [gs']
        rw [List.getElem?_append_right (by simp; omega)]
        simp [Nat.min_eq_left (Nat.le_of_lt hp)]
      rw [h1, List.getElem?_map, List.getElem?_drop] at hqg
      have hidx : p + 1 + (q - p) = q + 1 := by omega
      rw [hidx] at hqg
      obtain ⟨g0, hg0, rfl⟩ := Option.map_eq_some_iff.1 hqg
      have hcl0 := hcl (q + 1) g0 hg0
      have hd0 := hdead (q + 1) g0 hg0
      rcases hcl0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hjk, hin⟩
      · refine Or.inl ⟨hop, redir (n + p) j, ?_, by simp [hin]⟩
        exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
      · refine Or.inr ⟨hop, redir (n + p) j, redir (n + p) k, ?_, ?_, ?_, by simp [hin]⟩
        · exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
        · exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
        · intro heq
          exact hjk (redir_inj (fun e => hd0 (by rw [hin]; simp [e]))
            (fun e => hd0 (by rw [hin]; simp [e])) heq)
  refine ⟨gs', o', hlen', hcl', ho', ?_⟩
  intro x
  unfold val
  have hsplit : gs = gs.take p ++ gs[p] :: gs.drop (p + 1) := by
    calc gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
      _ = gs.take p ++ gs[p] :: gs.drop (p + 1) := by rw [List.drop_eq_getElem_cons hp]
  set w₁ := wiresFrom (gs.take p) (List.ofFn x)
  have lw₁ : w₁.length = n + p := by
    rw [length_wiresFrom]
    simp [Nat.min_eq_left (Nat.le_of_lt hp)]
  have hdead_post : ∀ g ∈ gs.drop (p + 1), w₁.length ∉ g.inputs := by
    intro g hg
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg
    rw [List.getElem_drop] at hgk
    rw [lw₁]
    have hlt_k : p + 1 + k < gs.length := by simp at hk; omega
    exact hdead (p + 1 + k) g (by rw [List.getElem?_eq_getElem hlt_k, hgk])
  set b := gs[p].op.eval (gs[p].inputs.map fun i => w₁.getD i false)
  obtain ⟨u', hu1, hu2⟩ := wiresFrom_drop_dead w₁ b (gs.drop (p + 1)) [] hdead_post
  have heq1 : wiresFrom gs' (List.ofFn x) = w₁ ++ u' := by
    simp only [gs', wiresFrom_append]
    rw [← lw₁]
    simpa [w₁] using hu1
  have heq2 : wiresFrom gs (List.ofFn x) = w₁ ++ [b] ++ u' := by
    conv_lhs => rw [hsplit]
    rw [wiresFrom_append, wiresFrom_cons]
    simpa [w₁, b] using hu2
  rw [heq1, heq2]
  show (w₁ ++ u').getD (redir (n + p) o) false = (w₁ ++ [b] ++ u').getD o false
  rw [← lw₁]
  exact getD_drop_wire w₁ u' b o (by rw [lw₁]; exact Ne.symm hne)

def Live (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : SCleanL n gs)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live gs o (p + 1) a)) := by
  have hplt : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases hnd p hplt with h | ⟨q, g', hg', hin⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin⟩
        have := (hcl q g' hg').lt _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : SCleanL n gs) (ho : o < n + gs.length)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs) :
    ∀ d p, p + d = gs.length →
      Run (invF (n := n)) meetF joinF (val gs n o) d ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1
          omega
    exact Run.perm (hperm.map (val gs n)) Run.done
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    have IH := ih (p + 1) (by omega)
    have hstep := live_succ n gs o hcl hnd p g hg
    have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
      (mem_liveList _ _ _ _ _).2 ⟨(hcl p g hg).lt a ha, Or.inr ⟨p, le_rfl, g, hg, ha⟩⟩
    have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
      Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
    have hvg := val_gate n gs p g hg (hcl p g hg).lt
    have hnd0 := nodup_liveList gs n o p
    rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hjk, hinp⟩
    · have hjm := hin j (by simp [hinp])
      have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
        List.perm_cons_erase hjm
      have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
      have hp2 : (liveList gs n o (p + 1)).Perm
          ((n + p) :: kept (decide (Live gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
        refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
        · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
          rw [mem_kept]
          rintro (⟨_, h⟩ | h)
          · exact hnew j hjm h.symm
          · exact hnew _ (List.mem_of_mem_erase h) rfl
        · intro a
          rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff]
          simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · by_cases haj : a = j
              · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
              · exact Or.inr (Or.inr ⟨haj, h1⟩)
          · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hjm, fun _ => h1⟩
            · exact Or.inr ⟨h2, fun h => absurd h h1⟩
      have hval : val gs n (n + p) = invF (val gs n j) := by
        funext x
        rw [hvg x, hop, hinp]
        simp [GateOp.eval, invF]
      have IH' := Run.perm (hp2.map (val gs n)) IH
      rw [List.map_cons, kept_map, hval] at IH'
      exact Run.perm (hp1.map (val gs n)).symm (Run.one _ IH')
    · have hjm := hin j (by simp [hinp])
      have hkm := hin k (by simp [hinp])
      have hke : k ∈ (liveList gs n o p).erase j :=
        (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
      have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
      have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
      have hp1 : (liveList gs n o p).Perm
          (j :: k :: ((liveList gs n o p).erase j).erase k) :=
        (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
      have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
          a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
        intro a
        rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
      have hp2 : (liveList gs n o (p + 1)).Perm
          ((n + p) :: kept (decide (Live gs o (p + 1) j)) j
            (kept (decide (Live gs o (p + 1) k)) k
              (((liveList gs n o p).erase j).erase k))) := by
        refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
        · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
          · rw [mem_kept, mem_kept]
            rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
            · exact hnew j hjm h.symm
            · exact hnew k hkm h.symm
            · exact hnew _ ((hmr _).1 h).2.2 rfl
          · rw [hmr]; simp
          · rw [mem_kept, hmr]
            rintro (⟨_, h⟩ | h)
            · exact hjk h
            · exact h.2.1 rfl
        · intro a
          rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
          simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · by_cases haj : a = j
              · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
              · by_cases hak : a = k
                · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
          · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hjm, fun _ => h1⟩
            · exact Or.inr ⟨hkm, fun _ => h1⟩
            · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
      have IH' := Run.perm (hp2.map (val gs n)) IH
      have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
          then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
        funext x
        rw [hvg x, hinp]
        rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval, meetF, joinF]
      rw [List.map_cons, kept_map, kept_map, hval] at IH'
      exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')

open Classical in
theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  have hex : ∃ m, ∃ gs o, gs.length = m ∧ SCleanL n gs ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
    obtain ⟨gs, o, hl, hcl, ho, hev⟩ := exists_sclean f hnc s h
    exact ⟨gs.length, gs, o, rfl, hcl, ho, hev⟩
  set m := Nat.find hex
  have hm_le : m ≤ s := by
    obtain ⟨gs, o, hl, hcl, ho, hev⟩ := exists_sclean f hnc s h
    exact le_trans (Nat.find_min' hex ⟨gs, o, rfl, hcl, ho, hev⟩) hl
  obtain ⟨gs, o, hlen, hcl, ho, hev⟩ := Nat.find_spec hex
  have hnd : ∀ p, p < gs.length → n + p = o ∨
      ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs := by
    intro p hp
    by_contra! hbad
    obtain ⟨hne, hdead⟩ := hbad
    obtain ⟨gs', o', hlen', hcl', ho', hev'⟩ := erase_dead n gs o p hcl ho hp hne hdead
    have hlt : gs'.length < m := by omega
    exact Nat.find_min hex hlt ⟨gs', o', rfl, hcl', ho', fun x => (hev' x).trans (hev x)⟩
  refine ⟨gs.length, by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact run_live n gs o hcl ho hnd gs.length 0 (by omega)

abbrev fG : BFn 4 := fun x => decide (3 ≤ (List.ofFn x).count true)

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true, kept, List.mem_cons] at hmem
    · rcases hmem with rfl | hr
      · simp [ha, hm]
      · exact hw _ (by simp [hr])
    · rcases hmem with rfl | rfl | hr
      · simp [ha, hm]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k + i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k + i) <;> simp_all

def lo (k : Nat) := 2 ^ k - 1
def mask (k : Nat) := lo (k + k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k + i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k + k by omega, show k + i < k + k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k + i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k + i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := a ^^^ m
       f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
            (slack ≥ 2 && f (w :: a :: b :: r)))

theorem next_one {k a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((a ^^^ mask k) :: kept save a rest))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s + 2 - ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) →
      next (mask k) (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag)

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else false) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_run {k s ws} (h : NatRun (mask k) (goal k) s ws) (tag d : Nat)
    (hz : (tag &&& (tag <<< d)) = 0) (hm : moveBits tag d (mask k) = mask k)
    (hy : moveBits tag d (goal k) = goal k) :
    NatRun (mask k) (goal k) s (ws.map (moveBits tag d)) := by
  rw [← hy]
  exact Run.map _ (fun a => (move_hom tag d hz a (mask k)).2.2.trans (by rw [hm]))
    (fun a b => (move_hom tag d hz a b).1) (fun a b => (move_hom tag d hz a b).2.1) h

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k + i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih =>
    simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s + 1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k + i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k + i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s + 1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s + 1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s + 1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o + a) = true) :
    span f (a + b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (zs) (hz : NatRun (mask k) (goal k) s zs) : F zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def rowsG : List ℕ := [3, 3, 3, 3, 5, 5, 5, 5, 6, 6, 6, 6, 9, 9, 9, 9, 10, 10, 10, 10, 12, 12, 12, 12, 7, 11, 13, 14, 7, 11, 13, 14, 7, 11, 13, 14, 7, 11, 13, 14, 7, 11, 13, 14, 7, 11, 13, 14]

def xsG : List ℕ := [0x77777700f0ff, 0xbbbbbb0f0f0f, 0xddddddf00ff0, 0xeeeeeefff000]

theorem rowsG_len : rowsG.length = 48 := by decide +kernel

theorem enc_inputsG :
    (List.ofFn fun (i : Fin 4) => (fun x : Fin 4 → Bool => x i)).map (fun a => encL a rowsG)
      = xsG := by decide +kernel

theorem enc_goalG : encL fG rowsG = goal 24 := by decide +kernel

theorem maskG : mask 24 = 2 ^ rowsG.length - 1 := by rw [rowsG_len]; simp [mask, lo]

theorem proper_failG : ∀ zs ∈ xsG.sublists, zs ≠ xsG →
    (cov 24 zs &&& lo 24) ≠ lo 24 := by decide +kernel

theorem no_subG (noRunFull : ∀ s ≤ 6, ¬ NatRun (mask 24) (goal 24) s xsG) :
    ∀ s ≤ 6, ∀ zs : List ℕ, zs.Sublist xsG → NatRun (mask 24) (goal 24) s zs → False := by
  intro s hs zs hz h
  by_cases e : zs = xsG
  · subst e; exact noRunFull s hs h
  · exact proper_failG zs (List.mem_sublists.2 hz) e (required h)

theorem mainG (noRunFull : ∀ s ≤ 6, ¬ NatRun (mask 24) (goal 24) s xsG) :
    ¬ HasCircuitSize 4 fG 6 := by
  intro h
  obtain ⟨s', hs', ws, hsub, hrun⟩ :=
    exists_run fG ⟨fun _ => false, fun _ => true, by decide⟩ 6 h
  have hr : NatRun (mask 24) (encL fG rowsG) s' (ws.map fun a => encL a rowsG) :=
    Run.map (fun a : BFn 4 => encL a rowsG)
      (fun a => by rw [maskG]; exact encL_inv a rowsG)
      (fun a b => encL_and a b rowsG) (fun a b => encL_or a b rowsG) hrun
  rw [enc_goalG] at hr
  refine no_subG noRunFull s' hs' _ ?_ hr
  rw [← enc_inputsG]
  exact hsub.map _

def NN : Nat → Nat
  | 2 => 90
  | 3 => 227
  | 4 => 247
  | 5 => 21
  | 6 => 1
  | _ => 0

def HT : Nat → Nat
  | 2 => (CertificateWords.fromWords [0xfd8de339faafc7b6, 0xfa1b86e4f68e867a, 0xf1027d83e80b4be9, 0xe7723cdbe596607c, 0xe4a7da5be41b243f, 0xe282f4a8e15b59b1, 0xe0c0d950daded0fa, 0xd7b3f2c2d5cb1b30, 0xd2f54e59d25906d2, 0xcbb88e3acaaa8038, 0xc88da185c63ea3bd, 0xc4c1c870c27f8dd0, 0xc27ab72ac230884f, 0xc19bd999be08b70d, 0xbc5fe2acba4a39d8, 0xb8c5a942b8114fbf, 0xaf4d76edad8598b1, 0xa87160e9a85bceb0, 0x9e50a81d9a076aeb, 0x94bae51192ac66cb, 0x9035518c903398a5, 0x8c3ec37989bff89d, 0x83e32ebe7bf064ab, 0x7a4d02ef7a31f1b8, 0x7891de127787a6d5, 0x73a0ec3e70e38919, 0x709c3a59700e5905, 0x66ba757565e6c62e, 0x6318f2af5cd76067, 0x5b1fdb6159f4c5cd, 0x554b907f55157513, 0x525548c84c0a2366, 0x49dc1d124996aa89, 0x4790b60c46db25f1, 0x46cce7e6455de5aa, 0x403708353f103247, 0x3ee365453ab004ea, 0x2398ea66197d94e4, 0x18544055173c66c3, 0x149ecb29113d25e4, 0x111f14580fcdee44, 0xfb2dd0d0f4d1b33, 0xb043db108ee9265, 0x6119701060288f7, 0x311bfed01400bcb])
  | 3 => (CertificateWords.fromWords [0xff1cecfb, 0xfef50eb3fe2e6c97, 0xfdf39589fdee9651, 0xfd025d64fb66c30f, 0xfb363264f8eed471, 0xf6400fb7f44ca7b3, 0xf2e30b86f2534588, 0xee10fd6deb8813de, 0xea11ad43e99e468c, 0xe9983df8e91e078b, 0xe786f80be762c34c, 0xe6cd140fe6c6d141, 0xe6383025e59ac20e, 0xe57058e3e537e4b3, 0xe4459820e2f6ded1, 0xe1d0272cdfe77b06, 0xdec93bc1ddb325c5, 0xdd0fab3fdc9eb596, 0xdae063c4daded0fa, 0xda88f099d9a5d7fa, 0xd91b2830d2c99cdd, 0xd25906d2d02ae943, 0xcdbd14bccae20094, 0xcaaa8038ca52d912, 0xc962db92c5b4b023, 0xc575826ec1bb7bb4, 0xc15af4b8bfdc966c, 0xbf561627be08b70d, 0xbe08179abd8de625, 0xbd5525ddbb81307f, 0xb7f313cbb7d3abdb, 0xb7b8a001b6f105ac, 0xb6b10821b40c85bf, 0xb370410eb302b26a, 0xb2e38af2b24ea708, 0xb05ecf2dadeb93b1, 0xad8598b1abd23550, 0xabb44536ab0326c0, 0xa951e9d4a5eede8e, 0xa58d131fa4ec8d08, 0xa4ce9901a31d3654, 0xa03c37dfa0318d39, 0x9ef174749e487d10, 0x9d6020829c791898, 0x9c34114f9989b086, 0x96e5e9909680c4a3, 0x944c750693918fea, 0x938a2f2392dd72ca, 0x917c55ad9064404c, 0x8d5e35148c9a66ee, 0x8c5430f48c5423ee, 0x8b28495f8a634939, 0x886c3fde86d9b672, 0x85a75f4c85933139, 0x8174761b8134fb6f, 0x80d8316a7f32ec9c, 0x7f19294d7dafffef, 0x7d2b283d7c4dff64, 0x7bdb44877bb91b7a, 0x7ab1a71e792f622e, 0x77f443f97787a6d5, 0x76f8a671740d8962, 0x7389526c7326458b, 0x7262776570e38919, 0x6e57017a6d420d97, 0x6c5964d06bae0301, 0x6b3bc00269d44484, 0x699c01ab693d3e3d, 0x69222d066897dcc5, 0x65e6c62e65b54714, 0x6546250563b06bd5, 0x605c122f5feb3915, 0x5fbfcd7e5f92b4fc, 0x5ef3e9ad5dbc0182, 0x5bb8dcbf5890121d, 0x586a9ad1585b2bb4, 0x559b6d4c55805c15, 0x550c1e77520f12f0, 0x50df46a450914d0d, 0x5019d6be4edf4987, 0x4cd2372048839dbf, 0x4790b60c4747c315, 0x46cce7e645dfba82, 0x449ce32844187cbf, 0x43fd6b88426987e1, 0x410e79d340a1b861, 0x3d48b18d3cbeb429, 0x3aed87063a7744d6, 0x3a2ef07839a97aa5, 0x398d47ce386fdbb3, 0x35b2788e358ad90e, 0x34f1ca00344e20f8, 0x32222f8631e15962, 0x31cbbdf73163995a, 0x30f120fc3048645e, 0x2bc856d02b9fc71a, 0x2a5bab1c285e5e1f, 0x24afbc7024a68900, 0x2419d03621d50f43, 0x20ac50071d266fe7, 0x1cb15ab91c304da1, 0x1b493b8a1a49bb16, 0x19919a0718d03fce, 0x16f5617016edb6ca, 0x16591cbf150b684d, 0xfcdee440fb2dd0d, 0xfb015740f295f7a, 0xcfc3fd60b6e25ce, 0xa9a034909434730, 0x91c214107df3532, 0x6f4e8af06c074d6, 0x6b325ff06a39552, 0x6241055057f88da, 0x3d6361a01da5025])
  | 4 => (CertificateWords.fromWords [0xffb0a5d5, 0xff449931ff1cecfb, 0xfe6032adfc44211d, 0xfbc078c2fb363264, 0xfab3b8f2f96b2e81, 0xf7928b19f5a36148, 0xf57933e4f5191107, 0xf378231ef21d1510, 0xee10fd6dedf15330, 0xebc80a30e8cd8e41, 0xe8296627e74d40e5, 0xe62d5237e622445b, 0xe5ff0c41e59ac20e, 0xe4f06d35e330cac3, 0xe32d9f8ae0c0b238, 0xe09300c7deb3fd7e, 0xde9841e9dd5ed34c, 0xdc717bc5da368c7c, 0xd99b5506d5bd4f5d, 0xd4e6eaded3133136, 0xd2c99cddd191dcf8, 0xd02ae943cbc71cb8, 0xcb61231ecb585653, 0xc78d5d5dc6ca2fd5, 0xc634dcf9c5ae958f, 0xc509e06fc4fc5446, 0xc4e6a855c4695473, 0xc3dff119c2810163, 0xbfe20485bfdc966c, 0xbed1d7f6bdc1c301, 0xbd02207bbb59438c, 0xba507a91b8da13f6, 0xb580d153b363b7c8, 0xb302b26ab238bb3e, 0xb2158324b079790c, 0xb003a9f5ae5e7911, 0xae23cb14adfaf123, 0xaa7347e0a83c0ce4, 0xa79e7cd8a389d378, 0xa2a18ff5a28bab97, 0xa1689d77a0318d39, 0x9f5e11989e1a22f5, 0x9da853db9d678d77, 0x9d6020829c857b6f, 0x9c5bbd859c34114f, 0x9a8e72149a40dfa0, 0x99ec90f99531912a, 0x944c750692ba859c, 0x90f7d1cf9034a447, 0x8fd232258e977846, 0x8e8e06f38e66c8b8, 0x8ce28d378bad398a, 0x8b80c89489d093b0, 0x883c4c6887a0822d, 0x876fba6f868618ec, 0x868106b485b96c5f, 0x8344768b7f19294d, 0x7cce2c3a7c4dff64, 0x7bcb21d27bb91b7a, 0x7ba32fb07b7ff796, 0x7b445f3c7aba0efb, 0x7a71588a7a2a48fd, 0x7a11680679cb8d73, 0x7968849377f443f9, 0x77db383c74f4f58f, 0x7488c65c746a050d, 0x73b90b0f73b4f3bb, 0x739b6fbc73174d3e, 0x73028b2672ca16f6, 0x71fe0f3271870026, 0x702a558a7018d233, 0x6e57017a6cc601f4, 0x6b8213516a30e7d9, 0x69c3ade1699c01ab, 0x686f7aa7682cc836, 0x6712c84d602275f8, 0x5feb39155cc2e078, 0x5ca8ec9a5c269bc7, 0x5c11c202588c3cf9, 0x5801ecb856c2d450, 0x569bae6154a58262, 0x545b97ec517b7229, 0x510af69f50da2ee1, 0x50ac66e74ff6c01f, 0x4f4d41854baf7a04, 0x4bad9e084b1241d8, 0x4a69af6548f0ac40, 0x48ab49f548839dbf, 0x47f484d247804d6b, 0x45dfba8245df4a95, 0x4553313844ea6c08, 0x43f1af1f43df6466, 0x43a98de943a4b669, 0x437bdc7843135332, 0x3f0a120c3d9245e6, 0x3d1f682d38dc78d7, 0x3895590337988a34, 0x369d94b03624dea0, 0x35da24c435d76b03, 0x35b2788e33677b7b, 0x32efe6083248b57e, 0x32343f0531973ca8, 0x304187de2f9402fb, 0x2d4bc89b2c38ecdb, 0x2b22159d2ab27c7f, 0x29b09c7f290fe900, 0x285e5e1f28204f67, 0x28087dbe27523024, 0x225b8bed21d50f43, 0x1f517f051cc2ddca, 0x1c79e1fa1a49bb16, 0x19e6633719e5508e, 0x194be66a18ba5404, 0x18971bea1719b91e, 0x16f5617016591cbf, 0x14bf07170d5c2391, 0xb87a4bf09eaf062, 0x9a8bcc90969c6f6, 0x855ae8107e6a227, 0x6b325ff05e690c6, 0x5aa15790504506e, 0x429eca10246ed49, 0x1ede1e601da5025, 0x14b4fc10102fea6])
  | 5 => (CertificateWords.fromWords [0xff449931, 0xff1cecfbf5a36148, 0xe62d5237d3133136, 0xcb5856539c34114f, 0x9531912a9034a447, 0x7cce2c3a7ba32fb0, 0x7b7ff796699c01ab, 0x6712c84d5801ecb8, 0x50da2ee148839dbf, 0x3d1f682d35b2788e, 0xd5c23910246ed49])
  | 6 => 0xff1cecfb
  | _ => 0

def LT : Nat → Nat
  | 2 => (CertificateWords.fromWords [0x3333333333, 0x3333333333333333, 0x3333333333333333, 0x3333333333333333, 0x3333333333333333, 0x3333333333333333])
  | 3 => (CertificateWords.fromWords [0x444, 0x4444444444444444, 0x4444444444444444, 0x4344443444344444, 0x4443444444444444, 0x4444344444444444, 0x4444444444444444, 0x4444444444444444, 0x4444434444434444, 0x4444443444444444, 0x4444444444444434, 0x3444444444444444, 0x4444444444444444, 0x4444444444444433, 0x4444444444444444])
  | 4 => (CertificateWords.fromWords [0x5545554, 0x5555555545555555, 0x5455555555555555, 0x4545555555555555, 0x5455555555455555, 0x5555555554555545, 0x5455554555555555, 0x5555555554545455, 0x5555555455555555, 0x5555554555545555, 0x4555555555555555, 0x5555555455455555, 0x5555555555555545, 0x5555555555554555, 0x5455545555554455, 0x5555554555555455])
  | 5 => (CertificateWords.fromWords [0x54555, 0x5455555455545455])
  | 6 => 0x4
  | _ => 0

def DT : Nat → Nat
  | 2 => (CertificateWords.fromWords [0xc12d18001664c000, 0x31c7880004b6260, 0xb2bd300018deb, 0xc00031bd56000639, 0x70c000ae9cf80012, 0x53930002c415e000, 0x506280000c31d180, 0x18dead00031972c, 0x5682c4000c6b5, 0x500017ec970002cc, 0xb7e0005982bc000b, 0xf6690001425ac000, 0x2bc94e000508cc40, 0xb305d800181eb1, 0x2cc84e0006196, 0x8c000b29d0800142, 0x53900020b1280005, 0x6969c000b105c800, 0x1664a700030cb880, 0x637cc4000b2c52, 0x800179eb10002bcb, 0x800005d968c000c7, 0x667800189eb90002, 0xc314c0005984c400, 0xb30558001665a80, 0x2a971600047462, 0xc000c750b8001425, 0xb0000284a6000050, 0x94c4000bf54b8001, 0x89ead0002c971c00, 0x5882c4000969ca8, 0x1662a700030a33, 0xe0005eb25c000c6c, 0x548001520b100031, 0xd32e0003d6230000, 0xc72d200012d18d00, 0x2bcb4e0004b6064, 0xc4f588000f568, 0xb000253132000509, 0x6b8000c4c5500018, 0xe323000284b74000, 0x638a8c000b305700, 0x176c9700028303e, 0x5196c4000a72d, 0x380018ea9700031c, 0x74600063b268000c, 0x68d100017cb93000, 0x28486200063ab480, 0xc6f56000105793])
  | 3 => (CertificateWords.fromWords [0x3, 0x1d996c405982c578, 0xbf565b1018ecca6, 0x31dfb25c05fb2c, 0x4f80f1425b1018ec, 0xca62035e3b25c063, 0xb305780b32d88e01, 0x86cc762030cb628c, 0x6dc764b80f3664a, 0x701665a706031e19, 0x68c04b724c580eb8, 0xdead017accb62031, 0xd92e1805992c4580, 0xc7565b901665af16, 0x31d9727c0637a8c, 0xb80d98ec9701b71d, 0x9a403963467c0599, 0x2c5380c74e5b1018, 0xedb13a0315996e40, 0x5a96c4500d58ec97, 0x18e5b320000637a, 0xb40637ac4200df8e, 0x5a3018ecc94e031b, 0x13e4c000bf64b80c, 0x3665b101c2ccb4e0, 0x314b624c000b3057, 0x80a12e531018eccb, 0x5c031d992e4063b2, 0xb4f80d9660b101f2, 0x84b7203ae37ac405, 0x8970588001865a30, 0x1d31bd620315996b, 0x4059a12d800f3665, 0xc001d71b154031dc, 0x96dc06bb32d380f1, 0x665a7016684a6203, 0x1d8627c063aec4f8, 0xb32dc8b018e4b12, 0x6031cb5e4c072968, 0xc580c7665ba0002c, 0xc94e0284b62c0059, 0xb105880b30539701, 0x7eccb7203d5096c4, 0x73b305880f32d39, 0x30176ccb62031d09, 0x6c006296f588096c, 0x498b018ecb03e037, 0xe37ac4063ab2d880, 0xc742531018ecb13e, 0x2ccb623007bb305, 0x780bf2d893018acc, 0xb62031d896bc063a, 0xf25880b32d68b018, 0xec4162031d990c40, 0x59af2d380c565eb1, 0x1b71d52e02cc762, 0x2c063b2c5080e18e, 0x5a301a31cb46031d, 0x696c4063b339b00f, 0x35e5a701625b1160, 0x3a5096c405796c45, 0x80f5660b1018e5b9, 0x26038e3968c06ec7, 0x2d880c7664b1015e, 0x5b14e031d996bc07, 0xca12d800c765a1c0, 0x1f284b620005096c, 0x5096c4080f9425, 0x31018eccb76031d7, 0x969c063c4f588001, 0x4253101e6ccb4e03, 0xd9627c05996c058, 0xc7658a0018ecc77, 0x2031cb625005996c, 0x4580c756597018e5, 0xc746039638e8c000, 0xb105880b32988b01, 0x8e5b12c03dd982e4, 0x63b12dc80bf665b, 0x1018ebcb72034e3b, 0x2c406396b4980b32, 0xd90801665b11a036, 0xd92e2c0638ec4980, 0xb305882018ecd52e, 0x31d98e8c075c4f5, 0x880c92d89201ee0b, 0x126031d996b00597, 0x27c580db7ec97018, 0xecc662031d996e40, 0xaf2d380f92d899, 0x313d620396396, 0x8c063b329c80c755, 0x897018e3b14603bd, 0x982c405082f5880f, 0x7658a600c4f93160, 0x335996e00639ac48, 0x80c75589f0166631, 0x12033e3b32c05096, 0x9d180c72d813018e, 0x5b126031d996f006, 0x3b32d580c72dead0, 0x1eec4162031cb625, 0x406394c4980c5658, 0x9f018e5a30a03963, 0x971005fb32cb80c7, 0x662b101d5eb11603, 0x1d996b4077b32d38, 0xdb8cb9301665c15, 0xe031d98ec4063b2f, 0x5680c7658a201ab1, 0xbd62031b93e4c076, 0xb32d880f7660b101, 0x86ccb72031d95e7c, 0x63b12d880e5865a, 0x3018ebcb6203e506, 0x27c000c754b80018, 0xe3a30182ccb62031, 0xbd62b4068c764b80, 0xf36539f0196cb13c, 0x3ae37ae4073c6f5, 0x880ab2d88b01665c, 0x94e030cb624c0596, 0x27c580bf65897018, 0xea4b62038d096c40, 0x61b32d180c7665b0])
  | 4 => (CertificateWords.fromWords [0x16, 0x65b1162f1d996c4b, 0x80c7665b1f98ecca, 0x638e5b126431e1b3, 0x2d880c766531b32d, 0x8a7178eccb629b1d, 0x97ac4be3b32d89fc, 0x76694b63cb1d9627, 0xfbe3b32d8e3a12de, 0xb101b71d92f8ecbd, 0x627f7e3b32d8e3b3, 0x3a5b1cb8ecb13f66, 0x5b9622f1d9a12d8e, 0xdb32d88bb32d8931, 0x6031d9727eccc96c, 0x45fbc7625b1c766a, 0xcb638ecb13e7bee3, 0xb2c4fe3b32d89cc7, 0x665b9178eccb80c7, 0x6dfb32d8f9c76589, 0xfc7665b94f8eccb9, 0x2c71dbb32d8e3b32, 0xe0b1018d89f27665, 0xb1462c061b32d8e3, 0x96c498bc7660bd63, 0xef1d996c71cb624c, 0x96396c5393c7665b, 0x9738eccb62436e3b, 0x32dce396cd893c76, 0x65b9278ecb4627f1, 0xd9969d1f2b32d88b, 0xc78accb6203ae37a, 0xc71cb624c8fcb342, 0x5b1cd8eccb73665b, 0xd622fce3b3258e3b, 0x32d883c7665b1338, 0xe5b9624c05996e45, 0xedc72d893c72d893, 0x278eccb728f1d996, 0xc57d996c4589b566, 0x5b117f6ccb622fae, 0x3b2c4fe3b32d89df, 0x3665b117f31d096c, 0x7cd996c53f5c5665, 0xb1e58eccb72025b1, 0x262fe63b2c4fe3b2, 0xc4f80c72d8a3278e, 0xccb6220063ab2d8f, 0xc7665b1c76589f2, 0xe031d9627f463b32, 0xd8e3b32deb9f38ec, 0xcb4f8eccb622c062, 0xb32d8e3b2c4f9fc7, 0x665b1258eccb629f, 0x8e3b32d8f2c72d89, 0x3b3425c1638eccb6, 0x6c7ee3b32dcf2c76, 0x65a3c77eccb63665, 0xb2622f1d996c48e3, 0x9b2d893c72deb127, 0xe71d996e75e3b32d, 0x8f8c7665b1c76683, 0x13e031cb724f1d99, 0x6e5880c7664b1c76, 0x589f38031d996bf6, 0xe3b32d8e3b32d893, 0xc7665c763cb1d98e, 0xc71d9992d8f2c72d, 0x8a3fb8e5b1278ecc, 0x1625f1d996c4780f, 0x9425b1eb665b1178, 0xeccb621b1dcb32dc, 0xd996c458af7665c1, 0x63e71cb624f363b3, 0x2d8e3b32dcb6c72d, 0xeb147b31d996c71d, 0xbb2c4fe3b32dcb8c, 0x7660b13f8eccb6ac, 0x4079b32d3fcb32d8, 0x8bb32d88b01ab1d9, 0x96c6ccb625c580b3, 0x2d88bf78ecb13f93, 0x1cb624f1d996c51d, 0x996c4f8b017eccb6, 0x38ecd896c71d996c, 0x56e3b35e5b1c7665, 0xa72f8eccb96c7963, 0xb32d8f5c7665b9e7, 0x8eccb638eccb94c7, 0xce3af2d8e3b32e23, 0x1c7666cb638eccb7, 0xac6cd096c45e3b32, 0xd89bc7665b96f668, 0x4b629fe63b32dce5, 0xc7665b1c7665b901, 0x8eccb62ab1d996e4, 0xb80c7665b9f78ecc, 0xb5fb71d9965c072c, 0x72d1fbc7660b1c76, 0x589f3b8ecd996c7a, 0xe396c49e3b32d889, 0xc7665b13d8ed5996, 0xc7ee3b32d8e3b32d, 0x885c7665b93f665c, 0x1622fce3b32d8fcc, 0x72d893b32e0b14f8, 0xe5b12603ae3b32d6, 0xe3b32d8b0c72d897, 0x27eeccb622c06396, 0xc49e3b32d8b1c766, 0x5a32f8ecb13e2f1d, 0x99d2dce4c7665b1f, 0x58eccb638ecd096e, 0x71d9629cfe396c4f, 0x93c772ccb638f1d9, 0x96c71d996d98f2c3, 0x665b1018eccb5b8e, 0xccb70c71d996c426, 0x3b32da31db8ecb12, 0xe031d98ec71d996c, 0x98e3a12d893c7665, 0xc17203dd982c76e3, 0xab2d8e3b2e589feb, 0x8e5bd63b71d9627f, 0x1d9627c9e3b32d88, 0x7018ec4b62031d79, 0x6c7de3b32dcf5c76, 0x65b1e98eccb638ec, 0xcb622b1cb82c49e3, 0xb32d882c7425b147, 0x665b11620059627c, 0x5e3b32dbb1eb8ecb, 0xd63f31d996c31d96, 0x28cffcc7665b1f78, 0xe5b126031d996c31, 0xd996c40e3b32d880])
  | 5 => (CertificateWords.fromWords [0x63b32d89, 0x7018eccb638eccb6, 0x27f1d9a12d8e3b32, 0xe0b1f78eccb62031, 0xd9627f1d996c45e3, 0xb32d8a7c7665b963, 0xb71d996c71d996c4, 0x980b32d88bc7665b, 0x147cb1d996c71d99, 0x6f5880c7665b9f38, 0xeccb62031cb624fa, 0xe3b32d8fcc7665b1])
  | 6 => 0xc7665b1
  | _ => 0

def VT : Nat := (CertificateWords.fromWords [0xffffffff, 0xfffffffffffffff0, 0xffffffffff0fffff, 0xffffff00ffffffff, 0xf0fffffffffff0f0, 0xfffffffff00fffff, 0xfffff000ffffffff, 0xfffffffffff0ff0, 0xffffffff0f0fffff, 0xfff0fffffffffff0, 0xfff0fffffff0f0ff, 0xfffffff00fffffff, 0xfff00ff0ffffff0f, 0xffffffffff0fff0f, 0xffffff0ff0ffffff, 0xff0f0fffffffff0f, 0xf0fffffff00ffff, 0xffffff00f0ffeeee, 0xeeffff00eeeeeeff, 0xf0f0eeeeeefff00f, 0xeeeeeefff000eeee, 0xeeff0000eeeeeef0, 0xf000eeeeeef00000, 0xeeeeee0ff000eeee, 0xee0f0000eeeeee00, 0xf000ddddddff0ff0, 0xddddddf0fff0dddd, 0xddf00fffddddddf0, 0xff0ddddddf00f00, 0xddddddf000f0dddd, 0xddf00000dddddd00, 0xff0dddddd000f00, 0xdddddd0000f0cccc, 0xccfffff0ccccccf0, 0xfccccccf00000, 0xcccccc0ffff0bbbb, 0xbbff0f0fbbbbbb0f, 0xff0fbbbbbb0f0fff, 0xbbbbbb0f0f0fbbbb, 0xbb0f0f00bbbbbb0f, 0xfbbbbbb0f0000, 0xbbbbbb000f0fbbbb, 0xbb000f00bbbbbb00, 0xfaaaaaaffff0f, 0xaaaaaaf0ff0faaaa, 0xaa0f00f0aaaaaa0f, 0x999999ff0fff, 0x999999ff00ff9999, 0x9900ff0099999900, 0xf00888888ffff00, 0x888888ff0ff08888, 0x88ff0f0f888888ff, 0xf00888888ff0000, 0x888888f00f008888, 0x880f0f0088888800, 0x777777f0f0ff, 0x7777770ff0ff7777, 0x7700ffff77777700, 0xf0ff77777700f0f0, 0x77777700f00f7777, 0x7700f00077777700, 0xff7777770000f0, 0x77777700000f6666, 0x66fff0ff666666ff, 0xff66666600ff00, 0x66666600f0005555, 0x55f0ffff555555f0, 0xff0f5555550f00f0, 0x5555550000f04444, 0x44fff0f0444444f0, 0xfff0444444f0f0ff, 0x444444f0f0f04444, 0x44f0f000444444f0, 0xf044444400f0f0, 0x4444440000003333, 0x33f0000f3333330f, 0xffff3333330ffff0, 0x33333300000f2222, 0x22fff00f2222220f, 0xff0f2222220ff0ff, 0x2222220ff00f2222, 0x220ff0002222220f, 0xf22222200f00f, 0x2222220000001111, 0x11f00fff1111110f, 0xfff11111100ffff, 0x111111000fff1111, 0x11000ff011111100, 0xf0f1111110000ff, 0x1111110000000000, 0xf000000000000f, 0xf000, 0xf000000, 0xf000000000, 0xf000000000000])

def S (s j : Nat) : List Nat :=
  (List.range (fld (LT s) 4 j)).map (fun t => fld VT 48 (fld (DT s) 7 (5*j+t)))
def idx (s : Nat) (zs : List Nat) : Nat := bsr (HT s) 32 (hk zs) 12 0 (NN s)
def Z (s : Nat) := bar 24 S NN idx id [] s

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x0 : span (Z 2) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x8 : span (Z 2) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x16 : span (Z 2) 8 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x24 : span (Z 2) 8 24 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x32 : span (Z 2) 8 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x40 : span (Z 2) 8 40 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x48 : span (Z 2) 8 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x56 : span (Z 2) 8 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x64 : span (Z 2) 8 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x72 : span (Z 2) 8 72 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x80 : span (Z 2) 8 80 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h2x88 : span (Z 2) 2 88 = true := by decide +kernel
theorem z2 : span (Z 2) 90 0 = true := (@span_join (Z 2) 48 0 42 (@span_join (Z 2) 24 0 24 (@span_join (Z 2) 8 0 16 h2x0 (@span_join (Z 2) 8 8 8 h2x8 h2x16)) (@span_join (Z 2) 8 24 16 h2x24 (@span_join (Z 2) 8 32 8 h2x32 h2x40))) (@span_join (Z 2) 24 48 18 (@span_join (Z 2) 8 48 16 h2x48 (@span_join (Z 2) 8 56 8 h2x56 h2x64)) (@span_join (Z 2) 8 72 10 h2x72 (@span_join (Z 2) 8 80 2 h2x80 h2x88))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x0 : span (Z 3) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x8 : span (Z 3) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x16 : span (Z 3) 8 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x24 : span (Z 3) 8 24 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x32 : span (Z 3) 8 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x40 : span (Z 3) 8 40 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x48 : span (Z 3) 8 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x56 : span (Z 3) 8 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x64 : span (Z 3) 8 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x72 : span (Z 3) 8 72 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x80 : span (Z 3) 8 80 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x88 : span (Z 3) 8 88 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x96 : span (Z 3) 8 96 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x104 : span (Z 3) 8 104 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x112 : span (Z 3) 8 112 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x120 : span (Z 3) 8 120 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x128 : span (Z 3) 8 128 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x136 : span (Z 3) 8 136 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x144 : span (Z 3) 8 144 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x152 : span (Z 3) 8 152 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x160 : span (Z 3) 8 160 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x168 : span (Z 3) 8 168 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x176 : span (Z 3) 8 176 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x184 : span (Z 3) 8 184 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x192 : span (Z 3) 8 192 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x200 : span (Z 3) 8 200 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x208 : span (Z 3) 8 208 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x216 : span (Z 3) 8 216 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h3x224 : span (Z 3) 3 224 = true := by decide +kernel
theorem z3 : span (Z 3) 227 0 = true := (@span_join (Z 3) 112 0 115 (@span_join (Z 3) 56 0 56 (@span_join (Z 3) 24 0 32 (@span_join (Z 3) 8 0 16 h3x0 (@span_join (Z 3) 8 8 8 h3x8 h3x16)) (@span_join (Z 3) 16 24 16 (@span_join (Z 3) 8 24 8 h3x24 h3x32) (@span_join (Z 3) 8 40 8 h3x40 h3x48))) (@span_join (Z 3) 24 56 32 (@span_join (Z 3) 8 56 16 h3x56 (@span_join (Z 3) 8 64 8 h3x64 h3x72)) (@span_join (Z 3) 16 80 16 (@span_join (Z 3) 8 80 8 h3x80 h3x88) (@span_join (Z 3) 8 96 8 h3x96 h3x104)))) (@span_join (Z 3) 56 112 59 (@span_join (Z 3) 24 112 32 (@span_join (Z 3) 8 112 16 h3x112 (@span_join (Z 3) 8 120 8 h3x120 h3x128)) (@span_join (Z 3) 16 136 16 (@span_join (Z 3) 8 136 8 h3x136 h3x144) (@span_join (Z 3) 8 152 8 h3x152 h3x160))) (@span_join (Z 3) 32 168 27 (@span_join (Z 3) 16 168 16 (@span_join (Z 3) 8 168 8 h3x168 h3x176) (@span_join (Z 3) 8 184 8 h3x184 h3x192)) (@span_join (Z 3) 16 200 11 (@span_join (Z 3) 8 200 8 h3x200 h3x208) (@span_join (Z 3) 8 216 3 h3x216 h3x224)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x0 : span (Z 4) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x8 : span (Z 4) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x16 : span (Z 4) 8 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x24 : span (Z 4) 8 24 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x32 : span (Z 4) 8 32 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x40 : span (Z 4) 8 40 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x48 : span (Z 4) 8 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x56 : span (Z 4) 8 56 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x64 : span (Z 4) 8 64 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x72 : span (Z 4) 8 72 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x80 : span (Z 4) 8 80 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x88 : span (Z 4) 8 88 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x96 : span (Z 4) 8 96 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x104 : span (Z 4) 8 104 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x112 : span (Z 4) 8 112 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x120 : span (Z 4) 8 120 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x128 : span (Z 4) 8 128 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x136 : span (Z 4) 8 136 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x144 : span (Z 4) 8 144 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x152 : span (Z 4) 8 152 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x160 : span (Z 4) 8 160 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x168 : span (Z 4) 8 168 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x176 : span (Z 4) 8 176 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x184 : span (Z 4) 8 184 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x192 : span (Z 4) 8 192 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x200 : span (Z 4) 8 200 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x208 : span (Z 4) 8 208 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x216 : span (Z 4) 8 216 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x224 : span (Z 4) 8 224 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x232 : span (Z 4) 8 232 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h4x240 : span (Z 4) 7 240 = true := by decide +kernel
theorem z4 : span (Z 4) 247 0 = true := (@span_join (Z 4) 120 0 127 (@span_join (Z 4) 56 0 64 (@span_join (Z 4) 24 0 32 (@span_join (Z 4) 8 0 16 h4x0 (@span_join (Z 4) 8 8 8 h4x8 h4x16)) (@span_join (Z 4) 16 24 16 (@span_join (Z 4) 8 24 8 h4x24 h4x32) (@span_join (Z 4) 8 40 8 h4x40 h4x48))) (@span_join (Z 4) 32 56 32 (@span_join (Z 4) 16 56 16 (@span_join (Z 4) 8 56 8 h4x56 h4x64) (@span_join (Z 4) 8 72 8 h4x72 h4x80)) (@span_join (Z 4) 16 88 16 (@span_join (Z 4) 8 88 8 h4x88 h4x96) (@span_join (Z 4) 8 104 8 h4x104 h4x112)))) (@span_join (Z 4) 64 120 63 (@span_join (Z 4) 32 120 32 (@span_join (Z 4) 16 120 16 (@span_join (Z 4) 8 120 8 h4x120 h4x128) (@span_join (Z 4) 8 136 8 h4x136 h4x144)) (@span_join (Z 4) 16 152 16 (@span_join (Z 4) 8 152 8 h4x152 h4x160) (@span_join (Z 4) 8 168 8 h4x168 h4x176))) (@span_join (Z 4) 32 184 31 (@span_join (Z 4) 16 184 16 (@span_join (Z 4) 8 184 8 h4x184 h4x192) (@span_join (Z 4) 8 200 8 h4x200 h4x208)) (@span_join (Z 4) 16 216 15 (@span_join (Z 4) 8 216 8 h4x216 h4x224) (@span_join (Z 4) 8 232 7 h4x232 h4x240)))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x0 : span (Z 5) 8 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x8 : span (Z 5) 8 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h5x16 : span (Z 5) 5 16 = true := by decide +kernel
theorem z5 : span (Z 5) 21 0 = true := (@span_join (Z 5) 8 0 13 h5x0 (@span_join (Z 5) 8 8 5 h5x8 h5x16))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem h6x0 : span (Z 6) 1 0 = true := by decide +kernel
theorem z6 : span (Z 6) 1 0 = true := h6x0

theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · simp [NN]
  · simp [NN]
  · intro i hi
    exact span_ok z2 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z3 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z4 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z5 i (Nat.zero_le i) (by simpa [NN] using hi)
  · intro i hi
    exact span_ok z6 i (Nat.zero_le i) (by simpa [NN] using hi)

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : NatRun (mask 24) (goal 24) s xsG) : False := by
  have hl := run_len h
  have hlen : xsG.length = 4 := by decide +kernel
  rw [hlen] at hl
  have hlo : 3 ≤ s := by omega
  interval_cases s
  · exact bar_all (ori := id) (fun h => h) checked 3 (by decide) 226 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 3 226)) h)
  · exact bar_all (ori := id) (fun h => h) checked 4 (by decide) 244 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 4 244)) h)
  · exact bar_all (ori := id) (fun h => h) checked 5 (by decide) 19 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 5 19)) h)
  · exact bar_all (ori := id) (fun h => h) checked 6 (by decide) 0 (by decide)
      (Run.perm (by decide +kernel : xsG.Perm (S 6 0)) h)

theorem Run.swap_binary {α : Type} {i : α → α} {m j : α → α → α}
    {goal : α} {s : Nat} {xs : List α} (h : Run i m j goal s xs) : Run i j m goal s xs := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm hp ih
  | one save _ ih => exact Run.one save ih
  | two c ka kb _ ih =>
    cases c
    · exact Run.two true ka kb ih
    · exact Run.two false ka kb ih

def twoOfFour : BFn 4 := fun x =>
  (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 3) || (x 2 && x 3)

def flipFn (f : BFn 4) : BFn 4 := fun x => !(f (fun i => !(x i)))

theorem excludeTwo : ¬ HasCircuitSize 4 twoOfFour 6 := by
  intro h
  obtain ⟨s, hs, ws, sub, run⟩ := exists_run twoOfFour ⟨fun _ => false, fun _ => true, by decide⟩ 6 h
  have mapped : Run (invF (n := 4)) joinF meetF (flipFn twoOfFour) s (ws.map flipFn) := by
    apply Run.map flipFn (h := run)
    · intro a
      rfl
    · intro a b
      funext x
      simp [flipFn, meetF, joinF]
    · intro a b
      funext x
      simp [flipFn, meetF, joinF]
  have eq : flipFn twoOfFour = fG := by decide +kernel
  rw [eq] at mapped
  have rt : NatRun (mask 24) (encL fG rowsG) s ((ws.map flipFn).map fun a => encL a rowsG) :=
    Run.map (fun a : BFn 4 => encL a rowsG)
      (fun a => by rw [maskG]; exact encL_inv a rowsG)
      (fun a b => encL_and a b rowsG) (fun a b => encL_or a b rowsG) mapped.swap_binary
  rw [enc_goalG] at rt
  refine no_subG noRunFull s hs _ ?_ rt
  rw [← enc_inputsG]
  have mappedSub := sub.map flipFn
  have proj : (List.ofFn fun (i : Fin 4) => (fun x : Fin 4 → Bool => x i)).map flipFn =
      List.ofFn fun (i : Fin 4) => (fun x : Fin 4 → Bool => x i) := by decide +kernel
  rw [proj] at mappedSub
  exact mappedSub.map _

theorem checkedLeaf : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 3) || (x 2 && x 3)) t → 7 ≤ t := by
  intro t h
  by_contra! ht
  obtain ⟨C, hf, sz, computes⟩ := h
  exact excludeTwo ⟨C, hf, by omega, computes⟩
end Leaf5446

def tableFn (a : Nat) (x : Fin 6 → Bool) : Bool := a.testBit (tableIndex x)

def assignment (a : Nat) (i : Fin 6) : Bool := a.testBit i.val

lemma vectorSix (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
  funext i
  fin_cases i <;> rfl

lemma equalSix {f g : BFn 6}
    (h : ∀ a b c d e v : Bool, f ![a, b, c, d, e, v] = g ![a, b, c, d, e, v]) : f = g := by
  funext x
  rw [vectorSix x]
  exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

lemma lo18445896079661399232 (t : Nat) (h : HasCircuitSize 6 (tableFn 18445896079661399232) t) : 7 ≤ t := by
  let r : Fin 6 → Fin 4 := ![0, 0, 1, 2, 3, 0]
  have eq : (fun x : Fin 4 → Bool => tableFn 18445896079661399232 (x ∘ r)) = (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 1 && x 2) || (x 1 && x 3) || (x 2 && x 3)) := by decide
  have mapped := yn r (tableFn 18445896079661399232) t h
  rw [eq] at mapped
  exact Leaf5446.checkedLeaf t mapped

lemma lo18445896131201006784 (t : Nat) (h : HasCircuitSize 6 (tableFn 18445896131201006784) t) : 8 ≤ t := by
  have eq : fix (tableFn 18445896131201006784) 5 false = (tableFn 18445896079661399232) :=
    equalSix (by decide)
  obtain ⟨s, hs, reduced⟩ := q70 5 (tableFn 18445896131201006784) 5 false t
    ⟨assignment 2, by decide⟩ ⟨assignment 0, assignment 6, by decide⟩ h
  change HasCircuitSize 6 (fix (tableFn 18445896131201006784) 5 false) s at reduced
  rw [eq] at reduced
  have hl := lo18445896079661399232 s reduced
  omega

lemma lo18446461426206703328 (t : Nat) (h : HasCircuitSize 6 (tableFn 18446461426206703328) t) : 9 ≤ t := by
  have eq : fix (tableFn 18446461426206703328) 0 false = (tableFn 18445896131201006784) :=
    equalSix (by decide)
  obtain ⟨s, hs, reduced⟩ := q70 5 (tableFn 18446461426206703328) 0 false t
    ⟨assignment 4, by decide⟩ ⟨assignment 0, assignment 6, by decide⟩ h
  change HasCircuitSize 6 (fix (tableFn 18446461426206703328) 0 false) s at reduced
  rw [eq] at reduced
  have hl := lo18445896131201006784 s reduced
  omega

def witnessCirc : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩,
   ⟨GateOp.or, [6, 2]⟩,
   ⟨GateOp.or, [2, 5]⟩,
   ⟨GateOp.or, [3, 4]⟩,
   ⟨GateOp.and, [6, 8]⟩,
   ⟨GateOp.and, [7, 9]⟩,
   ⟨GateOp.and, [3, 4]⟩,
   ⟨GateOp.or, [10, 11]⟩,
   ⟨GateOp.or, [13, 12]⟩], 14⟩

lemma upper : HasCircuitSize 6 (tableFn 18446461426206703328) 9 := by
  refine ⟨witnessCirc, by simp [FanInTwo, witnessCirc], by decide, ?_⟩
  have eq : (fun x : Fin 6 → Bool => witnessCirc.eval (List.ofFn x)) = (tableFn 18446461426206703328) :=
    equalSix (by decide)
  exact congrFun eq

end Core

open Core in
theorem Core : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446461426206703328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446461426206703328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨upper, lo18446461426206703328⟩

def target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (18446461426206703328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 9 ≤ t := Core.2 t h
end Known

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace Bridge

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

abbrev Stat := Sum Bool Nat

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def isNotGate (op : GateOp) : Bool :=
  match op with
  | .not => true
  | _ => false

def opCount (test : GateOp → Bool) (gs : List Gate) : ℕ :=
  gs.countP (fun g => test g.op)

lemma simplify_same_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

lemma opCount_append (test : GateOp → Bool) (gs hs : List Gate) :
    opCount test (gs ++ hs) = opCount test gs + opCount test hs := by
  simp [opCount]

lemma opCount_cons (test : GateOp → Bool) (g : Gate) (gs : List Gate) :
    opCount test (g :: gs) = opCount test gs + (if test g.op then 1 else 0) := by
  by_cases h : test g.op <;> simp [opCount, h]

lemma simplify_opCount_le (test : GateOp → Bool) (op : GateOp) (m : ℕ) (ins : List Stat) :
    opCount test (simplify op m ins).1.toList ≤ (if test op then 1 else 0) := by
  cases h : (simplify op m ins).1 with
  | none => simp [opCount]
  | some g =>
    have hg : g ∈ (simplify op m ins).1 := by simp [h]
    have he := simplify_same_op op m ins g hg
    simp [h, opCount_cons, opCount, he]

lemma elim_opCount_le (test : GateOp → Bool) (n : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate,
      opCount test (elim n gs acc).2 ≤ opCount test acc.2 + opCount test gs := by
  induction gs with
  | nil => intro acc; simp [elim, opCount]
  | cons g gs ih =>
    intro acc
    change opCount test (elim n gs (elimStep n acc g)).2 ≤ _
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep, opCount_append, opCount_cons]
    have hb := simplify_opCount_le test g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    omega

def nonNotCount (gs : List Gate) : ℕ :=
  gs.countP (fun g => !(isNotGate g.op))

lemma elim_nonNotCount (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    nonNotCount (elim n gs acc).2 ≤ nonNotCount acc.2 + nonNotCount gs :=
  elim_opCount_le (fun op => !(isNotGate op)) n gs acc

end CircuitProof

end Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Bridge.CircuitProof

namespace Bridge

private def hits (g : Gate) (marked : List Bool) : Bool :=
  g.inputs.any fun i => marked.getD i false

private def nextMarked (g : Gate) (marked : List Bool) : List Bool :=
  marked ++ [isNotGate g.op && hits g marked]

private def entry (g : Gate) (marked : List Bool) : Nat :=
  if !isNotGate g.op && hits g marked then 1 else 0

def entries (marked : List Bool) : List Gate → Nat
  | [] => 0
  | g :: gs => entry g marked + entries (nextMarked g marked) gs

private def MarksConstants (marked : List Bool) (stats : List Stat) : Prop :=
  marked.length = stats.length ∧ ∀ i, marked.getD i false = true →
    ∃ b, stats.getD i (.inl false) = .inl b

private lemma hits_const (g : Gate) (marked : List Bool) (stats : List Stat)
    (hc : MarksConstants marked stats) (h : hits g marked = true) :
    ∃ b, (.inl b : Stat) ∈ g.inputs.map (fun i => stats.getD i (.inl false)) := by
  obtain ⟨i, hi, hmark⟩ := List.any_eq_true.mp h
  obtain ⟨b, hb⟩ := hc.2 i hmark
  exact ⟨b, List.mem_map.mpr ⟨i, hi, hb⟩⟩

private lemma extend_marks (n : Nat) (g : Gate) (marked : List Bool)
    (acc : List Stat × List Gate) (hc : MarksConstants marked acc.1)
    (hg : NOk g) : MarksConstants (nextMarked g marked) (elimStep n acc g).1 := by
  refine ⟨by simpa [nextMarked, elimStep] using hc.1, ?_⟩
  intro i hi
  by_cases hnew : i = marked.length
  · have hstats : i = acc.1.length := hnew.trans hc.1
    rw [nextMarked, getD_snoc_len _ _ _ _ hnew.symm, Bool.and_eq_true] at hi
    rcases g with ⟨op, ins⟩
    have hnot : op = .not := by cases op <;> simp_all [isNotGate]
    subst op
    have hlen := hg.2 rfl
    cases ins with
    | nil => simp [hits] at hi
    | cons i' rest =>
      have hrest : rest = [] := by simpa using hlen
      subst rest
      have hmarked : marked.getD i' false = true := by simpa [hits] using hi.2
      obtain ⟨b,hb⟩ := hc.2 i' hmarked
      refine ⟨!b, ?_⟩
      rw [elimStep, getD_snoc_len _ _ _ _ hstats.symm]
      change (simplify .not _ [acc.1.getD i' (.inl false)]).2 = _
      rw [hb]
      rfl
  · have hstats : i ≠ acc.1.length := fun he => hnew (he.trans hc.1.symm)
    rw [nextMarked, getD_snoc_ne _ _ _ _ hnew] at hi
    obtain ⟨b, hb⟩ := hc.2 i hi
    exact ⟨b, by simpa only [elimStep, getD_snoc_ne _ _ _ _ hstats] using hb⟩

private lemma count_step (n : Nat) (g : Gate) (marked : List Bool)
    (acc : List Stat × List Gate) (hc : MarksConstants marked acc.1) (hg : NOk g) :
    nonNotCount (elimStep n acc g).2 + entry g marked ≤
      nonNotCount acc.2 + (if !isNotGate g.op then 1 else 0) := by
  have bound := simplify_opCount_le (fun op => !isNotGate op) g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (.inl false))
  change nonNotCount (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (.inl false))).1.toList ≤ _ at bound
  by_cases h : ((!isNotGate g.op) && hits g marked) = true
  · obtain ⟨hbin, hh⟩ := Bool.and_eq_true_iff.mp h
    have hop : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
      simpa only [Ok, Set.mem_insert_iff, Set.mem_singleton_iff] using hg.1.1
    have hn := simplify_count g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (.inl false)) hop
      (by simpa using hg.1.2) (fun he => by simpa using hg.2 he) (hits_const g marked acc.1 hc hh)
    change nonNotCount (acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (.inl false))).1.toList) + entry g marked ≤ _
    rw [hn]
    simp [entry, hbin, hh]
  · have hz : entry g marked = 0 := ite_eq_right h
    rw [hz, Nat.add_zero]
    change opCount (fun op => !isNotGate op) (acc.2 ++
      (simplify g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (.inl false))).1.toList) ≤ _
    rw [opCount_append]
    exact Nat.add_le_add_left bound _

theorem eliminate_entries (n : Nat) (gs : List Gate) (marked : List Bool)
    (acc : List Stat × List Gate) (hc : MarksConstants marked acc.1)
    (legal : ∀ g ∈ gs, NOk g) :
    nonNotCount (elim n gs acc).2 + entries marked gs ≤ nonNotCount acc.2 + nonNotCount gs := by
  induction gs generalizing marked acc with
  | nil => simp [elim, entries, nonNotCount]
  | cons g gs ih =>
    have hg := legal g List.mem_cons_self
    have later := ih (nextMarked g marked) (elimStep n acc g) (extend_marks n g marked acc hc hg)
      (fun k hk => legal k (List.mem_cons_of_mem _ hk))
    have first := count_step n g marked acc hc hg
    change nonNotCount (elim n gs (elimStep n acc g)).2 +
      (entry g marked + entries (nextMarked g marked) gs) ≤
      nonNotCount acc.2 + opCount (fun op => !isNotGate op) (g :: gs)
    rw [opCount_cons]
    change _ ≤ nonNotCount acc.2 + (nonNotCount gs + _)
    omega

private lemma legal_elim (n : Nat) (gs : List Gate) (acc : List Stat × List Gate)
    (hacc : ∀ g ∈ acc.2, Ok g) : ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs generalizing acc with
  | nil => exact hacc
  | cons g gs ih =>
    apply ih (elimStep n acc g)
    intro q hq
    change q ∈ acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (.inl false))).1.toList at hq
    rcases List.mem_append.mp hq with hm | hm
    · exact hacc _ hm
    · exact simplify_ok _ _ _ q (by simpa using hm)

private def remap (initial : List Stat) (y : List Bool) : List Bool :=
  initial.map (Stat.val y)

private lemma init_inv (n : Nat) (initial : List Stat) (y : List Bool)
    (valid : ∀ s ∈ initial, s.Valid n) : Inv n y (remap initial y) (initial, []) := by
  refine ⟨by simp [remap], ?_⟩
  intro i
  simp only [wiresFrom, List.foldl_nil, List.length_nil, Nat.add_zero]
  simp only [remap, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases e : initial[i]? with
  | none => simp [Stat.val, Stat.Valid]
  | some s => simpa using valid s (List.mem_iff_getElem?.mpr ⟨i,e⟩)

theorem remap_removes_entries (n : Nat) (C : Circuit) (initial : List Stat) (marked : List Bool)
    (hc : MarksConstants marked initial) (valid : ∀ s ∈ initial, s.Valid n)
    (legal : ∀ g ∈ C.gates, NOk g)
    (nonconstant : ∃ a b : Fin n → Bool,
      C.eval (remap initial (List.ofFn a)) ≠ C.eval (remap initial (List.ofFn b))) :
    ∃ D : Circuit, FanInTwo D ∧ nonNotCount D.gates + entries marked C.gates ≤ nonNotCount C.gates ∧
      ∀ y : Fin n → Bool, D.eval (List.ofFn y) = C.eval (remap initial (List.ofFn y)) := by
  let run := elim n C.gates (initial, [])
  have eq (y : Fin n → Bool) : (run.1.getD C.output (.inl false)).val
      (wiresFrom run.2 (List.ofFn y)) = C.eval (remap initial (List.ofFn y)) :=
    (inv_elim n (List.ofFn y) (by simp) C.gates _ _ (fun g hg => (legal g hg).1)
      (init_inv n initial (List.ofFn y) valid)).2 C.output |>.2
  cases h : run.1.getD C.output (.inl false) with
  | inl b =>
    obtain ⟨u,v,huv⟩ := nonconstant
    have hu := eq u
    have hv := eq v
    rw [h] at hu hv
    exact False.elim (huv (hu.symm.trans hv))
  | inr o =>
    refine ⟨⟨run.2, o⟩, legal_elim n C.gates (initial, []) (by simp), ?_, ?_⟩
    · simpa only [nonNotCount, List.countP_nil, Nat.zero_add] using
        eliminate_entries n C.gates marked (initial, []) hc legal
    · intro y
      have he := eq y
      rw [h] at he
      exact he

private def agreeUnmarked (marked w w' : List Bool) : Prop :=
  marked.length = w.length ∧ w.length = w'.length ∧
    ∀ i, marked.getD i false = false → w.getD i false = w'.getD i false

private def gateValue (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

private def agreesAtEntries : List Gate → List Bool → List Bool → List Bool → Prop
  | [], _, _, _ => True
  | g :: gs, marked, w, w' =>
      (entry g marked = 1 → gateValue g w = gateValue g w') ∧
      agreesAtEntries gs (nextMarked g marked) (w ++ [gateValue g w]) (w' ++ [gateValue g w'])

private lemma gate_eq_of_no_hit (g : Gate) (marked w w' : List Bool)
    (h : agreeUnmarked marked w w') (hm : hits g marked = false) :
    gateValue g w = gateValue g w' := by
  unfold gateValue
  congr 1
  apply List.map_congr_left
  intro i hi
  apply h.2.2
  cases he : marked.getD i false with
  | false => rfl
  | true =>
    have ht : hits g marked = true := List.any_eq_true.mpr ⟨i, hi, he⟩
    simp [hm] at ht

theorem factor_at_entries (gs : List Gate) (marked w w' : List Bool)
    (h : agreeUnmarked marked w w') (enter : agreesAtEntries gs marked w w') :
    ∀ o, ((gs.foldl (fun a g => nextMarked g a) marked).getD o false = false) →
      (wiresFrom gs w).getD o false = (wiresFrom gs w').getD o false := by
  induction gs generalizing marked w w' with
  | nil => exact h.2.2
  | cons g gs ih =>
    change ∀ o, (List.foldl (fun a g => nextMarked g a) (nextMarked g marked) gs).getD o false = false →
      (wiresFrom gs (w ++ [gateValue g w])).getD o false =
        (wiresFrom gs (w' ++ [gateValue g w'])).getD o false
    apply ih _ _ _ _ enter.2
    refine ⟨by simp [nextMarked, h.1], by simp [h.2.1], ?_⟩
    intro i hi
    by_cases hnew : i = marked.length
    · have hw : i = w.length := hnew.trans h.1
      have hw' := hw.trans h.2.1
      rw [nextMarked, getD_snoc_len _ _ _ _ hnew.symm] at hi
      rw [getD_snoc_len _ _ _ _ hw.symm, getD_snoc_len _ _ _ _ hw'.symm]
      cases hh : hits g marked with
      | false => exact gate_eq_of_no_hit g marked w w' h hh
      | true =>
        have hn : isNotGate g.op = false := by simpa [hh] using hi
        exact enter.1 (by simp [entry, hn, hh])
    · have hw : i ≠ w.length := fun he => hnew (he.trans h.1.symm)
      have hw' : i ≠ w'.length := fun he => hw (he.trans h.2.1.symm)
      rw [nextMarked, getD_snoc_ne _ _ _ _ hnew] at hi
      simpa only [getD_snoc_ne _ _ _ _ hw, getD_snoc_ne _ _ _ _ hw'] using h.2.2 i hi

end Bridge
namespace Bridge
open CircuitProof PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma folded_marks (n : Nat) (gs : List Gate) (marked : List Bool)
    (acc : List Stat × List Gate) (hc : MarksConstants marked acc.1)
    (legal : ∀ g ∈ gs, NOk g) :
    MarksConstants (gs.foldl (fun a g => nextMarked g a) marked) (elim n gs acc).1 := by
  induction gs generalizing marked acc with
  | nil => exact hc
  | cons g gs ih =>
    exact ih _ _ (extend_marks n g marked acc hc (legal g (by simp)))
      (fun h hh => legal h (by simp [hh]))

lemma zero_agrees (gs : List Gate) (marked w w' : List Bool)
    (z : entries marked gs = 0) : agreesAtEntries gs marked w w' := by
  induction gs generalizing marked w w' with
  | nil => trivial
  | cons g gs ih =>
    change entry g marked + entries (nextMarked g marked) gs = 0 at z
    change (entry g marked = 1 → gateValue g w = gateValue g w') ∧ _
    exact ⟨fun h => by omega, ih _ _ _ (by omega)⟩

def remapInputs {m n : ℕ} (μ : Fin m → Option (Fin n)) (b : Bool)
    (y : Fin n → Bool) (i : Fin m) : Bool :=
  (μ i).elim b y

private def remapMask {m n : ℕ} (μ : Fin m → Option (Fin n)) : List Bool :=
  List.ofFn fun i => (μ i).isNone

private def remapStats {m n : ℕ} (μ : Fin m → Option (Fin n)) (b : Bool) : List Stat :=
  List.ofFn fun i => (μ i).elim (.inl b) (fun j => .inr j.val)

private lemma remapStats_valid {m n : ℕ} (μ : Fin m → Option (Fin n)) (b : Bool) :
    ∀ s ∈ remapStats μ b, s.Valid n := by
  intro s hs
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  cases h : μ i with
  | none => trivial
  | some j => simp [h, Stat.Valid]

private lemma getD_ofFn_in {α : Type*} {m i : ℕ} (f : Fin m → α) (d : α) (h : i < m) :
    (List.ofFn f).getD i d = f ⟨i, h⟩ := by
  have hi : i < (List.ofFn f).length := by simpa using h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem_ofFn]

private lemma getD_ofFn_out {α : Type*} {m i : ℕ} (f : Fin m → α) (d : α) (h : ¬ i < m) :
    (List.ofFn f).getD i d = d := by
  simp [List.getD_eq_getElem?_getD, h]

private lemma remapStats_marks {m n : ℕ} (μ : Fin m → Option (Fin n)) (b : Bool) :
    MarksConstants (remapMask μ) (remapStats μ b) := by
  refine ⟨by simp [remapMask, remapStats], ?_⟩
  intro i mark
  unfold remapMask at mark
  by_cases hi : i < m
  · rw [getD_ofFn_in _ _ hi] at mark
    refine ⟨b, ?_⟩
    rw [remapStats, getD_ofFn_in _ _ hi]
    simp [Option.isNone_iff_eq_none.mp mark]
  · rw [getD_ofFn_out _ _ hi] at mark
    contradiction

private lemma remapStats_eval {m n : ℕ} (μ : Fin m → Option (Fin n)) (b : Bool)
    (y : Fin n → Bool) :
    remap (remapStats μ b) (List.ofFn y) = List.ofFn (remapInputs μ b y) := by
  apply List.ext_getElem
  · simp [remap, remapStats]
  · intro i hi hi'
    simp only [remap, remapStats, List.getElem_map, List.getElem_ofFn, remapInputs]
    cases μ ⟨i, by simpa using hi'⟩ <;> simp [Stat.val]

private lemma remapInputs_agree {m n : ℕ} (μ : Fin m → Option (Fin n)) (y : Fin n → Bool) :
    agreeUnmarked (remapMask μ) (List.ofFn (remapInputs μ false y))
      (List.ofFn (remapInputs μ true y)) := by
  refine ⟨by simp [remapMask], by simp, ?_⟩
  intro i hi
  unfold remapMask at hi
  by_cases ht : i < m
  · rw [getD_ofFn_in _ _ ht] at hi
    rw [getD_ofFn_in _ _ ht, getD_ofFn_in _ _ ht]
    cases he : μ ⟨i, ht⟩ with
    | none => simp [he] at hi
    | some j => simp [remapInputs, he]
  · simp [ht]

private lemma simplify_nok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, NOk g := by
  intro g hg
  refine ⟨simplify_ok op m ins g hg, ?_⟩
  intro hn
  have hop : op = .not := (simplify_same_op op m ins g hg).symm.trans hn
  subst op
  rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
    simp [simplify, simpNot] at hg
  subst g
  simp

private lemma nok_elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate)
    (hacc : ∀ g ∈ acc.2, NOk g) : ∀ g ∈ (elim n gs acc).2, NOk g := by
  induction gs generalizing acc with
  | nil => exact hacc
  | cons g gs ih =>
    apply ih (elimStep n acc g)
    intro q hq
    change q ∈ acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (.inl false))).1.toList at hq
    rcases List.mem_append.mp hq with hm | hm
    · exact hacc _ hm
    · exact simplify_nok _ _ _ q (by simpa using hm)

lemma partition_counts (gs : List Gate) :
    nonNotCount gs + opCount isNotGate gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change opCount (fun o => !isNotGate o) (g :: gs) + opCount isNotGate (g :: gs) = _
    rw [opCount_cons, opCount_cons]
    cases isNotGate g.op <;> simp_all [nonNotCount, opCount] <;> omega

theorem reduceSize {m n : ℕ} (μ : Fin m → Option (Fin n)) (fixed : Bool) (C : Circuit)
    (legal : ∀ g ∈ C.gates, NOk g)
    (essential : ∃ y : Fin n → Bool,
      C.eval (List.ofFn (remapInputs μ false y)) ≠ C.eval (List.ofFn (remapInputs μ true y)))
    (varies : ∃ u v : Fin n → Bool,
      C.eval (List.ofFn (remapInputs μ fixed u)) ≠ C.eval (List.ofFn (remapInputs μ fixed v))) :
    ∃ D : Circuit, (∀ g ∈ D.gates, NOk g) ∧
      D.gates.length + 1 ≤ C.gates.length ∧
      ∀ y : Fin n → Bool, D.eval (List.ofFn y) = C.eval (List.ofFn (remapInputs μ fixed y)) := by
  let marks := remapMask μ
  let stats := remapStats μ fixed
  let run := elim n C.gates (stats, [])
  have rel (y : Fin n → Bool) : (run.1.getD C.output (.inl false)).val
      (wiresFrom run.2 (List.ofFn y)) = C.eval (List.ofFn (remapInputs μ fixed y)) := by
    rw [← remapStats_eval]
    exact (inv_elim n (List.ofFn y) (by simp) C.gates _ _ (fun g hg => (legal g hg).1)
      (init_inv n stats _ (remapStats_valid μ fixed))).2 C.output |>.2
  have outputUnmarked :
      (C.gates.foldl (fun a g => nextMarked g a) marks).getD C.output false = false := by
    by_contra! hn
    obtain ⟨b, hb⟩ := (folded_marks n C.gates marks (stats, [])
      (remapStats_marks μ fixed) legal).2 _ (Bool.eq_true_of_not_eq_false hn)
    obtain ⟨u,v,ne⟩ := varies
    have a := rel u
    have c := rel v
    change run.1.getD C.output (.inl false) = .inl b at hb
    rw [hb] at a c
    exact ne (a.symm.trans c)
  have lower : 1 ≤ entries marks C.gates := by
    by_contra! hz
    have ez : entries marks C.gates = 0 := by omega
    obtain ⟨y,ne⟩ := essential
    have eq := factor_at_entries C.gates marks _ _ (remapInputs_agree μ y)
      (zero_agrees _ _ _ _ ez) C.output outputUnmarked
    exact ne eq
  cases h : run.1.getD C.output (.inl false) with
  | inl b =>
    obtain ⟨u,v,ne⟩ := varies
    have a := rel u
    have c := rel v
    rw [h] at a c
    exact False.elim (ne (a.symm.trans c))
  | inr o =>
    refine ⟨⟨run.2,o⟩, nok_elim n C.gates (stats, []) (by simp), ?_, ?_⟩
    · have save := eliminate_entries n C.gates marks (stats, []) (remapStats_marks μ fixed) legal
      change nonNotCount run.2 + entries marks C.gates ≤ nonNotCount ([] : List Gate) + _ at save
      rw [show nonNotCount ([] : List Gate) = 0 from rfl, Nat.zero_add] at save
      change run.2.length + 1 ≤ C.gates.length
      have negs := elim_opCount_le isNotGate n C.gates (stats, [])
      change opCount isNotGate run.2 ≤ 0 + opCount isNotGate C.gates at negs
      have old := partition_counts C.gates
      have new := partition_counts run.2
      omega
    · intro y
      have eq := rel y
      rw [h] at eq
      exact eq

def trim (g : Gate) : Gate :=
  match g.op with
  | .not => ⟨.not, g.inputs.take 1⟩
  | _ => g

lemma trim_op (g : Gate) : (trim g).op = g.op := by
  rcases g with ⟨o,l⟩
  cases o <;> rfl

lemma trim_legal (g : Gate) (legal : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧
      g.inputs.length ≤ 2) : NOk (trim g) := by
  rcases g with ⟨o,l⟩
  rcases legal with ⟨h, len⟩
  change o = .and ∨ o = .or ∨ o = .not at h
  rcases h with rfl|rfl|rfl <;> simp [trim, NOk, Ok, len]

lemma trim_eval (g : Gate) (w : List Bool) : gateValue (trim g) w = gateValue g w := by
  rcases g with ⟨o,l⟩
  cases o <;> try rfl
  cases l <;> rfl

lemma trim_wires (gs : List Gate) (w : List Bool) :
    wiresFrom (gs.map trim) w = wiresFrom gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change wiresFrom (gs.map trim) (w ++ [gateValue (trim g) w]) =
      wiresFrom gs (w ++ [gateValue g w])
    rw [trim_eval, ih]

lemma trim_counts (f : GateOp → Bool) (gs : List Gate) :
    opCount f (gs.map trim) = opCount f gs := by
  induction gs <;> simp_all [opCount_cons, trim_op, List.map_cons]

lemma not_true (o : GateOp) : isNotGate o = true ↔ o = .not := by
  cases o <;> simp [isNotGate]

lemma not_false (o : GateOp) : isNotGate o = false ↔ o ≠ .not := by
  cases o <;> simp [isNotGate]

end Bridge

namespace Restrict
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Bridge Bridge.CircuitProof

theorem lower {m n k : ℕ} (f : (Fin m → Bool) → Bool) (μ : Fin m → Option (Fin n))
    (fixed : Bool)
    (essential : ∃ y : Fin n → Bool, f (remapInputs μ false y) ≠ f (remapInputs μ true y))
    (varies : ∃ y z : Fin n → Bool, f (remapInputs μ fixed y) ≠ f (remapInputs μ fixed z))
    (floor : ∀ t : ℕ, HasCircuitSize n (fun y => f (remapInputs μ fixed y)) t → k ≤ t) :
    ∀ s : ℕ, HasCircuitSize m f s → k + 1 ≤ s := by
  intro s h
  obtain ⟨A, fit, size, correct⟩ := h
  let C : Circuit := ⟨A.gates.map trim, A.output⟩
  have legal : ∀ g ∈ C.gates, NOk g := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact trim_legal a (fit a ha)
  have computes : ∀ x : Fin m → Bool, C.eval (List.ofFn x) = f x := by
    intro x
    change (wiresFrom (A.gates.map trim) (List.ofFn x)).getD A.output false = f x
    rw [trim_wires]
    exact correct x
  obtain ⟨D, legalD, saved, correctD⟩ := reduceSize μ fixed C legal
    (by simpa only [computes] using essential) (by simpa only [computes] using varies)
  have smaller : HasCircuitSize n (fun x => f (remapInputs μ fixed x)) D.gates.length :=
    ⟨D, fun g hg => (legalD g hg).1, le_rfl, fun x => (correctD x).trans (computes _)⟩
  have low := floor _ smaller
  change D.gates.length + 1 ≤ (A.gates.map trim).length at saved
  rw [List.length_map] at saved
  change A.gates.length ≤ s at size
  omega

end Restrict

namespace Solution
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Bridge Bridge.CircuitProof

def full (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6) || (x 0 && x 7) || (x 1 && x 3) || (x 1 && x 4) || (x 1 && x 5) || (x 1 && x 6) || (x 1 && x 7) || (x 2 && x 6) || (x 2 && x 7) || (x 3 && x 5) || (x 3 && x 6) || (x 3 && x 7) || (x 4 && x 5) || (x 4 && x 6) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 7)
def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [17, 16]⟩],18⟩

theorem basis : ∀ g ∈ witness.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  simp [witness]

set_option maxRecDepth 32000 in
theorem witnessEval : ∀ x : Fin 8 → Bool, witness.eval (List.ofFn x) = full x := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem graphAgrees : ∀ x : Fin 8 → Bool, full x = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by decide +kernel

def cutEight : Fin 8 → Option (Fin 7) := ![some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]
def middle (x : Fin 7 → Bool) := full (remapInputs cutEight false x)

theorem essentialEight : ∃ y : Fin 7 → Bool,
    full (remapInputs cutEight false y) ≠ full (remapInputs cutEight true y) :=
  ⟨![true, false, false, false, false, false, false], by decide⟩
theorem variesEight : ∃ y z : Fin 7 → Bool,
    full (remapInputs cutEight false y) ≠ full (remapInputs cutEight false z) :=
  ⟨![false, false, false, false, false, false, false], ![true, false, false, true, false, false, false], by decide⟩

def cutSeven : Fin 7 → Option (Fin 6) := ![none, some 2, some 5, some 3, some 4, some 0, some 1]
def small (x : Fin 6 → Bool) := middle (remapInputs cutSeven false x)

theorem essentialSeven : ∃ y : Fin 6 → Bool,
    middle (remapInputs cutSeven false y) ≠ middle (remapInputs cutSeven true y) :=
  ⟨![true, false, false, false, false, false], by decide⟩
theorem variesSeven : ∃ y z : Fin 6 → Bool,
    middle (remapInputs cutSeven false y) ≠ middle (remapInputs cutSeven false z) :=
  ⟨![false, false, false, false, false, false], ![true, false, true, false, false, false], by decide⟩

set_option maxRecDepth 32000 in
theorem knownFunction : Known.target = small := by
  funext x
  exact (by decide +kernel : ∀ z : Fin 6 → Bool, Known.target z = small z) x

theorem floorFrom_V_meta_9970__k9 (k : ℕ) (h : HasCircuitSize 6 small k) : 9 ≤ k := by
  rw [← knownFunction] at h
  exact Known.lower _ h

theorem floorMiddle : ∀ k : ℕ, HasCircuitSize 7 middle k → 10 ≤ k :=
  Restrict.lower (k := 9) middle cutSeven false essentialSeven variesSeven floorFrom_V_meta_9970__k9

theorem floorFull : ∀ k : ℕ, HasCircuitSize 8 full k → 11 ≤ k :=
  Restrict.lower (k := 10) full cutEight false essentialEight variesEight floorMiddle

theorem bound (gates : List Gate) (o : ℕ)
    (legal : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (correct : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = full x) :
    witness.gates.length ≤ gates.length := by
  have fan : FanInTwo (⟨gates,o⟩ : Circuit) := by
    intro g hg
    obtain ⟨choices, arity⟩ := legal g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using choices, arity⟩
  exact floorFull gates.length ⟨⟨gates,o⟩,fan,le_rfl,correct⟩
end Solution
end PEqualNP.Outside.L_meta_119199

open PEqualNP.Outside.L_meta_119199.Solution in
theorem PEqualNP.Outside.L_meta_119199 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o legal _ computes
  exact ⟨witness.gates, witness.output, basis,
    bound gates o legal (fun x => (computes x).trans (graphAgrees x).symm),
    fun x => (witnessEval x).trans (graphAgrees x)⟩
