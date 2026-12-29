import Std

/- Two thresholds on one prefix average.  Q is instantiated by a finite
   set of program labels. No part of a counter is put into a state. -/
namespace Clock
variable {Q : Type}

inductive Ins (Q : Type) where
  | stop
  | incA (q : Q)
  | incB (q : Q)
  | testA (zero pos : Q)
  | testB (zero pos : Q)

abbrev Prog (Q : Type) := Q → Ins Q

structure Cfg (Q : Type) where
  pc : Q
  a : Nat
  b : Nat

def step (m : Prog Q) (c : Cfg Q) : Cfg Q :=
  match m c.pc with
  | .stop => c
  | .incA q => ⟨q,c.a+1,c.b⟩
  | .incB q => ⟨q,c.a,c.b+1⟩
  | .testA i j => if c.a = 0 then ⟨i,0,c.b⟩ else ⟨j,c.a-1,c.b⟩
  | .testB i j => if c.b = 0 then ⟨i,c.a,0⟩ else ⟨j,c.a,c.b-1⟩

def run (m : Prog Q) (c : Cfg Q) : Nat → Cfg Q
  | 0 => c
  | n+1 => run m (step m c) n

def Halts (m : Prog Q) (c : Cfg Q) : Prop :=
  ∃ n, m (run m c n).pc = .stop

inductive Gear where
  | ia | ib | same | da | db

def speed : Gear → Nat
  | .ia => 95
  | .ib => 60
  | .same => 228
  | .da => 760
  | .db => 3420

theorem speed_pos (g : Gear) : 0 < (speed g : Int) := by
  cases g <;> decide

abbrev Plan (Q : Type) := Q × Gear

def select (m : Prog Q) (q : Q) (r : Nat) : Plan Q :=
  match m q with
  | .stop => (q,.same)
  | .incA i => (i,.ia)
  | .incB i => (i,.ib)
  | .testA i j => if r % 2 = 0 then (j,.da) else (i,.same)
  | .testB i j => if r % 3 = 0 then (j,.db) else (i,.same)

def tick (n a b : Nat) := 7^n * 2^a * 3^b

theorem tick_pos (n a b : Nat) : 0 < tick n a b :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide))

theorem tickA (n a b : Nat) : tick n (a+1) b = tick n a b * 2 := by
  simp only [tick, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem tickB (n a b : Nat) : tick n a (b+1) = tick n a b * 3 := by
  simp only [tick, Nat.pow_succ, Nat.mul_assoc]

theorem tickN (n a b : Nat) : tick (n+1) a b = tick n a b * 7 := by
  simp only [tick, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]

theorem oddA (n b : Nat) : tick n 0 b % 2 ≠ 0 := by
  induction b with
  | succ b ih => rw [tickB]; omega
  | zero =>
    induction n with
    | zero => decide
    | succ n ih => rw [tickN]; omega

theorem unitB (n a : Nat) : tick n a 0 % 3 ≠ 0 := by
  induction a with
  | succ a ih => rw [tickA]; omega
  | zero =>
    induction n with
    | zero => decide
    | succ n ih => rw [tickN]; omega

def time (n : Nat) (c : Cfg Q) := tick n c.a c.b

theorem timing (m : Prog Q) (c : Cfg Q) (n : Nat) :
    let t := time n c
    let p := select m c.pc (t%6)
    p.1 = (step m c).pc ∧ ∃ d : Nat, d > 0 ∧
      d * speed p.2 = t * 1140 ∧ t+t+d = time (n+1) (step m c) := by
  rcases c with ⟨q,a,b⟩
  dsimp only [time]
  have ht := tick_pos n a b
  cases e : m q with
  | stop =>
    simp only [select,step,e,speed,tickN]
    exact ⟨True.intro, tick n a b * 5, by omega, by omega, by omega⟩
  | incA i =>
    simp only [select,step,e,speed,tickN,tickA]
    exact ⟨True.intro, tick n a b * 12, by omega, by omega, by omega⟩
  | incB i =>
    simp only [select,step,e,speed,tickN,tickB]
    exact ⟨True.intro, tick n a b * 19, by omega, by omega, by omega⟩
  | testA i j =>
    cases a with
    | zero =>
      have h : tick n 0 b % 6 % 2 ≠ 0 := by have := oddA n b; omega
      simp only [select,step,e,h,ite_false,ite_true,speed,tickN]
      exact ⟨True.intro, tick n 0 b * 5, by omega, by omega, by omega⟩
    | succ a =>
      have h : tick n (a+1) b % 6 % 2 = 0 := by rw [tickA]; omega
      simp only [select,step,e,h,ite_true,Nat.succ_ne_zero,ite_false,
        Nat.add_sub_cancel,speed,tickN]
      rw [tickA]
      rw [tickA] at ht
      exact ⟨True.intro, tick n a b * 3, by omega, by omega, by omega⟩
  | testB i j =>
    cases b with
    | zero =>
      have h : tick n a 0 % 6 % 3 ≠ 0 := by have := unitB n a; omega
      simp only [select,step,e,h,ite_false,ite_true,speed,tickN]
      exact ⟨True.intro, tick n a 0 * 5, by omega, by omega, by omega⟩
    | succ b =>
      have h : tick n a (b+1) % 6 % 3 = 0 := by rw [tickB]; omega
      simp only [select,step,e,h,ite_true,Nat.succ_ne_zero,ite_false,
        Nat.add_sub_cancel,speed,tickN]
      rw [tickB]
      rw [tickB] at ht
      exact ⟨True.intro, tick n a b, by omega, by omega, by omega⟩

inductive Node (Q : Type) where
  | base (q : Q) (incoming : Option Gear)
  | rise (p : Plan Q)
  | peak (p : Plan Q)
  | fall (p : Plan Q)

open Node

def weight : Node Q → Int
  | base _ none => 0
  | base _ (some g) => -(speed g : Int)
  | rise _ | peak _ => 1140
  | fall p => -(speed p.2 : Int)

def up (p : Plan Q) : Node Q × Node Q := (rise p, peak p)
def down (p : Plan Q) : Node Q × Node Q := (fall p, base p.1 (some p.2))

def choices (m : Prog Q) (r : Nat) : Node Q → Node Q × Node Q
  | base q _ => up (select m q r)
  | rise p => up p
  | peak p | fall p => down p

abbrev State (Q : Type) := Node Q × Fin 6

def Edge (m : Prog Q) (s v : State Q) : Prop :=
  v.2.val = (s.2.val + 1) % 6 ∧
  (v.1 = (choices m s.2.val s.1).1 ∨ v.1 = (choices m s.2.val s.1).2)

theorem total (m : Prog Q) (s : State Q) : ∃ v, Edge m s v :=
  ⟨((choices m s.2.val s.1).1, ⟨_, Nat.mod_lt (s.2.val + 1) (by decide : 0 < 6)⟩),
    rfl, Or.inl rfl⟩

structure Hist (Q : Type) where
  s : Node Q
  t : Nat
  z : Int

def view (h : Hist Q) : State Q :=
  (h.s, ⟨h.t%6, Nat.mod_lt _ (by decide)⟩)

def put (h : Hist Q) (s : Node Q) : Hist Q := ⟨s,h.t+1,h.z+weight s⟩

-- Only two average thresholds, cross-multiplied by the inclusive length.
def OK (h : Hist Q) : Prop :=
  match h.s with
  | base .. => h.z = 0
  | rise _ => h.z < (h.t : Int)*570
  | peak _ => h.z = (h.t : Int)*570
  | fall _ => h.z > 0

def Stop (m : Prog Q) (h : Hist Q) : Prop :=
  match h.s with
  | base q _ => m q = .stop
  | _ => False

def Move (m : Prog Q) (h k : Hist Q) : Prop :=
  ¬Stop m h ∧ Edge m (view h) (view k) ∧ k = put h k.s ∧ OK k

def Forced (m : Prog Q) (h k : Hist Q) : Prop :=
  Move m h k ∧ ∀ y, Move m h y → y = k

theorem options (m : Prog Q) (h k : Hist Q) (x y : Node Q)
    (e : choices m (h.t%6) h.s = (x,y)) :
    Move m h k ↔ ¬Stop m h ∧ (k = put h x ∨ k = put h y) ∧ OK k := by
  simp only [Move,Edge,view,e]
  constructor
  · rintro ⟨a,⟨_,b⟩,c,d⟩
    exact ⟨a,b.imp (fun i => c.trans (congrArg (put h) i))
      (fun i => c.trans (congrArg (put h) i)),d⟩
  · have r : (h.t+1)%6 = (h.t%6+1)%6 := by omega
    rintro ⟨a,b|b,d⟩ <;> subst k
    · exact ⟨a,⟨r,Or.inl rfl⟩,rfl,d⟩
    · exact ⟨a,⟨r,Or.inr rfl⟩,rfl,d⟩

theorem forceLeft {m : Prog Q} {h : Hist Q} {x y : Node Q}
    (a : ¬Stop m h) (e : choices m (h.t%6) h.s = (x,y))
    (b : OK (put h x)) (c : ¬OK (put h y)) : Forced m h (put h x) := by
  refine ⟨(options m _ _ _ _ e).mpr ⟨a,Or.inl rfl,b⟩, ?_⟩
  intro k hk
  obtain ⟨_,d|d,f⟩ := (options m _ _ _ _ e).mp hk
  · exact d
  · exact False.elim (c (d ▸ f))

theorem forceRight {m : Prog Q} {h : Hist Q} {x y : Node Q}
    (a : ¬Stop m h) (e : choices m (h.t%6) h.s = (x,y))
    (b : ¬OK (put h x)) (c : OK (put h y)) : Forced m h (put h y) := by
  refine ⟨(options m _ _ _ _ e).mpr ⟨a,Or.inr rfl,c⟩, ?_⟩
  intro k hk
  obtain ⟨_,d|d,f⟩ := (options m _ _ _ _ e).mp hk
  · exact False.elim (b (d ▸ f))
  · exact d

inductive Segment (m : Prog Q) : Hist Q → Hist Q → Prop where
  | one {h k} : Forced m h k → Segment m h k
  | more {h k l} : Forced m h k → Segment m k l → Segment m h l

theorem Segment.join {m : Prog Q} {h k l : Hist Q} (u : Segment m h k)
    (v : Segment m k l) : Segment m h l := by
  induction u with
  | one a => exact .more a v
  | more a _ ih => exact .more a (ih v)

theorem ascent {m : Prog Q} (p : Plan Q) (k : Nat) (h : Hist Q)
    (a : ¬Stop m h) (e : choices m (h.t%6) h.s = up p)
    (eq : h.z + (k+1 : Nat)*570 = (h.t : Int)*570) :
    Segment m h ⟨peak p,h.t+(k+1),h.z+(k+1 : Nat)*1140⟩ := by
  induction k generalizing h with
  | zero =>
    have f := forceRight a e (by simp only [OK,put,weight]; omega)
      (by simp only [OK,put,weight]; omega)
    simpa [put,weight] using Segment.one f
  | succ k ih =>
    have f := forceLeft a e (by simp only [OK,put,weight]; omega)
      (by simp only [OK,put,weight]; omega)
    have v := ih (put h (rise p)) (by simp [Stop,put]) rfl
      (by simp only [put,weight]; omega)
    have d := Segment.more f v
    simp only [put,weight] at d
    rw [show h.t+1+(k+1) = h.t+(k+1+1) by omega,
        show h.z+1140+(k+1 : Nat)*1140 = h.z+(k+1+1 : Nat)*1140 by omega] at d
    exact d

theorem descent {m : Prog Q} (p : Plan Q) (k : Nat) (h : Hist Q)
    (a : ¬Stop m h) (e : choices m (h.t%6) h.s = down p)
    (eq : h.z = ((k+1 : Nat) : Int)*speed p.2) :
    Segment m h ⟨base p.1 (some p.2),h.t+(k+1),0⟩ := by
  induction k generalizing h with
  | zero =>
    have f := forceRight a e (by simp [OK,put,weight,eq,Int.add_right_neg])
      (by simp [OK,put,weight,eq,Int.add_right_neg])
    simpa [put,weight,eq,Int.add_right_neg] using Segment.one f
  | succ k ih =>
    have pos := speed_pos p.2
    have rem : (0 : Int) < ((k+1 : Nat) : Int)*speed p.2 :=
      Int.mul_pos (by omega) pos
    rw [Int.natCast_add, Int.natCast_one,Int.add_mul,Int.one_mul] at eq
    have f := forceLeft a e (by simp only [OK,put,weight]; omega)
      (by simp only [OK,put,weight]; omega)
    have v := ih (put h (fall p)) (by simp [Stop,put]) rfl
      (by simp only [put,weight]; omega)
    have d := Segment.more f v
    simp only [put] at d
    rw [show h.t+1+(k+1) = h.t+(k+1+1) by omega] at d
    exact d

def boundary (c : Cfg Q) (n : Nat) (g : Option Gear) : Hist Q :=
  ⟨base c.pc g,time n c,0⟩

theorem instruction (m : Prog Q) (c : Cfg Q) (n : Nat) (g : Option Gear)
    (a : m c.pc ≠ .stop) :
    ∃ g', Segment m (boundary c n g) (boundary (step m c) (n+1) g') := by
  let p := select m c.pc (time n c % 6)
  obtain ⟨hq,d,hd,hs,ht⟩ := timing m c n
  change p.1 = _ at hq
  change d * speed p.2 = time n c * 1140 at hs
  obtain ⟨k,hk⟩ : ∃ k, time n c = k+1 := by
    have hz : 0 < time n c := tick_pos ..
    exact ⟨time n c - 1, by omega⟩
  have u := ascent (m:=m) p k (boundary c n g) a rfl
    (by simp [boundary,hk])
  simp only [boundary,← hk,Int.zero_add] at u
  cases d with
  | zero => omega
  | succ d =>
    have v := descent (m:=m) p d
      ⟨peak p,time n c + time n c,(time n c : Int)*1140⟩
      (by simp [Stop]) rfl (by
        have h := congrArg Int.ofNat hs
        simpa [Int.natCast_mul] using h.symm)
    change time n c + time n c + (d+1) = _ at ht
    rw [ht,hq] at v
    exact ⟨some p.2, u.join v⟩

-- The remaining proof relates the forced segments to strong until and EG.
inductive Reaches (m : Prog Q) : Hist Q → Prop where
  | done {h} : Stop m h → Reaches m h
  | next {h k} : Move m h k → Reaches m k → Reaches m h

theorem segReach {m : Prog Q} {h l : Hist Q} (s : Segment m h l) :
    Reaches m h ↔ Reaches m l := by
  have single : ∀ {x y}, Forced m x y → (Reaches m x ↔ Reaches m y) := by
    intro x y f
    refine ⟨?_, Reaches.next f.1⟩
    intro r
    cases r with
    | done a => exact False.elim (f.1.1 a)
    | next b t => exact f.2 _ b ▸ t
  induction s with
  | one a => exact single a
  | more a _ ih => exact (single a).trans ih

theorem haltReach (m : Prog Q) (c : Cfg Q) (n : Nat) (g : Option Gear)
    (h : Halts m c) : Reaches m (boundary c n g) := by
  obtain ⟨i,hi⟩ := h
  induction i generalizing c n g with
  | zero => exact .done hi
  | succ i ih =>
    by_cases b : m c.pc = .stop
    · exact .done b
    · obtain ⟨g',s⟩ := instruction m c n g b
      exact (segReach s).mpr (ih _ _ _ hi)

def Safe (m : Prog Q) (h : Hist Q) : Prop :=
  ∃ c n g, ¬Halts m c ∧ (h = boundary c n g ∨ Segment m h (boundary c n g))

theorem safeStep {m : Prog Q} {h : Hist Q} (a : Safe m h) :
    ∃ k, Forced m h k ∧ Safe m k := by
  have advance : ∀ {c n g}, ¬Halts m c → Segment m h (boundary c n g) →
      ∃ k, Forced m h k ∧ Safe m k := by
    intro c n g b s
    cases s with
    | one f => exact ⟨_,f,c,n,g,b,Or.inl rfl⟩
    | more f t => exact ⟨_,f,c,n,g,b,Or.inr t⟩
  obtain ⟨c,n,g,b,e|e⟩ := a
  · subst h
    obtain ⟨_,s⟩ := instruction m c n g (fun x => b ⟨0,x⟩)
    exact advance (fun ⟨i,hi⟩ => b ⟨i+1,hi⟩) s
  · exact advance b e

theorem disjoint {m : Prog Q} {h : Hist Q} (r : Reaches m h) : ¬ Safe m h := by
  induction r with
  | done a =>
    intro s
    obtain ⟨_,f,_⟩ := safeStep s
    exact f.1.1 a
  | next b _ ih =>
    intro s
    obtain ⟨_,f,t⟩ := safeStep s
    exact ih ((f.2 _ b).symm ▸ t)

def start (q : Q) : Cfg Q := ⟨q,0,0⟩
def root (q : Q) := boundary (start q) 0 none

theorem rootSafe {m : Prog Q} {q : Q} (a : ¬Halts m (start q)) :
    Safe m (root q) :=
  ⟨_,0,none,a,Or.inl rfl⟩

theorem reach_iff (m : Prog Q) (q : Q) :
    Reaches m (root q) ↔ Halts m (start q) := by
  constructor
  · intro r
    exact Classical.byContradiction (fun b => disjoint r (rootSafe b))
  · exact haltReach m _ _ _

def Forever (m : Prog Q) (h : Hist Q) : Prop :=
  ∃ f : Nat → Hist Q, f 0 = h ∧ ∀ i, Move m (f i) (f (i+1))

theorem safeForever {m : Prog Q} {h : Hist Q} (s : Safe m h) : Forever m h := by
  let A := {y : Hist Q // Safe m y}
  have next : ∀ y : A, ∃ z : A, Move m y.val z.val := by
    intro y
    obtain ⟨z,f,t⟩ := safeStep y.property
    exact ⟨⟨z,t⟩,f.1⟩
  let f : Nat → A := Nat.rec ⟨h,s⟩ (fun _ x => Classical.choose (next x))
  exact ⟨fun i => (f i).val,rfl,fun i => Classical.choose_spec (next (f i))⟩

theorem noForever {m : Prog Q} {h : Hist Q} (r : Reaches m h) : ¬Forever m h := by
  induction r with
  | done a =>
    rintro ⟨f,e,b⟩
    exact (b 0).1 (e.symm ▸ a)
  | next b _ ih =>
    rintro ⟨f,e,t⟩
    have x := t 0
    rw [e] at x
    -- At most one of the two proposed destinations passes the test.
    have det : ∀ {u v w}, Move m u v → Move m u w → v = w := by
      intro u v w i j
      have aux := options m u v _ _ (Prod.eta (choices m (u.t%6) u.s)).symm
      have aux' := options m u w _ _ (Prod.eta (choices m (u.t%6) u.s)).symm
      obtain ⟨_,iv,ov⟩ := aux.mp i
      obtain ⟨_,jw,ow⟩ := aux'.mp j
      rcases iv with iv|iv <;> rcases jw with jw|jw <;> subst v w
      · rfl
      · cases hu : u.s <;> simp [hu,choices,up,down,OK,put,weight] at ov ow <;> omega
      · cases hu : u.s <;> simp [hu,choices,up,down,OK,put,weight] at ov ow <;> omega
      · rfl
    exact ih ⟨fun i => f (i+1), det x b, fun i => t (i+1)⟩

-- Actual infinite state paths, not macro-step or completed-block semantics.
abbrev Trace (Q : Type) := Nat → State Q
def prefixSum (w : Trace Q) : Nat → Int
  | 0 => weight (w 0).1
  | i+1 => prefixSum w i + weight (w (i+1)).1

def atPos (w : Trace Q) (i : Nat) : Hist Q :=
  ⟨(w i).1,i+1,prefixSum w i⟩

def Path (m : Prog Q) (q : Q) (w : Trace Q) : Prop :=
  w 0 = view (root q) ∧ ∀ i, Edge m (w i) (w (i+1))

def EG (m : Prog Q) (q : Q) : Prop :=
  ∃ w, Path m q w ∧ ∀ i, OK (atPos w i) ∧ ¬Stop m (atPos w i)

def EU (m : Prog Q) (q : Q) : Prop :=
  ∃ w, Path m q w ∧ ∃ j, (OK (atPos w j) ∧ Stop m (atPos w j)) ∧
    ∀ i, i < j → OK (atPos w i) ∧ ¬Stop m (atPos w i)

theorem initEq {m : Prog Q} {q : Q} {w : Trace Q} (a : Path m q w) :
    atPos w 0 = root q := by
  unfold atPos
  rw [prefixSum,a.1]
  rfl

theorem sync {m : Prog Q} {q : Q} {w : Trace Q} (a : Path m q w) (i : Nat) :
    view (atPos w i) = w i := by
  induction i with
  | zero => rw [initEq a,a.1]
  | succ i ih =>
    have b := (a.2 i).1
    rw [← ih] at b
    refine Prod.ext rfl ?_
    apply Fin.ext
    change (i+1+1)%6 = _
    change _ = ((i+1)%6+1)%6 at b
    omega

theorem traceMove {m : Prog Q} {q : Q} {w : Trace Q} (a : Path m q w) (i : Nat)
    (b : ¬Stop m (atPos w i)) (c : OK (atPos w (i+1))) :
    Move m (atPos w i) (atPos w (i+1)) :=
  ⟨b, by rw [sync a,sync a]; exact a.2 i,rfl,c⟩

def Follows (m : Prog Q) (f : Nat → Hist Q) : Prop :=
  ∀ i, Edge m (view (f i)) (view (f (i+1))) ∧ f (i+1) = put (f i) (f (i+1)).s

theorem project {m : Prog Q} {q : Q} {f : Nat → Hist Q}
    (e : f 0 = root q) (d : Follows m f) :
    Path m q (view ∘ f) ∧ ∀ i, atPos (view ∘ f) i = f i := by
  refine ⟨⟨congrArg view e,fun i => (d i).1⟩,?_⟩
  intro i
  induction i with
  | zero => exact (initEq (m:=m) (w:=view ∘ f)
      ⟨congrArg view e,fun i => (d i).1⟩).trans e.symm
  | succ i ih =>
    change put (atPos (view ∘ f) i) (f (i+1)).s = _
    rw [ih]
    exact (d i).2.symm

theorem eg_nonhalt (m : Prog Q) (q : Q) : EG m q ↔ ¬Halts m (start q) := by
  constructor
  · rintro ⟨w,a,b⟩ t
    exact noForever ((reach_iff m q).mpr t)
      ⟨atPos w,initEq a,fun i => traceMove a i (b i).2 (b (i+1)).1⟩
  · intro b
    obtain ⟨f,e,d⟩ := safeForever (rootSafe b)
    obtain ⟨a,u⟩ := project (m:=m) e (fun i => ⟨(d i).2.1,(d i).2.2.1⟩)
    refine ⟨_,a,fun i => ?_⟩
    rw [u]
    refine ⟨?_,(d i).1⟩
    cases i with
    | zero => rw [e]; rfl
    | succ j => exact (d j).2.2.2

theorem extend (m : Prog Q) (h : Hist Q) : ∃ f, f 0 = h ∧ Follows m f := by
  let g (x : Hist Q) := put x (choices m (x.t%6) x.s).1
  let f : Nat → Hist Q := Nat.rec h (fun _ x => g x)
  refine ⟨f,rfl,fun i => ⟨⟨?_,Or.inl rfl⟩,rfl⟩⟩
  change ((f i).t+1)%6 = ((f i).t%6+1)%6
  omega

theorem finiteRun {m : Prog Q} {h : Hist Q} (r : Reaches m h) :
    ∃ f, f 0 = h ∧ Follows m f ∧ ∃ j, Stop m (f j) ∧
      ∀ i, i < j → Move m (f i) (f (i+1)) := by
  induction r with
  | done s =>
    obtain ⟨f,e,d⟩ := extend m _
    exact ⟨f,e,d,0,by rw [e]; exact s,by intro i hi; omega⟩
  | @next h k b _ ih =>
    obtain ⟨f,e,d,j,s,t⟩ := ih
    let g : Nat → Hist Q := fun i => Nat.casesOn i h f
    have z : Move m (g 0) (g 1) := by change Move m h (f 0); rw [e]; exact b
    refine ⟨g,rfl,?_,j+1,s,?_⟩
    · intro i
      cases i with
      | zero => exact ⟨z.2.1,z.2.2.1⟩
      | succ i => exact d i
    · intro i hi
      cases i with
      | zero => exact z
      | succ i => exact t i (by omega)

theorem fromPrefix {m : Prog Q} (f : Nat → Hist Q) (j : Nat)
    (s : Stop m (f j)) (t : ∀ i, i < j → Move m (f i) (f (i+1))) :
    Reaches m (f 0) := by
  induction j generalizing f with
  | zero => exact .done s
  | succ j ih =>
    exact .next (t 0 (by omega)) (ih (fun i => f (i+1)) s
      (fun i hi => t (i+1) (by omega)))

theorem eu_halt (m : Prog Q) (q : Q) : EU m q ↔ Halts m (start q) := by
  rw [← reach_iff]
  constructor
  · rintro ⟨w,a,j,⟨oj,s⟩,b⟩
    rw [← initEq a]
    refine fromPrefix (atPos w) j s (fun i hi => traceMove a i (b i hi).2 ?_)
    by_cases e : i+1 = j
    · rw [e]; exact oj
    · exact (b (i+1) (by omega)).1
  · intro r
    obtain ⟨f,e,d,j,s,t⟩ := finiteRun r
    obtain ⟨a,u⟩ := project e d
    have ok : ∀ i, i ≤ j → OK (atPos (view ∘ f) i) := by
      intro i hi
      rw [u]
      cases i with
      | zero => rw [e]; rfl
      | succ i => exact (t i hi).2.2.2
    exact ⟨_,a,j,⟨ok j (by omega), by rw [u]; exact s⟩,
      fun i hi => ⟨ok i (by omega),by rw [u]; exact (t i hi).1⟩⟩

-- Universal LTL: F(not OK or Stop) on every path.
def AllEventuallyBad (m : Prog Q) (q : Q) : Prop :=
  ∀ w, Path m q w → ∃ i, ¬OK (atPos w i) ∨ Stop m (atPos w i)

theorem ltl_halt (m : Prog Q) (q : Q) :
    AllEventuallyBad m q ↔ Halts m (start q) := by
  classical
  have d : AllEventuallyBad m q ↔ ¬ EG m q := by
    unfold AllEventuallyBad EG
    constructor
    · rintro b ⟨w,a,h⟩
      obtain ⟨i,x|x⟩ := b w a
      · exact x (h i).1
      · exact (h i).2 x
    · intro b w a
      apply Classical.byContradiction
      intro u
      exact b ⟨w,a,fun i => ⟨Classical.byContradiction (fun x => u ⟨i,.inl x⟩),
        fun x => u ⟨i,.inr x⟩⟩⟩
  rw [d,eg_nonhalt]; simp

-- The boundary decoder for an M-bit block ending in one.
-- p/M is the threshold, L the number of completed blocks, S the number of ones.
theorem two_positions (p M L S : Nat) (hp : 0 < p) (hm : p < M)
    (hl : 0 < L) (hs : 0 < S) :
    ((M*S ≥ p*(M*L)) ↔ S ≥ p*L) ∧
    ((M*(S-1) ≥ p*(M*L-1)) ↔ S > p*L) := by
  have pos : 0 < M := by omega
  have pos' : 0 < M*L := Nat.mul_pos pos hl
  have h := Nat.mul_le_mul_left M (show 1 ≤ S by omega)
  have h' := Nat.mul_le_mul_left p (show 1 ≤ M*L by omega)
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,Nat.mul_left_comm p M L]
  simp only [Nat.mul_one,Nat.mul_left_comm p M L] at h h'
  constructor
  · exact ⟨fun x => Nat.le_of_mul_le_mul_left x pos,Nat.mul_le_mul_left M⟩
  · constructor
    · intro a
      apply Nat.lt_of_not_ge
      intro b
      have := Nat.mul_le_mul_left M b
      omega
    · intro b
      have c := Nat.mul_le_mul_left M (show p*L + 1 ≤ S by omega)
      rw [Nat.mul_add,Nat.mul_one] at c
      omega

end Clock
#print axioms Clock.timing
#print axioms Clock.total
#print axioms Clock.ascent
#print axioms Clock.descent
#print axioms Clock.instruction
#print axioms Clock.reach_iff
#print axioms Clock.sync
#print axioms Clock.eg_nonhalt
#print axioms Clock.eu_halt
#print axioms Clock.ltl_halt
#print axioms Clock.two_positions
