From HoTT Require Import Basics Types Pointed HFiber.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Module BracketingCoherence.

(** An interval records the first and last vertex of a parenthesized
    product.  A leaf consumes exactly one edge, and a branch glues
    adjacent intervals at their shared vertex. *)
Inductive tree : nat -> nat -> Type :=
| leaf (i:nat) : tree i (S i)
| branch {i j k:nat} : tree i j -> tree j k -> tree i k.

Inductive route : forall {i j}, tree i j -> tree i j -> Type :=
| stay {i j} (s:tree i j) : route s s
| rotate {i j k l} (a:tree i j)(b:tree j k)(c:tree k l) :
    route (branch a (branch b c)) (branch (branch a b) c)
| before {i j k} (a:tree i j){b c:tree j k} :
    route b c -> route (branch a b) (branch a c)
| after {i j k} {a b:tree i j} (c:tree j k) :
    route a b -> route (branch a c) (branch b c)
| back {i j}{a b:tree i j} : route a b -> route b a
| then_move {i j}{a b c:tree i j} : route a b -> route b c -> route a c.

Section Evaluation.
Context {X:Type} (x:X).
Definition string := {v:nat->X & ((x=v O) * (forall i, v i=v(S i)))%type}.
Definition identity : string := (fun _=>x;(1,fun _=>1)).
Local Definition vertices (s:string) := s.1.
Fixpoint prefix (s:string)(n:nat) : x=vertices s n :=
  match n with O=>fst s.2 | S k=>prefix s k @ snd s.2 k end.

Local Definition path_string `{Funext} {v w:nat->X}(q:v=w) (a:x=v O)(b:x=w O)
  (f:forall i,v i=v(S i))(g:forall i,w i=w(S i))
  (start:a @ apD10 q O=b)
  (steps:forall i,f i @ apD10 q (S i)=apD10 q i @ g i) :
  (v;(a,f))=(w;(b,g)) :> string.
Proof.
  destruct q. cbn in start,steps.
  assert (h:a=b) by exact ((concat_p1 a)^ @ start). destruct h.
  apply (ap (fun u=>(v;(a,u)))). apply path_forall. intro i.
  exact ((concat_p1 _)^ @ steps i @ concat_1p _).
Defined.

Local Definition string_contr `{Funext} : Contr string.
Proof.
  refine (Build_Contr _ identity _). intros [v [a f]].
  pose (s:=(v;(a,f)):string).
  pose (q:=path_forall (fun _=>x) v (prefix s)).
  pose (beta:=apD10_path_forall (fun _=>x) v (prefix s)).
  apply (path_string q).
  - exact (concat_1p _ @ beta O).
  - intro i. exact (concat_1p _ @ beta (S i) @ whiskerR (beta i)^ (f i)).
Defined.

Fixpoint evaluate {i j}(t:tree i j)(s:string) : vertices s i=vertices s j :=
  match t with
  | leaf k=>snd s.2 k
  | @branch _ _ _ l r=>evaluate l s @ evaluate r s
  end.
Fixpoint at_identity {i j}(t:tree i j) : evaluate t identity = idpath x :=
  match t with
  | leaf _=>1
  | @branch _ _ _ a b=>at_identity a @@ at_identity b
  end.

Fixpoint travel {i j}{a b:tree i j}(d:route a b)(s:string) :
  evaluate a s=evaluate b s :=
  match d with
  | @stay _ _ _=>1
  | @rotate _ _ _ _ l m r=>concat_p_pp (evaluate l s) (evaluate m s) (evaluate r s)
  | @before _ _ _ l _ _ q=>whiskerL (evaluate l s) (travel q s)
  | @after _ _ _ _ _ r p=>whiskerR (travel p s) (evaluate r s)
  | @back _ _ _ _ p=>(travel p s)^
  | @then_move _ _ _ _ _ p q=>travel p s @ travel q s
  end.

Local Definition rotation_unit (a b c:x=x)(u:a=1)(v:b=1)(w:c=1) :
  concat_p_pp a b c @ ((u @@ v) @@ w) = u @@ (v @@ w).
Proof.
  revert a u. apply paths_ind_r. revert b v. apply paths_ind_r.
  revert c w. apply paths_ind_r. reflexivity.
Defined.
Local Definition before_unit (a b c:x=x)(u:a=1)(v:b=1)(w:c=1)
  (p:b=c)(h:p@w=v) : whiskerL a p @ (u @@ w) = u @@ v.
Proof. destruct p. rewrite concat_1p in h. destruct h. apply concat_1p. Defined.
Local Definition after_unit (a b c:x=x)(u:a=1)(v:b=1)(w:c=1)
  (p:a=b)(h:p@v=u) : whiskerR p c @ (v @@ w) = u @@ w.
Proof. destruct p. rewrite concat_1p in h. destruct h. apply concat_1p. Defined.
Local Definition back_unit {Y:Type}{a b t:Y}(p:a=b)(v:b=t)(u:a=t)
  (h:p@v=u) : p^@u=v.
Proof. destruct p. exact (concat_1p _ @ h^ @ concat_1p _). Defined.
Local Definition then_unit {Y:Type}{a b c t:Y}(p:a=b)(q:b=c)(w:c=t)(v:b=t)(u:a=t)
  (h:p@v=u)(k:q@w=v) : (p@q)@w=u :=
  (concat_p_pp p q w)^ @ whiskerL p k @ h.

Definition travel_unit {i j}{a b:tree i j}(d:route a b) :
  travel d identity @ at_identity b=at_identity a.
Proof.
  induction d; cbn.
  - apply concat_1p.
  - apply rotation_unit.
  - apply before_unit. exact IHd.
  - apply after_unit. exact IHd.
  - apply back_unit. exact IHd.
  - eapply then_unit; eassumption.
Defined.

Context `{Funext}.
(** A normalized comparison records an actual path for every composable
    string and fixes its value on the string of identities. *)
Definition normalized {i j}(a b:tree i j) :=
  {f:forall s:string, evaluate a s=evaluate b s &
     f identity=at_identity a @ (at_identity b)^}.
Definition normal_route {i j}{a b:tree i j}(d:route a b) : normalized a b.
Proof.
  exists (travel d). apply moveL_pV. exact (travel_unit d).
Defined.
Definition comparisons_contractible {i j}(a b:tree i j) : Contr (normalized a b).
Proof.
  exact (contr_map_isequiv
    (@equiv_contr_forall _ string string_contr (fun s=>evaluate a s=evaluate b s))
    (at_identity a @ (at_identity b)^)).
Defined.

Definition parallel_routes {i j}{a b:tree i j}(d e:route a b)(s:string) :
  travel d s=travel e s :=
  ap (fun k:normalized a b=>k.1 s)
    (@path_contr _ (comparisons_contractible a b) (normal_route d) (normal_route e)).

(** At depth one the filler joins any two normalized comparisons. Each
    further successor fills a pair of parallel cells from the previous
    identity type. Applying evaluation to their paths specializes each
    boundary to the desired string. *)
Fixpoint boundaries (n:nat)(T:Type) : Type :=
  match n with O=>T | S k=>forall u v:T,boundaries k (u=v) end.
Fixpoint fill (n:nat)(T:Type)(c:Contr T) : boundaries n T :=
  match n with O=>@center T c
  | S k=>fun u v=>fill k (u=v) (@contr_paths_contr _ c u v) end.
Definition higher_fill {i j}(a b:tree i j)(depth:nat) :
  boundaries depth (normalized a b) := fill depth _ (comparisons_contractible a b).
End Evaluation.

Definition loop_inputs {B A:pType}(e:A <~>* loops B)(inputs:nat->A) :
  string (point B) := (fun _=>point B;(1,fun i=>e (inputs i))).
Definition loop_composites `{Funext}{B A:pType}(e:A <~>* loops B)(inputs:nat->A)
  {i j}{a b:tree i j}(d f:route a b) :
  travel (point B) d (loop_inputs e inputs)=travel (point B) f (loop_inputs e inputs) :=
  parallel_routes (point B) d f (loop_inputs e inputs).
End BracketingCoherence.
