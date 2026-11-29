From HoTT Require Import Basics Types HSet HFiber Truncations.
Require Import TripleSheetTransfer.
Local Open Scope path_scope.
Module TripleSheetRestriction.
Module T := TripleSheetTransfer.TripleSheetTransfer.
Local Definition pair {X:Type}{x:X}(p:x=x) := p@p.
Local Definition conj {X:Type}{x y:X}(r:x=y)(p:y=y):x=x := r@p@r^.
Local Definition conj_pair {X:Type}{x y:X}(r:x=y)(p:y=y):pair (conj r p)=conj r (pair p).
Proof. destruct r. unfold pair,conj. hott_simpl. Defined.
Local Definition conj_unit {X:Type}{x y:X}(r:x=y):conj r 1=1.
Proof. destruct r. reflexivity. Defined.
Local Definition conj_detect {X:Type}{x y:X}(r:x=y)(p:y=y):conj r p=1 -> p=1.
Proof. destruct r. unfold conj. hott_simpl. Defined.
Local Definition square_product {X:Type}{x:X}(comm:forall p q:x=x,p@q=q@p)(p q:x=x) :
  pair (p@q)=pair p @ pair q.
Proof. unfold pair. repeat rewrite concat_pp_p.
  exact (whiskerL p (concat_p_pp q p q @ whiskerR (comm q p) q @ concat_pp_p p q q)).
Defined.
Local Definition two_cases (e:T.Three<~>T.Three)(fixes:e T.one=T.one) :
  ((e T.two=T.two)*(e T.three=T.three)+(e T.two=T.three)*(e T.three=T.two))%type.
Proof.
  assert (cases:forall a b:T.Three,e T.two=a->e T.three=b->
    ((a=T.two)*(b=T.three)+(a=T.three)*(b=T.two))%type).
  { intros [] [] p q; try (first [pose proof (equiv_inj e (p @ fixes^)) as bad |
       pose proof (equiv_inj e (q @ fixes^)) as bad | pose proof (equiv_inj e (p @ q^)) as bad];discriminate bad).
    all: first [left; split;reflexivity | right;split;reflexivity]. }
  exact (cases _ _ 1 1).
Defined.

Section Restriction.
Context `{Funext} {B:Type}(F:B->Type)(b:B)(j0:F b).
Local Notation j := (b;j0).
Local Notation proj := (@pr1 B F).
Context (comm:forall p q:j=j,p@q=q@p)(lab:T.Three<~>F b)(lab_first:lab T.one=j0)
  (routes:forall i:F b,j=(b;i)) (inj:forall u v:j=j,ap proj u=ap proj v->u=v).
Context (g:j=j)(four:pair (pair g)=1)(nonzero:pair g<>1)
  (classify:forall u:j=j,(pair u=1)+(pair u=pair g)).
Local Notation p := (ap proj g).
Local Notation trP := (transport F p).
Local Notation edge := (T.edge F j routes routes).
Local Notation run := (T.transfer F j b lab routes).
Local Definition projection (l:b=b)(i:F b)(fixes:transport F l i=i):
  ap proj (edge l i)=conj (ap proj (routes i)) l.
Proof.
  refine (T.project_edge F j routes routes l i @ _).
  exact (ap (fun k=>ap proj (routes i) @ l @ (ap proj (routes k))^) fixes).
Defined.
Local Definition fixed_odd (i:F b)(fixes:trP i=i):pair (edge p i)=pair g.
Proof.
  destruct (classify (edge p i)) as [even|yes]; [|exact yes].
  exfalso. apply nonzero, (inj _ _).
  refine (ap_pp proj g g @ conj_detect (ap proj (routes i)) (pair p) _).
  refine ((conj_pair _ _)^ @ ap pair (projection p i fixes)^ @ _).
  exact ((ap_pp proj _ _)^ @ ap (ap proj) even).
Defined.
Local Definition swapped_even (i k:F b)(ik:trP i=k)(ki:trP k=i):
  pair (edge p i @ edge p k)=1.
Proof.
  pose (again:=transport_pp F p p i @ ap trP ik @ ki).
  pose (rebase:=T.edge_concat F j routes routes routes p p i @ whiskerL _ (ap (edge p) ik)).
  apply (inj _ _).
  refine (ap_pp proj _ _ @ ap pair (ap (ap proj) rebase^ @ projection (pair p) i again) @ _).
  refine (conj_pair _ _ @ ap (conj _) _ @ conj_unit _).
  refine (ap pair (ap_pp proj g g)^ @ (ap_pp proj _ _)^ @ ap (ap proj) four).
Defined.
Definition square_of_restriction : pair (run p)=pair g.
Proof.
  pose (perm:=lab^-1 oE equiv_transport F p oE lab).
  assert (move:forall i:T.Three,trP(lab i)=lab(perm i)) by (intro i; exact (eisretr lab _)^).
  assert (start:trP(lab T.one)=lab T.one) by exact (ap trP lab_first @ pr2_path g @ lab_first^).
  destruct (two_cases perm (equiv_inj lab ((move _)^ @ start))) as [[a h]|[a h]].
  - refine (square_product comm _ _ @ whiskerR (fixed_odd _ start) _ @ whiskerL _ _ @ concat_p1 _).
    refine (square_product comm _ _ @ (fixed_odd _ (move _ @ ap lab a) @@ fixed_odd _ (move _ @ ap lab h)) @ four).
  - refine (square_product comm _ _ @ (fixed_odd _ start @@ swapped_even _ _ (move _ @ ap lab a) (move _ @ ap lab h)) @ concat_p1 _).
Defined.
End Restriction.
End TripleSheetRestriction.
