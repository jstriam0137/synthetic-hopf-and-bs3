From HoTT Require Import Basics Types Pointed.
From HoTT.WildCat Require Import Core.
Require Import ProductDoubleLoops BasedDoubleAction DoubleActionLaws DoublePairLaws.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Definition based_change {A B:Type}(f g:A->B)(x:A)(y:B)(p:f x=y)(q:g x=y)
 (h:f==g)(b:h x=p@q^)(u:second_loops x):
 carry_second p(direct_action f x u)=carry_second q(direct_action g x u).
Proof.
 assert (k:@Build_pMap [A,x] [B,y] f p ==* @Build_pMap [A,x] [B,y] g q).
 { snapply Build_pHomotopy. 1:exact h. exact b. }
 refine (based_second_action f x p u @ _ @ (based_second_action g x q u)^).
 exact (fmap2 loops (fmap2 loops k) u).
Defined.
Section Difference.
Context {Z:Type}(z:Z).
Let Y:=(z=z).
Let e:=idpath z.
Definition difference (p:Y*Y):Y:=(fst p)^ @ snd p.
Let l:=fun p:Y=>(p,e).
Let r:=fun p:Y=>(e,p).
Local Definition right (v:second_loops e):direct_action (difference o r) e v=v:=
 based_change (difference o r) idmap e e 1 1 concat_1p idpath v @ direct_id e v.
Local Definition diag (u:second_loops e):direct_action difference (e,e) (pair_double e e u u)=1.
Proof.
 pose (d:=fun p:Y=>(p,p)).
 refine (ap (direct_action difference (e,e)) (pair_diag e u) @ (direct_composite d difference e u)^ @ _).
 exact (based_change (difference o d) (fun _=>e) e e 1 1 concat_Vp idpath u @ direct_const e e u).
Defined.
Local Definition separate (u v:second_loops e):direct_action difference (e,e) (pair_double e e u v)=
 direct_action (difference o l) e u @ v.
Proof.
 refine (ap (direct_action difference (e,e)) (pair_decompose e e u v) @ ap_pp _ _ _ @ _).
 exact (ap011 concat (direct_composite l difference e u)^ ((direct_composite r difference e v)^ @ right v)).
Defined.
Definition difference_value (u v:second_loops e):direct_action difference (e,e)(pair_double e e u v)=u^ @ v.
Proof.
 pose (zero:=(separate u u)^ @ diag u).
 pose (w:=direct_action (difference o l) e u).
 pose (inv:=(concat_pp_V w u)^ @ ap (fun p=>p @ u^) zero @ concat_1p u^).
 exact (separate u v @ ap (fun t=>t@v) inv).
Defined.
Definition difference_at {a b:Y}(p:a=e)(q:b=e)(u:second_loops a)(v:second_loops b):
 carry_second (ap difference (path_prod' p q)) (direct_action difference (a,b) (pair_double a b u v))
 = (carry_second p u)^ @ carry_second q v.
Proof.
 refine (carry_action difference (path_prod' p q) (pair_double a b u v) @ _).
 exact (ap (direct_action difference (e,e)) (carry_pair p q u v) @ difference_value _ _).
Defined.
End Difference.
