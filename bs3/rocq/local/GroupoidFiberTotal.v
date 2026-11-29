From HoTT Require Import Basics Types HSet Pointed Truncations.
Local Open Scope path_scope.
Module GroupoidFiberTotal.
Section Total.
Context `{Univalence}{B:Type}(F:B->Type)(t:IsTrunc 1 B)(u:forall b,IsTrunc 1 (Tr 2 (F b))).
Let T:={b:B & Tr 2(F b)}.
Local Definition tT:IsTrunc 1 T:=@istrunc_sigma B _ 1 t u.
Local Definition f:sig F->T:=functor_sigma idmap (fun b=>@tr 2 (F b)).
Local Definition conn:IsConnMap (Tr 2) f:=
 @conn_map_functor_sigma (Tr 2) _ _ _ _ idmap (fun b=>@tr 2 (F b)) (fun b=>conn_map_to_O (O:=Tr 2) (F b))
 (@conn_map_isequiv (Tr 2) _ _ idmap _).
Definition total_one:IsTrunc 1 (Tr 2 (sig F)):=
 @istrunc_equiv_istrunc _ _ (Build_Equiv _ _ _ (@isequiv_O_rec_conn_map (Tr 2) _ _ (@istrunc_succ 1 _ tT) f conn))^-1 1 tT.
End Total.
Section Marks.
Context `{Univalence}{B:Type}(F:B->Type)(c:IsTrunc 1 B)(small:forall b,IsTrunc 1 (Tr 2(F b)))
 (M:B->Type)(m:forall b,IsHSet(M b)).
Definition swap:{x:sig M & F x.1}<~>{y:sig F & M y.1}.
Proof. snapply equiv_adjointify.
 - intros [[b v] w]. exact((b;w);v).
 - intros [[b w] v]. exact((b;v);w).
 - intros [[b w] v]. reflexivity.
 - intros [[b v] w]. reflexivity.
Defined.
Definition marked_one:IsTrunc 1 (Tr 2 {w:sig F & M w.1}):=
 @istrunc_equiv_istrunc _ _ (equiv_O_functor (Tr 2) swap) 1
 (total_one (fun x:sig M=>F x.1) (@istrunc_sigma B M 1 c (fun b=>@istrunc_succ 0 _ (m b))) (fun x=>small x.1)).
End Marks.
End GroupoidFiberTotal.
