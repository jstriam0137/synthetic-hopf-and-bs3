From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import HomotopyGroup EMSpace.
From HoTT.WildCat Require Import Core.
Require Import OrbitCohomology.
Require CharacterRealization LoopCharacterProduct MatchingCocycles.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module CharacterPushout.
Definition pi {X Y:pType}(f:X->*Y):GroupHomomorphism (Pi1 X)(Pi1 Y):=fmap Pi1 f.
Definition pi_comp {X Y Z:pType}(f:X->*Y)(g:Y->*Z)(x:Pi1 X):pi(g o* f)x=pi g(pi f x):=
 fmap_comp Pi1 f g x.
Definition pi_homotopy {X Y:pType}{f g:X->*Y}(h:f==*g)(x:Pi1 X):pi f x=pi g x:=fmap2 Pi1 h x.
Definition leg `{Univalence}{C:pType}{P:pType}{Z:pType}(connC:IsConnected(Tr 0)C)(ty:IsTrunc 1 Z)(w:C->*P)(k h:P->*Z)
 (e:forall x:Pi1 C,pi k (pi w x)=pi h(pi w x)):(k o* w)==(h o* w).
Proof. apply(CharacterRealization.CharacterRealization.equal_maps connC ty). intro x.
 exact(pi_comp w k x @ e x @ (pi_comp w h x)^). Defined.
Definition compare `{Univalence}{J U V:Type}(u:J->U)(v:J->V)(j:J)(cj:IsConnected(Tr 0)J)
 (Z:pType)(t:IsTrunc 1 (loops Z))(k h:Pushout u v->loops Z)(a:k o pushl==h o pushl)(b:k o pushr==h o pushr):
 merely(k==h).
Proof.
 pose(eqv:=fun j:J=>ap idmap (pglue' u v j)).
 assert(unc:forall g:J->loops(loops Z),merely{f:V->loops(loops Z) & forall x,f(v x)=g x}).
 { intro g. apply tr. exists(fun _=>g j). intro x. refine (Trunc_rec (ap g) (@merely_path_is0connected _ J cj j x)). }
 pose proof(MatchingCocycles.MatchingCocycles.comparison u v pushl pushr eqv Z k h a b unc) as e.
 strip_truncations. apply tr. intro x. exact(apD10 e x @ ap h (pushout_rec_unrec u v _ idmap x)).
Defined.
Section Diagram.
Context {J U V L T:Type}(u:J->U)(v:J->V)(j:J).
Let E:=Pushout u v. Let base:=pushl' u v (u j).
Definition iu:[U,u j]->*[E,base]:=Build_pMap pushl 1.
Definition iv:[V,v j]->*[E,base]:=Build_pMap pushr (pglue j)^.
Definition ju:[J,j]->*[U,u j]:=Build_pMap u 1.
Definition jv:[J,j]->*[V,v j]:=Build_pMap v 1.
Local Definition square:iu o* ju==*iv o* jv.
Proof. snapply Build_pHomotopy. 1: exact pglue. cbn. hott_simpl. Defined.
Context (l:E->L)(r:E->T).
Definition lp:[E,base]->*[L,l base]:=Build_pMap l 1.
Definition rp:[E,base]->*[T,r base]:=Build_pMap r 1.
Definition character_lifting:=
 forall (B:AbGroup)(a:GroupHomomorphism (Pi1 [U,u j]) B)(b:GroupHomomorphism (Pi1 [V,v j]) B),
 (forall q:Pi1 [J,j],a(pi ju q)=b(pi jv q))->
 merely {p:GroupHomomorphism (Pi1 [L,l base]) B * GroupHomomorphism (Pi1 [T,r base]) B &
 prod (forall x:Pi1 [U,u j],a x=fst p(pi lp(pi iu x))*snd p(pi rp(pi iu x)))
 (forall x:Pi1 [V,v j],b x=fst p(pi lp(pi iv x))*snd p(pi rp(pi iv x)))}.
Section Topology.
Context `{Univalence}(cj:IsConnected(Tr 0)J)(cu:IsConnected(Tr 0)U)(cv:IsConnected(Tr 0)V)
 (cl:IsConnected(Tr 0)L)(ct:IsConnected(Tr 0)T)(algebra:character_lifting).
Definition splitting (Z:pType)(conn:IsConnected(Tr 0)(loops Z))(ty:IsTrunc 1 (loops Z))(k:E->loops Z):
 merely {s:L->loops Z & {g:T->loops Z & forall e,k e=(s(l e))^ @ g(r e)}}.
Proof.
 pose proof(@merely_path_is0connected _ (loops Z) conn (k base) (point(loops Z))) as p. strip_truncations.
 pose(kp:=Build_pMap k p:[E,base]->*loops Z).
 pose(B:=Build_AbGroup (Pi1(loops Z)) (commutative_pi 0 Z)).
 pose(a:=grp_homo_compose (pi kp)(pi iu)).
 pose(b:=grp_homo_compose (pi kp)(pi iv)).
 assert(compat:forall q:Pi1 [J,j],a(pi ju q)=b(pi jv q)).
 { intro x. apply(ap (fun t:Pi1 [E,base]=>pi kp t)). exact((pi_comp ju iu x)^ @ pi_homotopy square x @ pi_comp jv iv x). }
 pose proof(algebra B a b compat) as h. strip_truncations. destruct h as [[s g] [ax dg]].
 destruct (CharacterRealization.CharacterRealization.realize [L,l base](loops Z) cl ty s) as [sf hs].
 destruct (CharacterRealization.CharacterRealization.realize [T,r base](loops Z) ct ty g) as [gf hg].
 pose(target:=LoopCharacterProduct.LoopCharacterProduct.pair (sf o* lp)(gf o* rp)).
 assert(calc:forall e:Pi1 [E,base],s(pi lp e)*g(pi rp e)=pi target e).
 { intro e. refine ((ap011 sg_op (hs _) (hg _))^ @ _).
   refine ((ap011 sg_op (pi_comp lp sf e)(pi_comp rp gf e))^ @ _).
   exact((LoopCharacterProduct.LoopCharacterProduct.on_pi _ _ e)^). }
 pose proof(compare u v j cj Z ty k target
 (leg (C:=[U,u j]) cu ty iu kp target (fun x=>ax x @ calc (pi iu x)))
 (leg (C:=[V,v j]) cv ty iv kp target (fun x=>dg x @ calc (pi iv x)))) as f. strip_truncations.
 apply tr. exists(fun x=>(sf x)^),gf. intro e. exact(f e @ whiskerR (inv_V (sf(l e)))^ _).
Defined.
Definition second (A:AbGroup):loop_restrictions_surject l r K(A,2).
Proof. intros z k. exact(splitting [K(A,2),z] (@isconnected_paths _ 0 _ (isconnected_em (G:=A) 1) z z)
 (@istrunc_paths _ 1 (istrunc_em (G:=A)(n:=2)) z z) k). Defined.
End Topology.
End Diagram.
End CharacterPushout.
