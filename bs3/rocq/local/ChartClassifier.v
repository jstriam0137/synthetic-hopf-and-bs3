From HoTT Require Import Basics Types Pointed HSet Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup ClassifyingSpace WhiteheadsPrinciple.
From HoTT.WildCat Require Import Core Equiv.
Require CharacterRealization.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module ChartClassifier.
Local Definition pi {X:pType}{Y:pType}(f:X->*Y):GroupHomomorphism (Pi1 X)(Pi1 Y):=fmap Pi1 f.
Local Definition comp {X Y Z:pType}(f:X->*Y)(g:Y->*Z)(x:Pi1 X):pi(g o* f) x=pi g(pi f x):=fmap_comp Pi1 f g x.
Local Definition onloops {X:pType}{Y:pType}(f:X->*Y):loops X->*loops Y:=fmap loops f.
Definition one_type_map `{Univalence}{X:pType}{Y:pType}(cx:IsConnected(Tr 0)X)(cy:IsConnected(Tr 0)Y)
 (tx:IsTrunc 1 X)(ty:IsTrunc 1 Y)(f:X->*Y)(e:IsEquiv(pi f)):IsEquiv f.
Proof.
 apply isequiv_is0connected_isequiv_loops.
 pose(rx:=CharacterRealization.CharacterRealization.raw_iso X tx). pose(ry:=CharacterRealization.CharacterRealization.raw_iso Y ty).
 pose(e0:=Build_Equiv _ _ (pi f) e). pose(c:=((Build_Equiv _ _ ry _))^-1 oE e0 oE (Build_Equiv _ _ rx _)).
 apply(isequiv_homotopic' c). intro x. exact(eissect ry (onloops f x)).
Defined.
Section Classifier.
Context `{Univalence}(X:pType)(cx:IsConnected(Tr 0)X){G:Group}(chart:GroupIsomorphism(Pi1 X)G).
Let embedding:=@grp_iso_g_pi1_bg _ G.
Let data:=CharacterRealization.CharacterRealization.realize X (pClassifyingSpace G) cx _
 (grp_homo_compose embedding chart).
Definition classify:X->*pClassifyingSpace G:=data.1.
Definition action x:pi classify x=embedding(chart x):=data.2 x.
Definition connected (tx:IsTrunc 1 (Tr 2 X)):IsConnMap (Tr 2) classify.
Proof.
 pose(X':=pTr 2 X). pose(B:=pClassifyingSpace G).
 pose(rec:=@Trunc_rec 2 X B _ classify).
 pose(k:=Build_pMap rec (point_eq classify):X'->*B).
 pose(t:=@ptr 2 X).
 assert(nat:forall x:Pi1 X,pi k(pi t x)=pi classify x).
 { intro x. refine ((comp t k x)^ @ _).
   change (fmap Pi1 (k o* t) x=fmap Pi1 classify x).
   refine (fmap2 Pi1 _ x). snapply Build_pHomotopy. 1: reflexivity.
   change (1=(1 @ point_eq classify) @ (point_eq classify)^). hott_simpl. }
 assert(eq:IsEquiv(pi k)).
 { snapply (cancelR_isequiv (pi t)).
   - exact (@isequiv_pi_connmap _ 1 _ _ t (fun y=>@isconnected_pred 1 _ (conn_map_to_O (O:=Tr 2) X y))).
   - apply (isequiv_homotopic' ((Build_Equiv _ _ embedding _) oE (Build_Equiv _ _ chart _))).
     intro x. exact ((nat x @ action x)^). }
 pose(ek:=one_type_map (X:=X')(Y:=B) (@isconnected_trunc X 0 2 cx) isconnected_classifyingspace tx _ k eq).
 exact(@conn_map_compose (Tr 2) _ _ _ t k (conn_map_to_O (O:=Tr 2) X) (@conn_map_isequiv (Tr 2) _ _ k ek)).
Defined.
Definition classes (tx:IsTrunc 1 (Tr 2 X))(Z:Type)(tz:IsTrunc 2 Z):
 (pClassifyingSpace G -> Z)<~>(X->Z):=
 @equiv_o_conn_map (Tr 2) _ _ _ classify (connected tx) (fun _=>Z)(fun _=>tz).
Definition components (tx:IsTrunc 1 (Tr 2 X))(Z:Type)(tz:IsTrunc 2 Z):
 Tr 0 (pClassifyingSpace G->Z)<~>Tr 0 (X->Z):=equiv_O_functor (Tr 0) (classes tx Z tz).
End Classifier.
Definition bmap {G K:Group} (h:GroupHomomorphism G K):pClassifyingSpace G->*pClassifyingSpace K:=fmap pClassifyingSpace h.
Definition bloop_pi `{Univalence}{G K:Group}(f:GroupHomomorphism G K)(x:G):
 pi(bmap f)(grp_iso_g_pi1_bg x)=grp_iso_g_pi1_bg(f x):=ap tr (bloop_natural G K f x).
Local Opaque classify.
Definition natural `{Univalence}{X:pType}{Y:pType}(cx:IsConnected(Tr 0)X)(cy:IsConnected(Tr 0)Y)
 {G K:Group}(ex:GroupIsomorphism (Pi1 X) G)(ey:GroupIsomorphism (Pi1 Y) K)(f:X->*Y)(g:GroupHomomorphism G K)
 (square:forall x:Pi1 X,ey(pi f x)=g(ex x)):
 classify Y cy ey o f == bmap g o classify X cx ex.
Proof.
 simple refine (@CharacterRealization.CharacterRealization.equal_maps _ X (pClassifyingSpace K) cx (@istrunc_ClassifyingSpace K) ((classify Y cy ey) o* f) ((bmap g) o* classify X cx ex) _).
 intro x. refine (comp f (classify Y cy ey) x @ action Y cy ey _ @ ap grp_iso_g_pi1_bg (square x) @ _).
 refine ((bloop_pi g (ex x))^ @ _).
 exact(ap (fun s=>pi (bmap g) s) (action X cx ex x)^ @ (comp (classify X cx ex)(bmap g)x)^).
Defined.
End ChartClassifier.
