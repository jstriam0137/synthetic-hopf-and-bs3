From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import WindingPushout CoverLoopFunctor.
Require CharacterPushout.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module SmallPointedCoordinates.
Local Notation pm:=WindingPushout.group_action_on_paths.
Local Notation pi:=CharacterPushout.CharacterPushout.pi.
Definition model (X:pType)(s:IsSmall@{Set _} X):pType@{Set}:=
  [@smalltype _ s,(@equiv_smalltype _ s)^-1 (point X)].
Definition compare (X:pType)(s:IsSmall@{Set _} X):model X s<~>*X:=
  Build_pEquiv' (@equiv_smalltype _ s) (eisretr (@equiv_smalltype _ s) _).
Definition down `{Funext} (X:pType)(s:IsSmall@{Set _} X):GroupIsomorphism (Pi1 X) (Pi1@{Set} (model X s)):=
  Build_GroupIsomorphism _ _ (pm (@equiv_smalltype _ s)^-1 (point X))
    (pi_equiv_on_classes (@equiv_smalltype _ s)^-1%equiv (point X)).
Definition read `{Funext} (X:pType)(s:IsSmall@{Set _} X){G:Group@{Set}}
  (e:GroupIsomorphism (Pi1 X) G):GroupIsomorphism (Pi1@{Set} (model X s)) G:=
  grp_iso_compose e (grp_iso_inverse (down X s)).

Section Map.
Context {X Y:Type}(f:X->Y)(x:X)(sx:IsSmall@{Set _} X)(sy:IsSmall@{Set _} Y).
Let A:=[X,x]. Let B:=[Y,f x].
Let ex:=@equiv_smalltype _ sx. Let ey:=@equiv_smalltype _ sy.
Definition small_map:model A sx->*model B sy:=
  Build_pMap (ey^-1 o (f o ex)) (ap (ey^-1 o f) (eisretr ex x)).
Definition on_points (j:model A sx):ey(small_map j)=f(ex j):=eisretr ey _.

Local Definition move_path {M N:Type}(a b:M->N)(h:a==b){j k:M}(p:j=k):
  (h j)^ @ (ap a p @ h k)=ap b p.
Proof. destruct p. exact (whiskerL _ (concat_1p _) @ concat_Vp _). Defined.

Definition down_square `{Funext}(g:Pi1 A):
  pi small_map (down A sx g)=down B sy (pm f x g).
Proof.
  revert g. simple refine (Trunc_ind _ _). intro p.
  change (@tr 0 _ ((point_eq small_map)^ @ (ap small_map (ap ex^-1 p) @ point_eq small_map)) =
          tr (ap ey^-1 (ap f p))). apply ap.
  let h:=constr:(fun a:X=>ap (ey^-1 o f) (eisretr ex a)) in
  exact (whiskerL _ (whiskerR (ap_compose ex^-1 small_map p)^ _) @
    move_path (small_map o ex^-1) (ey^-1 o f) h p @ ap_compose f ey^-1 p).
Defined.

Definition square `{Funext}{G K:Group@{Set}}(ax:GroupIsomorphism (Pi1 A) G)
  (ay:GroupIsomorphism (Pi1 B) K)(h:GroupHomomorphism G K)
  (given:forall g,ay(pm f x g)=h(ax g))(q:Pi1@{Set}(model A sx)):
  read B sy ay (pi small_map q)=h(read A sx ax q).
Proof.
  pose (g:=grp_iso_inverse (down A sx) q).
  refine (ap (fun k=>read B sy ay (pi small_map k)) (eisretr (down A sx) q)^ @ _).
  exact (ap (read B sy ay) (down_square g) @ ap ay (eissect (down B sy) (pm f x g)) @ given g).
Defined.
End Map.
End SmallPointedCoordinates.
