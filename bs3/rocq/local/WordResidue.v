From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace EMSpace.
Require Import ClassWordWitness ClassWordDifference BasedDoubleAction.
Require CohomologyClassGroup RelatorCoordinates ClassExtension.
Local Open Scope mc_mult_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module WordResidue.
Module J:=ClassWordWitness.ClassWordWitness.
Module W:=J.W.
Module S:=ClassWordDifference.ClassWordDifference.
Module C:=CohomologyClassGroup.CohomologyClassGroup.
Module R:=RelatorCoordinates.RelatorCoordinates.
Section Records.
Context `{Univalence}(G:Group)(a c:G){I:Type}(words:I->W.word)
 (rel:forall i,W.value a c (words i)=mon_unit)(A:AbGroup).
Let Z:=K(A,3).
Let Y:=loops Z.
Let b:=point Y.
Let ty:IsTrunc 2 Y:=@istrunc_paths _ 2 (istrunc_em (G:=A)(n:=3)) _ _.
Context (cy:IsConnected (Tr 1) Y).
Let BG:=pClassifyingSpace G.
Let H2:=C.second BG A.
Context (D:Group)(encode:D->I->second_loops b)(decode:(I->second_loops b)->D)
 (recover:forall t i,encode(decode t)i=t i)
 (diff:forall d e i,(encode e i)^ @ encode d i=encode(@sg_op D _ d (inv e))i).
Definition witness (x:H2)(d:D):=J.witness G a c words Y ty x (encode d).
Local Definition any (x:H2):merely {d:D & witness x d}.
Proof.
 refine (Trunc_functor (-1) _ (J.exists_values G a c words Y ty rel cy x)).
 intros [t ht]. exists (decode t).
 exact (transport (J.witness G a c words Y ty x) (path_forall _ _ (recover t))^ ht).
Defined.
Local Definition swap (x y:H2):S.subtract G Z y x=@sg_op H2 _ x (inv y).
Proof.
 refine (_ @ abgroup_commutative H2 (inv y) x).
 revert x y. simple refine (Trunc_ind _ _). intro f. simple refine (Trunc_ind _ _). intro g. reflexivity.
Defined.
Definition close (x y:H2)(d e:D)(u:witness x d)(v:witness y e):witness (@sg_op H2 _ x (inv y)) (@sg_op D _ d (inv e)).
Proof.
 pose (h:=S.subtract_witness G a c words rel Z ty cy y x (encode e)(encode d) v u).
 exact (transport (fun k=>J.witness G a c words Y ty (@sg_op H2 _ x (inv y)) k)
  (path_forall _ _ (diff d e))
  (transport (fun t=>J.witness G a c words Y ty t _) (swap x y) h)).
Defined.
Definition residue (detect:forall x d,witness x d->R.even d->x=mon_unit):R.residue H2 D:=
 @R.Build_residue H2 D witness any (fun x y d e u v=>tr(close x y d e u v)) detect.
End Records.
Section Unique.
Context `{Funext}{G D:Group}(r:R.residue G D)(hp:forall g d,IsHProp(R.witness r g d)).
Definition choose (d:D)(inh:merely {g:G & R.witness r g d}):{g:G & R.witness r g d}.
Proof.
 simple refine (@Trunc_rec (-1) _ _ _ _ inh).
 - apply hprop_allpath. intros [g p][h q]. apply path_sigma_hprop. exact (R.equal_value r p q).
 - exact idmap.
Defined.
End Unique.
End WordResidue.
