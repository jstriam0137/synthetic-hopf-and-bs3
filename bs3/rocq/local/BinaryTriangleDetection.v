From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Spaces.Finite Require Import Fin.
From HoTT.Spaces.List Require Import Core.
Require TriangleRewriting RotationTorsors BinaryOctahedral.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module BinaryTriangleDetection.
Module R:=RotationTorsors.RotationTorsors.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Definition central_element:=BinaryOctahedral.BinaryOctahedral.elt 0 0 4.
Definition homs_on_generators {G:Group}(f g:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group G)
 (a:f BinaryOctahedral.BinaryOctahedral.a=g BinaryOctahedral.BinaryOctahedral.a)(c:f BinaryOctahedral.BinaryOctahedral.c=g BinaryOctahedral.BinaryOctahedral.c)(x:BinaryOctahedral.BinaryOctahedral.form):f x=g x.
Proof.
 assert (words:forall w b, f b=g b -> f (TriangleRewriting.walk b w)=g (TriangleRewriting.walk b w)).
 { intro w. induction w as [|s w IH];intros b e.
   - exact e.
   - apply IH. rewrite !grp_homo_op,e. destruct s; [rewrite a|rewrite c]; reflexivity. }
 rewrite <- (TriangleRewriting.represents x). apply words. exact (grp_homo_unit f @ (grp_homo_unit g)^).
Defined.
Local Definition test (x:BinaryOctahedral.BinaryOctahedral.form):Bool:=if BinaryOctahedral.BinaryOctahedral.eqb (R.quotient x) R.identity then
 orb (BinaryOctahedral.BinaryOctahedral.eqb x BinaryOctahedral.BinaryOctahedral.identity) (BinaryOctahedral.BinaryOctahedral.eqb x central_element) else true.
Local Lemma table:BinaryOctahedral.BinaryOctahedral.all_forms test=true. Proof. reflexivity. Qed.
Definition kernel (x:BinaryOctahedral.BinaryOctahedral.form)(e:R.quotient x=R.identity):sum (x=BinaryOctahedral.BinaryOctahedral.identity) (x=central_element).
Proof. pose proof (BinaryOctahedral.BinaryOctahedral.all_forms_sound test table x) as h. unfold test in h.
 unfold BinaryOctahedral.BinaryOctahedral.eqb at 1 in h. destruct (dec (R.quotient x=R.identity)) as [_|f];[|contradiction (f e)].
 unfold BinaryOctahedral.BinaryOctahedral.eqb in h. destruct (dec (x=BinaryOctahedral.BinaryOctahedral.identity)) as [p|p];[left;exact p|].
 destruct (dec (x=central_element)) as [v|v]; [right;exact v|discriminate h].
Defined.
End BinaryTriangleDetection.
