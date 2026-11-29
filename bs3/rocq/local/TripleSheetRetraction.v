From HoTT Require Import Basics Types HSet Truncations HFiber Pointed.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import Z AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.Spaces Require Import Int Finite.Fin Finite.Finite.
Require Import TripleSheetTransfer TripleSheetRestriction RealizeLoopTransfer CyclicFourTransfer.
Require FrameFundamentalGroup.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module TripleSheetRetraction.
Module T := TripleSheetTransfer.TripleSheetTransfer.
Module R := TripleSheetRestriction.TripleSheetRestriction.
Module C := CyclicFourTransfer.CyclicFourTransfer.
Local Definition flip (i:T.Three):T.Three := match i with T.one=>T.three|T.two=>T.two|T.three=>T.one end.
Local Definition reverse : T.Three<~>T.Three.
Proof. apply (equiv_adjointify flip flip); intros []; reflexivity. Defined.
Section Cover.
Context `{Univalence} {B:Type}(F:B->Type)(b:B)(j0:F b).
Local Notation j := (b;j0).
Context (base_conn:IsConnected (Tr 0) B)(total_conn:IsConnected (Tr 0) (sig F))
  (base_trunc:IsTrunc 1 B)(setF:forall x,IsHSet (F x)).
Local Definition total_trunc : IsTrunc 1 (sig F) :=
  @istrunc_sigma _ F 1 base_trunc (fun x=>@istrunc_succ 0 _ (setF x)).
Local Notation G := (@LoopGroup [sig F,j] total_trunc).
Local Notation proj := (@pr1 B F).
Local Definition injective:forall u v:j=j,ap proj u=ap proj v->u=v :=
  isinj_embedding (ap proj) (@istruncmap_ap _ _ (-1) proj
    (fun x=>@istrunc_equiv_istrunc _ _ (hfiber_fibration x F) 0 (setF x)) j j).
Context (sheets:merely(F b<~>Fin 3))(size:merely(G<~>Fin 4))
  (h:GroupHomomorphism abgroup_Z G)(onto:forall g,merely(hfiber h g)).
Definition retraction : merely {r:B->sig F & r o proj==idmap}.
Proof.
  pose (fin:=Build_Finite (F b) 3 sheets).
  pose proof (FrameFundamentalGroup.finite_joint_choice fin (fun i:F b=>j=(b;i))
    (fun i=>@merely_path_is0connected _ (sig F) total_conn j (b;i))) as rr.
  simple refine (Trunc_rec _ rr). intro routes.
  simple refine (Trunc_rec _ sheets). intro e.
  pose (lab:=e^-1 oE fin_transpose_last_with 2 (e j0) oE T.positions oE reverse).
  assert (at_first:lab T.one=j0) by exact (ap e^-1 (fin_transpose_last_with_last 2 (e j0)) @ eissect e j0).
  pose (u:=T.transfer F j b lab routes).
  pose (mult:=T.transfer_concat F j (C.comm G h onto size) b lab routes).
  pose (res:=@Build_GroupHomomorphism G G (u o @ap _ _ proj j j)
    (fun p q=>ap u (ap_pp proj p q) @ mult (ap proj p) (ap proj q))).
  apply tr. refine (RealizeLoopTransfer.RealizeLoopTransfer.retract proj j total_conn base_conn
    total_trunc base_trunc u mult (C.odd_automorphism G h onto size res _)).
  exact (R.square_of_restriction F b j0 (C.comm G h onto size) lab at_first routes injective (h 1%int)
    (FourPointTranslation.FourPointTranslation.exponent G size _) (C.nontrivial_square G h onto size)
    (C.squares G h onto size)).
Defined.
End Cover.
End TripleSheetRetraction.
