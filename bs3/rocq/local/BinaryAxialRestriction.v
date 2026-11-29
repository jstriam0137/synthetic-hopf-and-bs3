Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace ClassifyingSpace.
From HoTT.WildCat Require Import Core.
Require ConcreteWordResidues SignClassWords UniversalCyclicParameters.
Local Open Scope mc_mult_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module BinaryAxialRestriction.
Module N:=ConcreteWordResidues.ConcreteWordResidues.
Module V:=SignClassWords.SignClassWords.
Module U:=UniversalCyclicParameters.UniversalCyclicParameters.
Module R:=N.R.
Module C:=N.C.
Local Notation bmap:=(fmap pClassifyingSpace).
Local Opaque BinaryOctahedral.BinaryOctahedral.q16 BinaryOctahedral.BinaryOctahedral.multiply BinaryOctahedral.BinaryOctahedral.inverse BinaryOctahedral.BinaryOctahedral.group.
Definition reindex {G D:Type}(P:G->D->Type){x y:G}{a b:D}(p:x=y)(q:a=b)(w:P x a):P y b.
Proof. destruct p,q. exact w. Defined.
Definition reorder (X:AbGroup)(f t z:X)(p:f=t):@sg_op X _ f (inv z)=@sg_op X _ (inv z) t :=
 ap (fun u=>@sg_op X _ u (inv z)) p @ abgroup_commutative X t (inv z).
Section Cohomology.
Context `{Univalence}(A:AbGroup).
Let Z:=K(A,3).
Let Y:=loops Z.
Let sign:Group@{Set}:=V.R.sign_group.
Let ty:IsTrunc 2 Y:=N.ty A.
Let cy:IsConnected (Tr 1) Y:=N.cy A.
Let K:AbGroup:=ClassExtension.ClassExtension.coefficient_group sign Y ty (fun _=>point Y).
Let BG:=fun g:Group@{Set}=>pClassifyingSpace g.
Let cohom (g:Group@{Set}):AbGroup:=Build_AbGroup (C.group (BG g) Z) (C.commutes (BG g) A).
Let L:=cohom sign.
Let T:=cohom BinaryOctahedral.BinaryOctahedral.group.
Let X:=cohom BinaryOctahedral.BinaryOctahedral.q16.
Let l:R.residue L K:=N.cyclic A.
Let t:R.residue T K:=N.binary A.
Let u:R.residue X (grp_prod K K):=N.axial A.
Let parity:GroupHomomorphism L T:=C.pull (bmap V.C.global_character) Z.
Let axis:GroupHomomorphism L X:=C.pull (bmap V.R.axial_character) Z.
Let frame:GroupHomomorphism T X:=C.pull (bmap (subgroup_incl BinaryOctahedral.BinaryOctahedral.q16)) Z.
Let both:GroupHomomorphism L X:=C.pull (bmap V.D.X.global) Z.
Definition restriction (p:L*T):X:=@sg_op X _ (inv(axis(fst p))) (frame(snd p)).
Local Definition composed (g:L):frame(parity g)=both g.
Proof.
 revert g. simple refine (Trunc_ind _ _). intro f. apply (ap tr),path_forall. intro x.
 apply (ap f). exact ((fmap_comp pClassifyingSpace (subgroup_incl BinaryOctahedral.BinaryOctahedral.q16) V.C.global_character x)^).
Defined.
Local Unset Universe Minimization ToSet.
Let wl:=@R.witness L K l.
Let wt:=@R.witness T K t.
Let wu:=@R.witness X (grp_prod K K) u.
Local Definition certificates (v:K):merely {g:L & prod (wl g v)
 (prod (wt (parity g) (inv v)) (prod (wu (axis g) (@mon_unit K _,v)) (wu (both g)(v,inv v))))}.
Proof.
 refine (Trunc_functor (-1) _ (U.classes Y ty v)). intros [f [s [p [k [sq eqv]]]]].
 destruct eqv. exists (tr (pointed_fun f)).
 split.
 { apply tr. exists f. split. 1:reflexivity.
   simple refine (exist _ _ _).
   - simple refine (@V.L.Build_lifts _ _ _ _ _ _ _ _).
     + exact s.
     + exact mon_unit.
     + exact p.
     + lazymatch goal with |- ?q _=true => exact (grp_homo_unit q) end.
   - intro z. exact (k;(sq,idpath)). }
 Local Ltac reread m:=
   let g:=fresh "g" in let pc:=fresh "pc" in let h:=fresh "h" in let j:=fresh "j" in
   let a:=fresh "a" in let c:=fresh "c" in let pa:=fresh "pa" in let pc2:=fresh "pc2" in
   let d:=fresh "d" in let hd:=fresh "hd" in let pd:=fresh "pd" in
   simple refine (Trunc_rec _ m); intros [g [pc [[a c pa pc2] h]]]; apply tr; exists g; split;
   [exact pc | simple refine (exist _ _ _);
    [ simple refine (@V.L.Build_lifts _ _ _ _ _ _ _ _); [exact a|exact c|exact pa|exact pc2]
    | intro j; destruct (h j) as [d [hd pd]]; exact (d;(hd,pd)) ] ].
 split. 1:reread (V.global Y ty cy f s p k sq).
 split. 1:reread (V.axial Y ty cy f s p k sq).
 reread (V.parity Y ty cy f s p k sq).
Defined.
Local Definition selection (v:K):{g:L & wl g v}.
Proof.
 apply (N.S.choose l (fun _ _=>_) v).
 exact (Trunc_functor (-1) (fun s=>(s.1;fst s.2)) (certificates v)).
Defined.
Definition alpha (v:K):L:=(selection v).1.
Definition beta (v:K):T:=parity(alpha v).
Local Definition alpha_value (v:K):wl (alpha v) v:=(selection v).2.
Local Definition remaining (v:K):prod (wt (beta v)(inv v))
 (prod (wu (axis(alpha v)) (@mon_unit K _,v)) (wu (both(alpha v))(v,inv v))).
Proof.
 simple refine (Trunc_rec _ (certificates v)). intros [g [sg m]].
 exact (transport (fun z:L=>prod (wt (parity z)(inv v))
  (prod (wu (axis z)(@mon_unit K _,v)) (wu (both z)(v,inv v))))
  (R.equal_value l sg (selection v).2) m).
Defined.
Local Definition beta_value (v:K):wt (beta v)(inv v):=fst(remaining v).
Local Opaque alpha selection C.group axis frame both parity.
Local Definition restriction_value (s v:K):wu (restriction (alpha s,beta v)) (R.mixed K (s,v)).
Proof.
 pose (g:=snd(snd(remaining v))). pose (h:=fst(snd(remaining s))).
 simple refine (Trunc_rec _ (@R.difference X (grp_prod K K) u _ _ _ _ g h)). intro m.
 refine (reindex wu _ _ m).
 - exact (reorder X (both(alpha v)) (frame(beta v)) (axis(alpha s)) (composed (alpha v))^).
 - apply path_prod'.
   + exact (concat_p1 v).
   + exact (eckmann_hilton v^ s^).
Defined.
Local Transparent C.group.
Local Definition axial_zero (d:grp_prod K K)(m:wu (@mon_unit X _) d):R.even d.
Proof.
 destruct d as [d1 d2].
 pose (h:=N.D.axial_even Y ty _ (N.double A (d1,d2)) m idpath).
 pose proof(h true) as hx. pose proof(h false) as hy. strip_truncations.
 destruct hx as [x p],hy as [y q]. apply tr. exists (x,y). exact (path_prod' p q).
Defined.
Local Opaque alpha beta restriction.
Definition equivalence:IsEquiv restriction.
Proof.
 refine (R.axial_equivalence K L T X l t u alpha beta restriction _ _ _ _).
 - exact alpha_value.
 - exact beta_value.
 - exact restriction_value.
 - exact axial_zero.
Defined.
End Cohomology.
End BinaryAxialRestriction.
