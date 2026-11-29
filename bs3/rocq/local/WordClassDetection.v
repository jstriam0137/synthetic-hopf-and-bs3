Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.Spaces Require Import Int.
Require Import ClassExtensionData ClassExtensionFacts ExtensionWords BasedDoubleAction CentralWordPaths CentralShifts.
Require ClassWordWitness DicyclicClassDetection SplitLiftResidues RelativeClassSection BinaryClassDetection BinaryLiftDefects.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module WordClassDetection.
Module Q:=DicyclicClassDetection.DicyclicClassDetection.
Module P:=Q.P.
Module S:=SplitLiftResidues.SplitLiftResidues.
Module R:=S.R.
Module O:=BinaryClassDetection.BinaryClassDetection.
Module T:=RelativeClassSection.RelativeClassSection.
Module J:=ClassWordWitness.ClassWordWitness.
Module E:=J.E.
Module L:=J.L.
Module W:=L.W.
Definition half {X:Type}{x:X}(u:second_loops x):=merely {v:second_loops x & v@v=u}.
Definition zero (G:Group)(Y:pType):Tr 0 (pClassifyingSpace G->Y):=tr(fun _=>point Y).
Local Definition carry_half {X:Type}{x y:X}(p:x=y)(a:second_loops x):half(carry_second p a)<->half a.
Proof. destruct p. split;exact idmap. Defined.
Definition sign_words (_:Unit):=W.square W.first.
Definition binary_words (_:Unit):=W.binary.
Definition axial_words (b:Bool):=if b then W.axial_conjugate else W.axial_fourth.
Definition doubles {G:Group}{a c:G}{e:extension_data G}(s:L.lifts e a c)(w:W.word):=
  merely{v:coeff e & L.has s w (v*v)}.
Local Definition section_type {G:Group}(e:extension_data G):=
  {h:GroupHomomorphism G (total e) & forall g,proj e(h g)=g}.
Section Solve.
Context `{Univalence}(G:Group)(a c:G){I:Type}(w:I->W.word)(Y:pType)(ty:IsTrunc 2 Y).
Let witness:=J.witness G a c w Y ty.
Definition from_halves
  (solve:forall (e:extension_data G)(s:L.lifts e a c),
    (forall k l:coeff e,vert e k=vert e l->k=l)->(forall i,doubles s(w i))->merely(section_type e))
  (z:Tr 0 (pClassifyingSpace G->Y))(d:I->second_loops(point Y))(hw:witness z d)
  (ev:forall i,half(d i)):z=zero G Y.
Proof.
  simple refine (Trunc_rec _ hw). intros [f [eq [s vals]]].
  pose (e:=E.bundle G Y ty f).
  assert (each:forall i,doubles s (w i)).
  { intro i. destruct (vals i) as [k [h p]].
    pose (at_f:=fst (carry_half (point_eq f) k) (transport half p^ (ev i))).
    refine (Trunc_functor (-1) _ at_f). intros [v vv]. exact (v;h @ ap (vert e) vv^). }
  simple refine (Trunc_rec _ (solve e s (J.F.injective G Y ty f) each)). intros sec.
  pose (n:=E.section_to_null G Y ty f sec).
  exact (eq^ @ ap tr (path_forall _ _ (fun x=>(n x)^ @ point_eq f))).
Defined.
End Solve.
Section Generators.
Context {A G:Group}(k:GroupHomomorphism A G)(cen:forall t a,k t*a=a*k t)
  (a b:A)(x y x0 y0:G)(p:weighted k a x x0)(q:weighted k b y y0).
Local Fixpoint weight (w:W.word):weighted k (W.value a b w) (W.value x y w) (W.value x0 y0 w).
Proof.
  destruct w as [| | |l r|l]. 1:exact p. 1:exact q. 1:exact (weight_id k idpath).
  - exact (weight_product k cen (weight l) (weight r)).
  - exact (Q.S.inverse_weight k cen (weight l)).
Defined.
End Generators.
Definition even_word (w:W.word):=forall (A:AbGroup)(x y:A),{u:A & u*u=W.value x y w}.
Local Definition section_value {G:Group}{a c:G}(e:extension_data G)(s:L.lifts e a c)
  (inj:forall k l:coeff e,vert e k=vert e l->k=l)(sec:section_type e)
  (w:W.word)(rel:W.value a c w=mon_unit)(ev:even_word w)(k:coeff e)(h:L.has s w k):{u:coeff e & u*u=k}.
Proof.
  pose (u:=S.compare e (L.first_lift s) (sec.1 a) (L.over_first s @ (sec.2 a)^)).
  pose (v:=S.compare e (L.second_lift s) (sec.1 c) (L.over_second s @ (sec.2 c)^)).
  pose (p:=weight (vert e) (is_central e) u.1 v.1 _ _ _ _ u.2 v.2 w).
  pose (base:=(W.natural sec.1 a c w)^ @ ap sec.1 rel @ grp_homo_unit sec.1).
  destruct (ev (coeff e) u.1 v.1) as [t t2]. exists t. apply inj.
  exact (ap (vert e) t2 @ (grp_unit_r _)^ @ ap (vert e _ *.) base^ @ p^ @ h).
Defined.
Section Null.
Context `{Univalence}(G:Group)(a c:G){I:Type}(w:I->W.word)(Y:pType)(ty:IsTrunc 2 Y).
Definition to_halves (rel:forall i,W.value a c(w i)=mon_unit)(even:forall i,even_word(w i))
  (z:Tr 0 (pClassifyingSpace G->Y))(d:I->second_loops(point Y))
  (hw:J.witness G a c w Y ty z d)(eq:z=zero G Y):forall i,half(d i).
Proof.
  intro i. simple refine (Trunc_rec _ hw). intros [f [fc [s vals]]].
  pose proof ((equiv_path_Tr (n:=-1) (pointed_fun f) (fun _=>point Y))^-1 (fc @ eq)) as h.
  simple refine (Trunc_rec _ h). intro nf.
  pose (n:=fun x=>apD10 nf bbase @ (apD10 nf x)^).
  pose (sec:=T.split G Y ty f n). destruct (vals i) as [k [val p]].
  refine (transport half p (snd (carry_half (point_eq f) k) (tr _))).
  exact (section_value (E.bundle G Y ty f) s (J.F.injective G Y ty f) sec (w i) (rel i) (even i) k val).
Defined.
End Null.
Local Definition sign_solver (e:extension_data R.sign_group)(s:L.lifts e false true)
  (inj:forall k l:coeff e,vert e k=vert e l->k=l)(ev:forall i,doubles s(sign_words i)):merely(section_type e).
Proof.
  refine (Trunc_functor (-1) _ (ev tt)). intros [v vv].
  pose (d:=S.defect e (L.first_lift s) (L.over_first s)).
  exact (S.split_if_even e _ (L.over_first s) v (inj _ _ (vv^ @ d.2^))).
Defined.
Local Definition binary_solver (e:extension_data BinaryOctahedral.BinaryOctahedral.group)(s:L.lifts e BinaryOctahedral.BinaryOctahedral.a BinaryOctahedral.BinaryOctahedral.c)
  (inj:forall k l:coeff e,vert e k=vert e l->k=l)(ev:forall i,doubles s(binary_words i)):merely(section_type e).
Proof.
  refine (Trunc_functor (-1) _ (ev tt)). intros [v vv].
  pose (p:=BinaryLiftDefects.BinaryLiftDefects.ker_e (proj e) _ _ (L.over_first s) (L.over_second s)).
  pose (d:=fiber_at_unit e _ p).
  exact (O.split_if_half e _ _ (L.over_first s) (L.over_second s) v (inj _ _ (vv^ @ d.2^))).
Defined.
Local Definition axial_solver `{Funext}(e:extension_data BinaryOctahedral.BinaryOctahedral.q16)(s:L.lifts e P.axial P.edge_q)
  (inj:forall k l:coeff e,vert e k=vert e l->k=l)(ev:forall i,doubles s(axial_words i)):merely(section_type e).
Proof.
  simple refine (Trunc_rec _ (ev true)). intros [u uu]. refine (Trunc_functor (-1) _ (ev false)). intros [v vv].
  pose (re:=Q.rev_defect e _ _ (L.over_first s) (L.over_second s)).
  pose (de:=Q.half_defect e _ _ (L.over_first s) (L.over_second s)).
  pose (p:=ap (fun t=>((L.second_lift s)*(L.second_lift s))*inv t) (S.power4 (L.first_lift s))^).
  exact (Q.split_if_even e _ _ (L.over_first s) (L.over_second s) u v
    (inj _ _ (uu^ @ re.2^)) (inj _ _ (vv^ @ p @ de.2^))).
Defined.
Definition sign_rel (_:Unit): W.value (G:=R.sign_group) false true (W.square W.first)=mon_unit:=idpath.
Definition binary_rel (_:Unit):W.value (G:=BinaryOctahedral.BinaryOctahedral.group) BinaryOctahedral.BinaryOctahedral.a BinaryOctahedral.BinaryOctahedral.c W.binary=mon_unit:=idpath.
Definition axial_rel (b:Bool):W.value P.axial P.edge_q (axial_words b)=mon_unit.
Proof. destruct b;apply path_sigma_hprop;reflexivity. Defined.
Local Definition sign_even_word (_:Unit):even_word (W.square W.first):=fun A x y=>(x;idpath).
Local Definition power_inverse {G:Group}(x y:G):(x*x)*inv(grp_pow y 4%int)=(x*x)*inv ((y*y)*(y*y)):=
  ap (fun a=>(x*x)*inv a) (S.power4 y).
Local Definition binary_even_word (_:Unit):even_word W.binary.
Proof. intros A x y. exists ((x*y)*inv(x*x)). exact (S.halfcoeff x (x*y) @ power_inverse (x*y) x). Defined.
Local Definition axial_even_word (b:Bool):even_word (axial_words b).
Proof. intros A x y. destruct b.
  - exact (x;(S.revcoeff x y)^).
  - exact (y*inv(x*x);S.halfcoeff x y @ power_inverse y x).
Defined.
Section Results.
Context `{Univalence}(Y:pType)(ty:IsTrunc 2 Y).
Definition sign_null:=from_halves R.sign_group false true sign_words Y ty sign_solver.
Definition binary_null:=from_halves BinaryOctahedral.BinaryOctahedral.group BinaryOctahedral.BinaryOctahedral.a BinaryOctahedral.BinaryOctahedral.c binary_words Y ty binary_solver.
Definition axial_null:=from_halves BinaryOctahedral.BinaryOctahedral.q16 P.axial P.edge_q axial_words Y ty axial_solver.
Definition sign_even:=to_halves R.sign_group false true sign_words Y ty sign_rel sign_even_word.
Definition binary_even:=to_halves BinaryOctahedral.BinaryOctahedral.group BinaryOctahedral.BinaryOctahedral.a BinaryOctahedral.BinaryOctahedral.c binary_words Y ty binary_rel binary_even_word.
Definition axial_even:=to_halves BinaryOctahedral.BinaryOctahedral.q16 P.axial P.edge_q axial_words Y ty axial_rel axial_even_word.
End Results.
End WordClassDetection.
