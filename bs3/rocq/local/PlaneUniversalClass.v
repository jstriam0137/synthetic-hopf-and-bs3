From HoTT Require Import Basics Types HSet Truncations HFiber Pointed.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import Z AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace HomotopyGroup PinSn.
From HoTT.Spaces Require Import Int.
Require Import ProjectivePlane HopfSpinLift CyclicFrameSwitch.
Require PlaneSecondCohomology PlanePinch UniversalDoubleClass.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module PlaneUniversalClass.
Module P := PlaneSecondCohomology.PlaneSecondCohomology.
Module I := PlanePinch.PlanePinch.
Module U := UniversalDoubleClass.UniversalDoubleClass.
Local Definition bit (b:Bool):Int := if b then 1%int else 0%int.
Local Definition rep (k:Int)(b:Bool):Int := if b then (k+k).+1%int else (k+k)%int.
Local Definition divide (n:Int):{k:Int & {b:Bool & n=rep k b}}.
Proof.
  induction n as [|n IH|n IH] using Int_ind.
  - exact (0%int;(false;idpath)).
  - destruct IH as [k [[] a]].
    + exists k.+1%int,false. unfold rep in *. rewrite int_add_succ_l,int_add_succ_r. exact (ap int_succ a).
    + exists k,true. exact (ap int_succ a).
  - destruct IH as [k [[] a]].
    + exists k,false. exact (ap int_pred a @ int_succ_pred _).
    + exists k.-1%int,true. unfold rep in *. rewrite int_add_pred_l,int_add_pred_r,int_pred_succ. apply (ap int_pred a).
Defined.
Local Definition repr (n:Int):{k:Int & {b:Bool & n=(k+k+bit b)%int}}.
Proof.
  destruct (divide n) as [k [[] a]].
  - exists k,true. unfold bit. exact (a @ (ap int_succ (int_add_0_r _) )^ @ (int_add_succ_r _ 0%int)^).
  - exists k,false. exact (a @ (int_add_0_r _)^).
Defined.
Section Universal.
Context `{Univalence}.
Local Notation Z2 := spin_coeff.
Local Notation z := (point spin_coeff).
Local Definition raw_pi (X:pType)(one:IsTrunc 1 X):GroupIsomorphism (@LoopGroup X one) (Pi1 X).
Proof. snapply Build_GroupIsomorphism'. 1: exact (@equiv_tr 0 (loops X) (@istrunc_paths X 0 one _ _)).
  intros x y. reflexivity. Defined.
Local Definition L:=loops spin_coeff.
Local Definition oneL:IsTrunc 1 L:=@istrunc_paths spin_coeff 1 _ _ _.
Local Definition integers:GroupIsomorphism abgroup_Z (@LoopGroup L oneL) :=
  grp_iso_compose (grp_iso_inverse (raw_pi L oneL))
    (grp_iso_compose (groupiso_pi_functor 0 CyclicFrameSwitch.axial_circle_coordinates) (grp_iso_inverse pi1_circle)).
Section TwoValues.
Context (Z:Type)(v:Z)(cc:IsConnected (Tr 1) Z)
  (ii:Int<~>(idpath v=idpath v))(add:forall i j,ii (i+j)%int=ii i @ ii j).
Local Notation cs := (Tr 0 {u:Z & P.F Z u}).
Local Definition corr:cs<~>Tr 0 (P.F Z v) :=
  (Build_Equiv _ _ (Trunc_functor 0 (P.include Z v))
    (@O_inverts_conn_map (Tr 0) _ _ (P.include Z v) (P.inclusion_connected Z v cc)))^-1.
Local Notation value := (P.loop_value Z v).
Local Definition colors (b:Bool):cs:=corr^-1 (value (ii(bit b))).
Local Definition two (c:cs):merely {b:Bool & colors b=c}.
Proof.
  pose proof (P.represented Z v cc (corr c)) as m.
  simple refine (Trunc_rec _ m). intros [p h].
  pose (n:=ii^-1 p).
  destruct (repr n) as [k [b rel]]. apply tr. exists b.
  refine (ap corr^-1 (_ @ h) @ eissect corr c).
  symmetry. apply (P.same_class Z v p (ii(bit b)))^-1.
  apply tr. exists (ii k).
  pose (exp:=(eisretr ii p)^ @ ap ii rel @ add _ _ @
    ap (fun l=>l @ ii(bit b)) (add k k)).
  exact (whiskerL _ exp @ concat_V_pp _ _).
Defined.
Local Definition unique_nonzero (c x y:cs)(px:x<>c)(py:y<>c):x=y.
Proof.
  pose proof (two c) as c0. pose proof (two x) as x0. pose proof (two y) as y0. strip_truncations.
  destruct c0 as [[] a],x0 as [[] b],y0 as [[] d];
    first [exact (b^ @ d)|exact (Empty_rec (px (b^ @ a)))|exact (Empty_rec (py (d^ @ a)))].
Defined.
End TwoValues.
Local Definition via_coordinates {X Y:Type}(e:X<~>Y)
  (uniq:forall c x y:Tr 0 Y,x<>c->y<>c->x=y)(c x y:X)
  (nonx:merely(x=c)->Empty)(nony:merely(y=c)->Empty):merely(x=y).
Proof.
  assert (different:forall a:X,(merely(a=c)->Empty)->@tr 0 Y (e a)<>tr(e c)).
  { intros a n p. apply n. exact (Trunc_functor (-1) (equiv_inj e) ((equiv_path_Tr (n:=-1) (e a) (e c))^-1 p)). }
  refine (Trunc_functor (-1) (equiv_inj e) _). apply (equiv_path_Tr (n:=-1) (e x) (e y))^-1.
  exact (uniq (tr(e c)) _ _ (different x nonx) (different y nony)).
Defined.
Local Notation classes := (Tr 0 (real_projective_plane->spin_coeff)).
Local Definition c0 : classes := tr (fun _=>z).
Local Definition abs_nonzero (f:real_projective_plane->Z2)(non:(forall x,z=f x)->Empty):tr f<>c0.
Proof.
  intro p. pose proof ((equiv_path_Tr (n:=-1) f (fun _=>z))^-1 p) as m.
  simple refine (Trunc_rec _ m). intro e. exact (non (fun x=>(apD10 e x)^)).
Defined.
Local Definition pulled (x:real_projective_plane):spin_coeff := U.universal x.1.
Local Definition pulled_nonzero:tr pulled<>c0:=abs_nonzero pulled U.nonzero_on_plane.
Local Definition factor_nonzero {X Y Z:Type}(y:Y)(v:Z)(cc:IsConnected (Tr 0) Z)
  (f:X->Y)(g:Y->Z)(h:X->Z)(eq:g o f==h)(non:@tr 0 _ h<>tr (fun _=>v)):
  @tr 0 _ f<>tr(fun _=>y).
Proof.
  intro p. apply non. refine ((ap (@tr 0 _) (path_forall _ _ eq))^ @ _).
  refine (ap (Trunc_functor 0 (fun u:X->Y=>g o u)) p @ _).
  pose proof (@merely_path_is0connected _ Z cc (g y) v) as m.
  simple refine (Trunc_rec _ m). intro a. exact (ap (fun t=>@tr 0 (X->Z) (fun _=>t)) a).
Defined.
Local Definition pinch_nonzero:tr I.plane_pinch<>c0.
Proof.
  simple refine (Trunc_rec _ (I.factor spin_coeff spin_coeff_connected _ pulled)). intros [g eq].
  exact (factor_nonzero z z (@isconnected_pred 0 _ spin_coeff_connected)
    I.plane_pinch g pulled eq pulled_nonzero).
Defined.
Definition pinches_equal:tr I.plane_pinch=tr pulled :> classes.
Proof.
  apply (equiv_path_Tr (n:=-1) I.plane_pinch pulled).
  refine (via_coordinates (P.coordinates spin_coeff)
    (unique_nonzero spin_coeff z spin_coeff_connected (equiv_groupisomorphism integers) (grp_homo_op integers))
    (fun _=>z) _ _ _ _).
  - exact (pinch_nonzero o equiv_path_Tr (n:=-1) I.plane_pinch (fun _=>z)).
  - exact (pulled_nonzero o equiv_path_Tr (n:=-1) pulled (fun _=>z)).
Defined.
Local Definition change_classifier {X Y Z:Type}(p u:X->Y)(f:X->Z)(same:merely(p=u))
  (factor:merely {g:Y->Z & g o p==f}):merely {g:Y->Z & g o u==f}.
Proof.
  simple refine (Trunc_rec _ same). intro e. destruct e. exact factor.
Defined.
Local Opaque I.plane_pinch U.universal pulled.
Definition extends (Z:Type)(sc:IsConnected (Tr 1) Z)(hz:IsTrunc 2 Z)(f:real_projective_plane->Z):
  merely {g:spin_coeff->Z & g o pulled==f}.
Proof.
  refine (change_classifier I.plane_pinch pulled f _ _).
  - exact ((equiv_path_Tr (n:=-1) I.plane_pinch pulled)^-1 pinches_equal).
  - exact (I.factor Z sc hz f).
Defined.
End Universal.
End PlaneUniversalClass.
