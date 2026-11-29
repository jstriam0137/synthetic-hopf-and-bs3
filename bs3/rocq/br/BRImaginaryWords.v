(** Angular words in the two squares obtained by moving a right-circle
    vertex across the middle of the quaternionic product. *)
From HoTT Require Import Basics Types Pointed Homotopy.Suspension Homotopy.HSpace.Core
  Homotopy.HSpaceS1 Homotopy.CayleyDickson Spaces.Spheres.
From Octonionic Require Import QuaternionicImaginaroid BRPhases BRDiamond BRDiamondSymmetry.
Local Open Scope path_scope.

Section Words.
  Context {T:Type} (m:T->T->T) (j n:T->T) (e h:T).
  Local Infix "**" := m (at level 30, right associativity).
  Context (assoc:forall a b c, a ** (b ** c)=(a ** b) ** c)
    (comm:forall a b,a ** b=b ** a) (lu:forall a,e ** a=a) (ru:forall a,a ** e=a)
    (li:forall a,j a ** a=e) (inv:forall a,j (j a)=a)
    (rev:forall a b,j (a ** b)=j b ** j a) (jh:j h=h) (minus:forall a,n a=h ** a).

  Local Definition switch a b r : a ** (b ** r)=b ** (a ** r) :=
    assoc _ _ _ @ ap (fun t=>t ** r) (comm a b) @ (assoc _ _ _)^.
  Local Definition cancel_left a r : j a ** (a ** r)=r :=
    assoc _ _ _ @ ap (fun t=>t ** r) (li a) @ lu r.
  Local Definition cancel_right a r : a ** (j a ** r)=r :=
    switch _ _ _ @ cancel_left _ _.
  Local Definition cancel_minus r : h ** (h ** r)=r :=
    ap (fun t=>t ** (h ** r)) jh^ @ cancel_left _ _.

  (** Pull one named atom to the front of a right-associated word.
      All words here terminate in the unit. *)
  Local Ltac extract a w :=
    lazymatch w with
    | m a ?v => constr:(idpath (a ** v))
    | m ?x ?v =>
      let q := extract a v in let ty:=type of q in
      lazymatch ty with _=m _ ?z => constr:(ap (m x) q @ switch x a z) end
    end.
  Local Ltac cancel_in x w :=
    lazymatch x with
    | h => let p:=extract h w in let ty:=type of p in
      lazymatch ty with _=m _ ?z => constr:(ap (m h) p @ cancel_minus z) end
    | j ?y => let p:=extract y w in let ty:=type of p in
      lazymatch ty with _=m _ ?z => constr:(ap (m x) p @ cancel_left y z) end
    | _ => let p:=extract (j x) w in let ty:=type of p in
      lazymatch ty with _=m _ ?z => constr:(ap (m x) p @ cancel_right x z) end
    end.
  Local Ltac normalize w :=
    lazymatch w with
    | m ?x ?v =>
      let p:=normalize v in let ty:=type of p in
      lazymatch ty with _ = ?z =>
        multimatch z with
        | _ => let q:=cancel_in x z in constr:(ap (m x) p @ q)
        | _ => constr:(ap (m x) p)
        end
      end
    | e => constr:(idpath e)
    | _ => constr:((ru w)^)
    end.
  Local Ltac permute := first [reflexivity |
    lazymatch goal with |- ?w=m ?x ?rest =>
      let p:=extract x w in refine (p @ _); apply (ap (m x)); permute end].
  Local Ltac group_words :=
    repeat first [rewrite minus | rewrite rev | rewrite inv | rewrite jh];
    repeat rewrite <- assoc;
    lazymatch goal with |- ?w = ?v =>
      let p:=normalize w in let q:=normalize v in refine (p @ _ @ q^); permute end.

  Local Notation phase := (diamond_phase m j).
  Local Notation f := (diamond_first m n).
  Local Notation g := (diamond_second m).
  Definition imaginary_left_phase v a b c d := phase (n v ** j b) (j a ** v) c d.
  Definition imaginary_right_phase v a b c d := phase a b (n d ** j v) (c ** v).
  Definition imaginary_parameter v a b c d :
    imaginary_right_phase v a b c d = j (imaginary_left_phase v a b c d).
  Proof. unfold imaginary_right_phase, imaginary_left_phase, diamond_phase. group_words. Defined.
  Definition imaginary_first v a b c d t :
    f (n v ** j b) c ((h ** imaginary_left_phase v a b c d) ** t)
    = f a (n d ** j v) t.
  Proof. unfold imaginary_left_phase, diamond_phase, diamond_first. group_words. Defined.
  Definition imaginary_second v a b c d t :
    g (j a ** v) c (imaginary_left_phase v a b c d ** t)
    = g b (n d ** j v) t.
  Proof. unfold imaginary_left_phase, diamond_phase, diamond_second. group_words. Defined.
End Words.

Section Circle.
  Context `{Univalence}.
  Local Notation C := (Sphere 1).
  Local Notation m := sgop_s1.
  Local Notation j := (conjugate_susp (Sphere 0) (susp_neg Empty)).
  Local Notation n := (negate_susp (Sphere 0) (susp_neg Empty)).
  Local Notation rev := (@cdi_susp_conjug_distr _ circle_imaginaroid).
  Local Notation li := (@cdi_susp_conjug_left_inv _ circle_imaginaroid).
  Local Notation inv := (@involutive_conjugate_susp (Sphere 0) (susp_neg Empty) (susp_neg_inv Empty)).
  Local Definition minus (a:C) : n a=m South a :=
    (ap n (leftidentity_s1 a))^ @
      (@cds_factorneg_l (psphere 1) (@cds_susp_cdi _ circle_imaginaroid) North a)^.
  Definition column_l (v b:C) := m (n v) (j b).
  Definition column_r (v a:C) := m (j a) v.
  Definition row_l (v d:C) := m (n d) (j v).
  Definition row_r (v c:C) := m c v.
  Definition br_imaginary_parameter (v a b c d:C) :
    phase_parameter circle_imaginaroid a b (row_l v d) (row_r v c)
      = j (phase_parameter circle_imaginaroid (column_l v b) (column_r v a) c d) :=
    imaginary_parameter m j n North South associative_sgop_s1 commutative_sgop_s1
      rightidentity_s1 inv rev 1 minus v a b c d.
  Definition br_imaginary_first (v a b c d:C) :
    diamond_first m n (column_l v b) c o
      turn_left South (phase_parameter circle_imaginaroid (column_l v b) (column_r v a) c d)
      == diamond_first m n a (row_l v d) :=
    imaginary_first m j n North South associative_sgop_s1 commutative_sgop_s1 leftidentity_s1
      rightidentity_s1 li inv rev 1 minus v a b c d.
  Definition br_imaginary_second (v a b c d:C) :
    diamond_second m (column_r v a) c o
      turn_right South (phase_parameter circle_imaginaroid (column_l v b) (column_r v a) c d)
      == diamond_second m b (row_l v d) :=
    imaginary_second m j n North South associative_sgop_s1 commutative_sgop_s1 leftidentity_s1
      rightidentity_s1 li inv rev 1 minus v a b c d.
End Circle.
