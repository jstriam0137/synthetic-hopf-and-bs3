(** Positive rays of the 48 binary octahedral unit quaternions.
    A normal form is a^i u^j c^t, where
      a = (1+k)/sqrt(2), u = (-i+j)/sqrt(2), c = -(1+i+j+k)/2.
    Thus 0 <= i < 8, 0 <= j < 2, and 0 <= t < 3.
    The two dihedral subgroups stabilize the unoriented axes k and i+j+k.
    Both contain the same quaternion u, which has order four. *)
From HoTT Require Import Basics Types HSet Spaces.Nat.Core Spaces.Int Spaces.Finite.Fin Spaces.Finite.Finite
  Algebra.Groups.Group Algebra.Groups.Subgroup Algebra.Groups.QuotientGroup Algebra.Groups.Finite.

Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Open Scope mc_mult_scope.
Local Set Universe Minimization ToSet.

Module BinaryOctahedral.
Local Open Scope nat_scope.

(** All finite checks below are justified by induction on the enumerated
    finite sets.  Computation discharges only closed Boolean equalities. *)
Local Definition both_true (b c : Bool) : andb b c = true -> (b = true) * (c = true).
Proof.
  destruct b, c; intro h; try exact (idpath,idpath); elim (false_ne_true h).
Defined.

Local Fixpoint all_fin (n : nat) : (Fin n -> Bool) -> Bool :=
  match n with
  | 0 => fun _ => true
  | S m => fun f => andb (all_fin m (fun x => f (inl x))) (f (inr tt))
  end.

Local Definition all_fin_sound (n : nat) (f : Fin n -> Bool)
  : all_fin n f = true -> forall x, f x = true.
Proof.
  revert f. induction n as [|n IH]; intros f h x.
  - destruct x.
  - destruct (both_true _ _ h) as [l r].
    destruct x as [x|[]]; [exact (IH _ l x) | exact r].
Defined.

Definition form := (Fin 3 * (Fin 2 * Fin 8))%type.
Local Instance decidable_product (A B : Type) `{DecidablePaths A, DecidablePaths B}
  : DecidablePaths (A * B).
Proof.
  intros [a b] [c d]. destruct (dec (a=c)) as [p|p].
  - destruct (dec (b=d)) as [q|q].
    + left. destruct p, q. reflexivity.
    + right. exact (fun e => q (ap snd e)).
  - right. exact (fun e => p (ap fst e)).
Defined.
Local Definition all_forms (f : form -> Bool) : Bool :=
  all_fin 3 (fun t => all_fin 2 (fun j => all_fin 8 (fun i => f (t,(j,i))))).
Local Definition all_forms_sound (f : form -> Bool) (h : all_forms f = true)
  (x : form) : f x = true :=
  all_fin_sound 8 _ (all_fin_sound 2 _ (all_fin_sound 3 _ h (fst x)) (fst (snd x))) (snd (snd x)).
Local Definition eqb {X : Type} `{DecidablePaths X} (x y : X) : Bool :=
  if dec (x=y) then true else false.
Local Definition eqb_sound {X : Type} `{DecidablePaths X} (x y : X) :
  eqb x y = true -> x = y.
Proof.
  unfold eqb. destruct (dec (x=y)) as [e|n]; intro k.
  - exact e.
  - elim (false_ne_true k).
Defined.

(** Saturated literal decoder for the small finite types.  Every use in
    a multiplication formula is either a table literal or reduced modulo n. *)
Local Fixpoint literal (n : nat) : nat -> Fin (S n) :=
  match n with
  | 0 => fun _ => inr tt
  | S m => fun i =>
      if dec (i = S m) then inr tt else inl (literal m i)
  end.
Definition elt (t j i : nat) : form := (literal 2 t,(literal 1 j,literal 7 i)).
Definition identity := elt 0 0 0.
Definition a := elt 0 0 1.
Definition u := elt 0 1 0.
Definition c := elt 1 0 0.

Local Definition mod3 (n : nat) : nat :=
  match n with 3 => 0 | 4 => 1 | _ => n end.
Local Fixpoint mod8 (n : nat) : nat :=
  match n with S(S(S(S(S(S(S(S k))))))) => mod8 k | _ => n end.
Local Definition neg_exp (i : nat) : nat := (8 - i)%nat.

(** c^t h rewritten in normal form, for h=a^i u^j. *)
Local Definition cross (t : Fin 3) (h : Fin 2 * Fin 8) : form :=
  match fin_to_nat t, fin_to_nat (fst h) with
  | 0, _ => (t, h)
  | 1, 0 => match fin_to_nat (snd h) with
  | 0 => elt 1 0 0
  | 1 => elt 2 0 3
  | 2 => elt 1 1 5
  | 3 => elt 2 1 2
  | 4 => elt 1 0 4
  | 5 => elt 2 0 7
  | 6 => elt 1 1 1
  | _ => elt 2 1 6 end
  | 1, _ => match fin_to_nat (snd h) with
  | 0 => elt 2 1 0
  | 1 => elt 1 1 3
  | 2 => elt 2 0 1
  | 3 => elt 1 0 6
  | 4 => elt 2 1 4
  | 5 => elt 1 1 7
  | 6 => elt 2 0 5
  | _ => elt 1 0 2 end
  | _, 0 => match fin_to_nat (snd h) with
  | 0 => elt 2 0 0
  | 1 => elt 1 1 2
  | 2 => elt 2 1 7
  | 3 => elt 1 0 1
  | 4 => elt 2 0 4
  | 5 => elt 1 1 6
  | 6 => elt 2 1 3
  | _ => elt 1 0 5 end
  | _, _ => match fin_to_nat (snd h) with
  | 0 => elt 1 1 0
  | 1 => elt 2 0 6
  | 2 => elt 1 0 3
  | 3 => elt 2 1 1
  | 4 => elt 1 1 4
  | 5 => elt 2 0 2
  | 6 => elt 1 0 7
  | _ => elt 2 1 5 end
  end.

Local Definition dihedral_product (h l : Fin 2 * Fin 8) :=
  let j := fin_to_nat (fst h) in
  let k := fin_to_nat (fst l) in
  let i := fin_to_nat (snd h) in
  let m := fin_to_nat (snd l) in
  let rev := match j with 0 => m | _ => neg_exp m end in
  let carry := match j,k with 0,_ | _,0 => 0 | _,_ => 4 end in
  let parity := match j,k with 0,0 | 1,1 => 0 | _,_ => 1 end in
  (literal 1 parity, literal 7 (mod8 (i+rev+carry))).

Definition multiply (x y : form) : form :=
  let (v,l) := cross (fst x) (snd y) in
  (literal 2 (mod3 (fin_to_nat v + fin_to_nat (fst y))),
   dihedral_product (snd x) l).
Definition inverse (x : form) : form :=
  let t := fin_to_nat (fst x) in
  let h := snd x in
  let j := fin_to_nat (fst h) in
  let i := fin_to_nat (snd h) in
  let v := match t with 0 => 0 | 1 => 2 | _ => 1 end in
  let k := match j with 0 => neg_exp i | _ => i+4 end in
  cross (literal 2 v) (fst h, literal 7 (mod8 k)).

Local Ltac enumerate x := lazymatch goal with |- ?b = true =>
  let abstraction := eval pattern x in b in
  lazymatch abstraction with ?f x => refine (all_forms_sound f _ x) end end.
Local Ltac verify_unary := let x := fresh in intro x; apply eqb_sound; enumerate x; vm_compute; reflexivity.

Fixpoint power (x : form) (n : nat) : form :=
  match n with 0 => identity | S k => multiply x (power x k) end.

Definition normal_form (x : form) :
  x = multiply (multiply (power a (fin_to_nat (snd (snd x)))) (power u (fin_to_nat (fst (snd x)))))
               (power c (fin_to_nat (fst x))).
Proof. apply eqb_sound. enumerate x. vm_compute; reflexivity. Qed.

(** A multiplicatively closed family containing the normal-form generators
    contains every positive quaternion ray. *)
Definition normal_form_induction (P : form -> Type)
  (e0 : P identity) (pa : P a) (pu : P u) (pc : P c)
  (prodP : forall v w, P v -> P w -> P (multiply v w)) (x : form) : P x.
Proof.
  assert (ppow : forall g, P g -> forall n, P (power g n)).
  { intros g pg n. induction n as [|n ih].
    - exact e0.
    - exact (prodP g _ pg ih). }
  refine (transport P (normal_form x)^ _).
  exact (prodP _ _ (prodP _ _ (ppow a pa _) (ppow u pu _)) (ppow c pc _)).
Defined.

Local Definition left_unit (x : form) : multiply identity x = x.
Proof. apply eqb_sound. enumerate x. reflexivity. Qed.

Local Definition right_unit (x : form) : multiply x identity = x.
Proof. apply eqb_sound. enumerate x. reflexivity. Qed.

Local Definition right_nuclear (w : form) :=
  forall x y, multiply x (multiply y w) = multiply (multiply x y) w.

Section Closure.
  Local Opaque multiply.
  Local Definition nuclear_product (v w : form)
    (pv : right_nuclear v) (pw : right_nuclear w) : right_nuclear (multiply v w)
    := fun x y =>
      ap (multiply x) (pw y v) @ pw x (multiply y v)
      @ ap (fun z => multiply z w) (pv x y) @ (pw (multiply x y) v)^.
  Local Definition nuclear_identity : right_nuclear identity :=
    fun x y => ap (multiply x) (right_unit y) @ (right_unit (multiply x y))^.
End Closure.

Local Ltac check_generator :=
  let x := fresh in let y := fresh in intros x y; apply eqb_sound;
  enumerate y; enumerate x; vm_compute; reflexivity.
Local Definition nuclear_a : right_nuclear a.
Proof. check_generator. Qed.
Local Definition nuclear_u : right_nuclear u.
Proof. check_generator. Qed.
Local Definition nuclear_c : right_nuclear c.
Proof. check_generator. Qed.

Local Definition associative : forall x y z, multiply x (multiply y z) = multiply (multiply x y) z.
Proof.
  intros x y z.
  exact (normal_form_induction right_nuclear nuclear_identity nuclear_a nuclear_u nuclear_c
           nuclear_product z x y).
Qed.

Definition group : Group.
Proof.
  apply (Build_Group form multiply identity inverse).
  repeat split.
  - exact _.
  - exact associative.
  - first [exact left_unit | exact right_unit].
  - first [exact left_unit | exact right_unit].
  - verify_unary.
  - verify_unary.
Defined.

Local Definition checked_subgroup (p : form -> Bool) (h1 : p identity = true)
  (hm : all_forms (fun x => all_forms (fun y =>
    implb (p x) (implb (p y) (p (multiply x y))))) = true)
  (hi : all_forms (fun x => implb (p x) (p (inverse x))) = true)
  : Subgroup group.
Proof.
  refine (Build_Subgroup group (fun x => p x = true) _).
  refine (Build_IsSubgroup _ _ _ h1 _ _).
  - intros x y hx hy.
    pose (xy := all_forms_sound _ (all_forms_sound _ hm x) y).
    exact (fst (@implb_impl _ _) (fst (@implb_impl _ _) xy hx) hy).
  - intros x hx. exact (fst (@implb_impl _ _) (all_forms_sound _ hi x) hx).
Defined.

Definition q16_member (x : form) := eqb (fst x) (literal 2 0).
Definition dic3_member (x : form) :=
  let i := snd (snd x) in orb (eqb i (literal 7 0)) (eqb i (literal 7 4)).
Definition q16 : Subgroup group :=
  checked_subgroup q16_member idpath ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity).
Definition dic3 : Subgroup group :=
  checked_subgroup dic3_member idpath ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity).
Definition common : Subgroup group := subgroup_intersection q16 dic3.
Definition common_q16 : GroupHomomorphism common q16 :=
  subgroup_corec (subgroup_incl common) (fun x => fst x.2).
Definition common_dic3 : GroupHomomorphism common dic3 :=
  subgroup_corec (subgroup_incl common) (fun x => snd x.2).
Definition common_square (x : common) :
  subgroup_incl q16 (common_q16 x) = subgroup_incl dic3 (common_dic3 x) := idpath.
Definition common_square_hom `{Funext} :
  grp_homo_compose (subgroup_incl q16) common_q16 =
  grp_homo_compose (subgroup_incl dic3) common_dic3.
Proof. apply equiv_path_grouphomomorphism. exact common_square. Defined.

(** Equivalences with the canonical finite sets certify the exact orders.
    The domains use row-major indexing of the available i, j, t values. *)
Local Fixpoint digits (width k : nat) : nat * nat :=
  match k with
  | 0 => (0,0)
  | S n => let (q,r) := digits width n in
      if dec (S r = width) then (S q,0) else (q,S r)
  end.
Local Definition decode (width stride : nat) (k : nat) : form :=
  let (q,i) := digits width k in let (t,j) := digits 2 q in elt t j (i*stride).
Local Definition encode (width stride : nat) (x : form) : nat :=
  fst (digits stride (fin_to_nat (snd (snd x)))) +
  width * (fin_to_nat (fst (snd x)) + 2 * fin_to_nat (fst x)).
Local Instance form_finite : Finite form := finite_prod _ _.
Definition group_order : @fcard group form_finite = 48.
Proof.
  refine (fcard_prod (Fin 3) (Fin 2 * Fin 8) @ _).
  exact (ap (fun n => (3*n)%nat) (fcard_prod (Fin 2) (Fin 8))).
Defined.

Local Definition subgroup_order (K : Subgroup group) (p : form -> Bool)
  (membership : forall x, K x <-> p x = true)
  (n width stride : nat)
  (in_range : all_fin (S n) (fun k => p (decode width stride (fin_to_nat k))) = true)
  (section_check : all_fin (S n) (fun k => eqb (literal n (encode width stride
     (decode width stride (fin_to_nat k)))) k) = true)
  (retraction_check : all_forms (fun x => implb (p x) (eqb
    (decode width stride (fin_to_nat (literal n (encode width stride x)))) x)) = true)
  : subgroup_group K <~> Fin (S n).
Proof.
  symmetry. refine (equiv_adjointify
    (fun k => (decode width stride (fin_to_nat k); snd (membership _) (all_fin_sound _ _ in_range k)))
    (fun x => literal n (encode width stride x.1)) _ _).
  - intros [x hx]. apply path_sigma_hprop. apply eqb_sound.
    exact (fst (@implb_impl _ _) (all_forms_sound _ retraction_check x) (fst (membership x) hx)).
  - intro k. exact (eqb_sound _ _ (all_fin_sound _ _ section_check k)).
Defined.
Definition q16_order : q16 <~> Fin 16 :=
  subgroup_order q16 q16_member (fun _ => (idmap,idmap)) 15 8 1
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity).
Definition dic3_order : dic3 <~> Fin 12 :=
  subgroup_order dic3 dic3_member (fun _ => (idmap,idmap)) 11 2 4
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity).
Definition common_order : common <~> Fin 4.
Proof.
  refine (subgroup_order common (fun x => andb (q16_member x) (dic3_member x)) _ 3 2 4 _ _ _).
  - intro x. split.
    + intros [h k]. rewrite h, k. reflexivity.
    + apply both_true.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
Defined.

#[export] Instance finite_group : Finite group := form_finite.
#[export] Instance finite_q16 : Finite q16 :=
  finite_equiv' (Fin 16) q16_order^-1%equiv (finite_fin 16).
#[export] Instance finite_dic3 : Finite dic3 :=
  finite_equiv' (Fin 12) dic3_order^-1%equiv (finite_fin 12).
#[export] Instance finite_common : Finite common :=
  finite_equiv' (Fin 4) common_order^-1%equiv (finite_fin 4).
Definition q16_index `{Univalence} : subgroup_index group q16 = 3.
Proof.
  refine (subgroup_index_fcard_div group q16 finite_group finite_q16 @ _).
  rewrite group_order. reflexivity.
Defined.
Definition dic3_index `{Univalence} : subgroup_index group dic3 = 4.
Proof.
  refine (subgroup_index_fcard_div group dic3 finite_group finite_dic3 @ _).
  rewrite group_order. reflexivity.
Defined.

(** Powers and relations distinguish the two dicyclic subgroups and identify
    the generator on their common cyclic subgroup. *)
Definition minus_one := elt 0 0 4.
Definition d := multiply minus_one c.
Definition common_generator : common := (u; (idpath,idpath)).
Definition relation_u_squared : power u 2 = minus_one := idpath.
Definition relation_a_fourth : power a 4 = minus_one := idpath.
Definition relation_d_cubed : power d 3 = minus_one := idpath.
Definition relation_u_conj_a : multiply (multiply u a) (inverse u) = inverse a := idpath.
Definition relation_u_conj_d : multiply (multiply u d) (inverse u) = inverse d := idpath.
Definition relation_minus_squared : power minus_one 2 = identity := idpath.
Definition minus_one_nontrivial : minus_one <> identity.
Proof. intro h. exact (false_ne_true (ap (fun x => eqb x identity) h)). Defined.

Definition q16_generators (x : q16) :
  x.1 = multiply (power a (fin_to_nat (snd (snd x.1)))) (power u (fin_to_nat (fst (snd x.1)))).
Proof.
  destruct x as [x hx]. change (x = multiply (power a (fin_to_nat (snd (snd x))))
    (power u (fin_to_nat (fst (snd x))))). apply eqb_sound.
  apply (fst (@implb_impl (q16_member x) _)); [ |exact hx].
  enumerate x. vm_compute; reflexivity.
Qed.

Local Definition sign_index (x : form) : nat :=
  if eqb (snd (snd x)) (literal 7 4) then 1 else 0.
Definition dic3_generators (x : dic3) :
  x.1 = multiply (power u (fin_to_nat (fst (snd x.1))))
                 (power d (4 * fin_to_nat (fst x.1) + 3 * sign_index x.1)).
Proof.
  destruct x as [x hx]. change (x = multiply (power u (fin_to_nat (fst (snd x))))
    (power d (4 * fin_to_nat (fst x) + 3 * sign_index x))). apply eqb_sound.
  apply (fst (@implb_impl (dic3_member x) _)); [ |exact hx].
  enumerate x. vm_compute; reflexivity.
Qed.

Definition common_is_cyclic (x : common) :
  x.1 = power u (fin_to_nat (fst (snd x.1)) + 2 * sign_index x.1).
Proof.
  destruct x as [x [hx hy]]. change (x = power u (fin_to_nat (fst (snd x)) + 2 * sign_index x)).
  apply eqb_sound.
  apply (fst (@implb_impl (dic3_member x) _)); [ |exact hy].
  apply (fst (@implb_impl (q16_member x) _)); [ |exact hx].
  enumerate x. vm_compute; reflexivity.
Qed.

(** Coordinates are primitive integer representatives of positive quaternion
    rays.  All their nonzero entries are +/-1.  Recording a strictly
    positive integral scale below distinguishes opposite rays. *)
Section Coordinates.
  Local Open Scope int_scope.
  Definition quaternion := (Int * (Int * (Int * Int)))%type.
  Local Definition vector (a b c d : Int) : quaternion := (a,(b,(c,d))).
  Definition hamilton (x y : quaternion) : quaternion :=
    let '(a,(b,(c,d))) := x in let '(e,(f,(g,h))) := y in
    vector (a*e-b*f-c*g-d*h) (a*f+b*e+c*h-d*g)
           (a*g-b*h+c*e+d*f) (a*h+b*g-c*f+d*e).
  Definition scale (k : Int) (x : quaternion) : quaternion :=
    let '(a,(b,(c,d))) := x in vector (k*a) (k*b) (k*c) (k*d).
  Local Definition sign (x : Int) : Int :=
    match x with negS _ => -1 | zero => 0 | posS _ => 1 end.
  Local Definition primitive (x : quaternion) : quaternion :=
    let '(a,(b,(c,d))) := x in vector (sign a) (sign b) (sign c) (sign d).
  Local Definition rotation_vector (i : nat) : quaternion :=
    match i with
    | 0%nat => vector 1 0 0 0 | 1%nat => vector 1 0 0 1
    | 2%nat => vector 0 0 0 1 | 3%nat => vector (-1) 0 0 1
    | 4%nat => vector (-1) 0 0 0 | 5%nat => vector (-1) 0 0 (-1)
    | 6%nat => vector 0 0 0 (-1) | _ => vector 1 0 0 (-1)
    end.
  Definition coordinates (x : form) : quaternion :=
    let '(t,(j,i)) := x in
    let uj := match fin_to_nat j with
      | 0%nat => vector 1 0 0 0 | _ => vector 0 (-1) 1 0 end in
    let ct := match fin_to_nat t with
      | 0%nat => vector 1 0 0 0 | 1%nat => vector (-1) (-1) (-1) (-1)
      | _ => vector (-1) 1 1 1 end in
    primitive (hamilton (hamilton (rotation_vector (fin_to_nat i)) uj) ct).

  Local Definition leading_exponent (n : Int) (rest : nat) : nat :=
    match n with negS k | posS k => k | zero => rest end.
  Local Definition scale_exponent (x : quaternion) : nat :=
    let '(a,(b,(c,d))) := x in leading_exponent a (leading_exponent b
      (leading_exponent c (leading_exponent d 0%nat))).

  Definition hamilton_coordinates (x y : form) :
    {n : nat & hamilton (coordinates x) (coordinates y) =
               scale (posS n) (coordinates (multiply x y))}.
  Proof.
    exists (scale_exponent (hamilton (coordinates x) (coordinates y))).
    apply eqb_sound. enumerate y. enumerate x. vm_compute; reflexivity.
  Defined.

  (** Conjugation preserves an unoriented imaginary axis precisely when the
      quaternion commutes or anticommutes with an axis vector. *)
  Definition axis_test (axis : quaternion) (x : form) : Bool :=
    let left := hamilton (coordinates x) axis in
    let right := hamilton axis (coordinates x) in
    orb (eqb left right) (eqb left (scale (-1) right)).
  Definition vertical_axis := vector 0 0 0 1.
  Definition diagonal_axis := vector 0 1 1 1.
  Definition q16_stabilizes_vertical (x : form) :
    q16_member x = axis_test vertical_axis x.
  Proof. apply eqb_sound. enumerate x. vm_compute; reflexivity. Qed.
  Definition dic3_stabilizes_diagonal (x : form) :
    dic3_member x = axis_test diagonal_axis x.
  Proof. apply eqb_sound. enumerate x. vm_compute; reflexivity. Qed.
  Definition u_reverses_vertical :
    hamilton (coordinates u) vertical_axis = scale (-1) (hamilton vertical_axis (coordinates u))
    := idpath.
  Definition u_reverses_diagonal :
    hamilton (coordinates u) diagonal_axis = scale (-1) (hamilton diagonal_axis (coordinates u))
    := idpath.

  Local Definition eqb_refl {X : Type} `{DecidablePaths X} (x : X) :
    eqb x x = true.
  Proof. unfold eqb. destruct (dec (x=x)) as [p|p]; [reflexivity | elim (p idpath)]. Defined.
  Definition coordinates_injective (x y : form) :
    coordinates x = coordinates y -> x = y.
  Proof.
    intro p. apply eqb_sound.
    assert (e : implb (eqb (coordinates x) (coordinates y)) (eqb x y) = true).
    { enumerate y. enumerate x. vm_compute; reflexivity. }
    apply (fst (@implb_impl _ _) e). rewrite p. apply eqb_refl.
  Defined.
End Coordinates.

End BinaryOctahedral.
