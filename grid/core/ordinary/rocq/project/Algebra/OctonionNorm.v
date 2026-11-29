(** Coordinate Cayley--Dickson multiplication and the eight-square identity.
    These are algebraic statements over a small commutative ring. *)
From HoTT Require Import Classes.interfaces.abstract_algebra
  Classes.tactics.ring_quote Classes.tactics.ring_tac Classes.theory.rings Spaces.Int.
From SyntheticHopf Require Import Algebra.CoordinateScalars.

Local Set Universe Minimization ToSet.
Local Open Scope mc_scope.

Section Coordinates.
  Context (R : CoordinateRing).

  Record quaternion := quat { re : R; qi : R; qj : R; qk : R }.
  Definition qadd (x y : quaternion) : quaternion :=
    quat (re x + re y) (qi x + qi y) (qj x + qj y) (qk x + qk y).
  Definition qneg (x : quaternion) : quaternion :=
    quat (- re x) (- qi x) (- qj x) (- qk x).
  Definition qstar (x : quaternion) : quaternion :=
    quat (re x) (- qi x) (- qj x) (- qk x).
  Definition qproduct (x y : quaternion) : quaternion :=
    quat (re x * re y - qi x * qi y - qj x * qj y - qk x * qk y)
         (re x * qi y + qi x * re y + qj x * qk y - qk x * qj y)
         (re x * qj y - qi x * qk y + qj x * re y + qk x * qi y)
         (re x * qk y + qi x * qj y - qj x * qi y + qk x * re y).
  Definition norm4 (x : quaternion) : R :=
    re x * re x + qi x * qi x + qj x * qj x + qk x * qk x.

  Definition octonion := (quaternion * quaternion)%type.
  Definition oct_unit : octonion := (quat 1 0 0 0, quat 0 0 0 0).
  (** This is the convention of Buchholtz--Rijke for doubling quaternions. *)
  Definition oct_product (x y : octonion) : octonion :=
    let (a,b) := x in let (c,d) := y in
    (qadd (qproduct a c) (qneg (qproduct d (qstar b))),
     qadd (qproduct (qstar a) d) (qproduct c b)).
  Definition norm8 (x : octonion) : R := norm4 (fst x) + norm4 (snd x).

  (** We quote the two polynomial expressions into the library's verified
      ring normalizer. A fixed table numbers the sixteen scalar variables.
      Integer coefficients and a transparent comparison make normalization
      executable by the kernel. *)
  Local Fixpoint index_lt (i j : nat) : Type0 :=
    match i,j with O,S _ => Unit | S n,S m => index_lt n m | _,_ => Empty end.
  Local Definition index_compare : Trichotomy index_lt.
  Proof.
    intros i. induction i as [|i IH]; intros [|j].
    - right. left. reflexivity.
    - left. exact tt.
    - right. right. exact tt.
    - destruct (IH j) as [p|[p|p]].
      + left. exact p.
      + right. left. exact (ap S p).
      + right. right. exact p.
  Defined.

  Local Definition coeff_hom : AlmostRingPreserving (integer_scalar R) :=
    @ring_mor_almostring_mor integer_ring _ _ _ _ _ (scalar_laws integer_ring)
      R _ _ _ _ _ (scalar_laws R) _ (scalar_map_laws R).
  Local Definition certify := @prove_prequoted integer_ring decidable_paths_int R
    (integer_scalar R) _ _ _ _ _ _ _ _ _ _ coeff_hom
    (@ring_almostring R _ _ _ _ _ (scalar_laws R)) nat _ index_compare.

  Local Ltac quote_poly env t :=
    lazymatch t with
    | @plus _ _ ?u ?v =>
      let p := quote_poly env u in let q := quote_poly env v in
      constr:(Quoting.Plus p q)
    | @mult _ _ ?u ?v =>
      let p := quote_poly env u in let q := quote_poly env v in
      constr:(Quoting.Mult p q)
    | @negate _ _ ?u =>
      let p := quote_poly env u in constr:(Quoting.Neg p)
    | @zero _ _ => constr:(@Quoting.Zero nat)
    | @one _ _ => constr:(@Quoting.One nat)
    | _ =>
      let rec lookup n :=
        let v := eval cbv beta iota in (env n) in
        lazymatch t with
        | v => constr:(Quoting.Var n)
        | _ => lazymatch n with
               | 15%nat => fail 1 "unrecognized scalar:" t
               | _ => let m := constr:(S n) in lookup m
               end
        end in lookup constr:(O)
    end.
  Local Ltac certify_poly env :=
    lazymatch goal with
    | |- ?u = ?v =>
      let p := quote_poly env u in let q := quote_poly env v in
      apply (certify p q env); reflexivity
    end.
  Local Ltac coordinates a b c d :=
    constr:(fun n : nat =>
      match n with
      | 0%nat => re a | 1%nat => qi a | 2%nat => qj a | 3%nat => qk a
      | 4%nat => re b | 5%nat => qi b | 6%nat => qj b | 7%nat => qk b
      | 8%nat => re c | 9%nat => qi c | 10%nat => qj c | 11%nat => qk c
      | 12%nat => re d | 13%nat => qi d | 14%nat => qj d | _ => qk d
      end).

  Theorem oct_norm_product (x y : octonion)
    : norm8 (oct_product x y) = norm8 x * norm8 y.
  Proof.
    destruct x as [a b], y as [c d].
    cbv beta iota zeta delta
      [norm8 norm4 oct_product qproduct qneg qstar qadd re qi qj qk fst snd].
    let env := coordinates a b c d in certify_poly env.
  Qed.

  Local Ltac unit_coordinates :=
    intros [a b]; destruct a, b; unfold oct_product, oct_unit, qproduct, qadd, qneg, qstar;
    cbn; f_ap; repeat f_ap;
    repeat first [ rewrite mult_0_l | rewrite mult_0_r | rewrite mult_1_l
                 | rewrite mult_1_r | rewrite negate_0 | rewrite plus_0_l
                 | rewrite plus_0_r | rewrite negate_involutive ]; reflexivity.

  Theorem oct_unit_l : forall x, oct_product oct_unit x = x.
  Proof. unit_coordinates. Qed.

  Theorem oct_unit_r : forall x, oct_product x oct_unit = x.
  Proof. unit_coordinates. Qed.

  Definition real_oct (s : R) : octonion := (quat s 0 0 0, quat 0 0 0 0).
  Definition qscale (s : R) (a : quaternion) :=
    quat (s * re a) (s * qi a) (s * qj a) (s * qk a).
  Definition oct_scale (s : R) (x : octonion) : octonion :=
    (qscale s (fst x), qscale s (snd x)).
  Local Ltac real_action :=
    intros [a b]; destruct a, b;
    unfold oct_product, real_oct, oct_scale, qscale, qproduct, qneg, qstar, qadd;
    cbn; f_ap; f_ap;
    repeat first [rewrite mult_0_l | rewrite mult_0_r | rewrite negate_0
                 |rewrite plus_0_l | rewrite plus_0_r | rewrite negate_involutive];
    first [reflexivity | apply commutativity].

  Theorem oct_real_l (s : R) : forall x, oct_product (real_oct s) x = oct_scale s x.
  Proof. real_action. Qed.
  Theorem oct_real_r (s : R) : forall x, oct_product x (real_oct s) = oct_scale s x.
  Proof. real_action. Qed.

  Definition qreal (s : R) := quat s 0 0 0.
  Definition qunit := qreal 1.
  Lemma quaternion_ext (a b : quaternion)
    : re a = re b -> qi a = qi b -> qj a = qj b -> qk a = qk b -> a = b.
  Proof. destruct a, b; cbn; intros [] [] [] []; reflexivity. Qed.

  Local Ltac quaternion_polys a b c d :=
    cbv beta iota zeta delta [norm4 qscale qstar qproduct qunit qreal re qi qj qk];
    let env := coordinates a b c d in certify_poly env.

  Theorem qproduct_assoc (a b c : quaternion)
    : qproduct a (qproduct b c) = qproduct (qproduct a b) c.
  Proof. apply quaternion_ext; quaternion_polys a b c c. Qed.
  Theorem qproduct_norm (a b : quaternion)
    : norm4 (qproduct a b) = norm4 a * norm4 b.
  Proof. quaternion_polys a b a b. Qed.
  Theorem qunit_norm : norm4 qunit = 1.
  Proof. quaternion_polys qunit qunit qunit qunit. Qed.
  Theorem qstar_norm (a : quaternion) : norm4 (qstar a) = norm4 a.
  Proof. quaternion_polys a a a a. Qed.
  Theorem qunit_left a : qproduct qunit a = a.
  Proof. apply quaternion_ext; quaternion_polys a a a a. Qed.
  Theorem qunit_right a : qproduct a qunit = a.
  Proof. apply quaternion_ext; quaternion_polys a a a a. Qed.
  Theorem qstar_product_left a : qproduct (qstar a) a = qscale (norm4 a) qunit.
  Proof. apply quaternion_ext; quaternion_polys a a a a. Qed.
  Theorem qstar_product_right a : qproduct a (qstar a) = qscale (norm4 a) qunit.
  Proof. apply quaternion_ext; quaternion_polys a a a a. Qed.

  Local Ltac scalar_quaternion_polys s a b :=
    let sc := fresh "coordinate" in
    change s with (re (qreal s));
    generalize (qreal s); intro sc;
    apply quaternion_ext; quaternion_polys a b sc sc.
  Theorem qproduct_scale_l s a b : qproduct (qscale s a) b = qscale s (qproduct a b).
  Proof. scalar_quaternion_polys s a b. Qed.
  Theorem qproduct_scale_r s a b : qproduct a (qscale s b) = qscale s (qproduct a b).
  Proof. scalar_quaternion_polys s a b. Qed.
  Theorem qstar_scale s a : qstar (qscale s a) = qscale s (qstar a).
  Proof. scalar_quaternion_polys s a a. Qed.

  (** Join angles have homogeneous coordinates (t0,t1), (s0,s1).
      The phase has complex coordinates (z0/d,z1/d), with d positive.
      In the convention a+j*b the fourth Hamilton coordinate is -Im(b).
      The normalized BR diamond negates the first complex component. *)
  Definition rational_diamond t0 t1 s0 s1 d z0 z1 :=
    let x := quat t0 0 t1 0 in
    let y := quat (d*s0) 0 (z0*s1) (-(z1*s1)) in
    let p := qproduct x y in quat (- re p) (- qi p) (qj p) (- qk p).
  Theorem rational_diamond_coords t0 t1 s0 s1 d z0 z1 :
    rational_diamond t0 t1 s0 s1 d z0 z1 =
    quat (-(d*t0*s0) + z0*t1*s1) (z1*t1*s1)
         (d*t1*s0 + z0*t0*s1) (z1*t0*s1).
  Proof.
    apply quaternion_ext;
      cbv beta iota zeta delta [rational_diamond qproduct re qi qj qk];
      let env := constr:(fun n : nat => match n with
        | O => t0 | 1%nat => t1 | 2%nat => s0 | 3%nat => s1
        | 4%nat => d | 5%nat => z0 | _ => z1 end) in certify_poly env.
  Qed.

  (** Recover all four angular phases from the normalized diamond. The
      complex plane here is the pair ring R[i] written in coordinates. *)
  Definition cplane := (R * R)%type.
  Definition cmul (a b:cplane) : cplane :=
    (fst a*fst b - snd a*snd b, fst a*snd b + snd a*fst b).
  Definition cscale (t:R) (a:cplane) : cplane := (t*fst a,t*snd a).
  Definition cnorm (a:cplane) : R := fst a*fst a + snd a*snd a.
  Definition cconj (a:cplane) : cplane := (fst a,-snd a).
  Definition cpair (a b:cplane) := quat (fst a) (snd a) (fst b) (-snd b).
  Definition angular_output (a b c z:cplane) t0 t1 s0 s1 (na nb:R) :=
    cpair (cmul (cscale (-1) (cmul a c))
      (-(t0*s0) + nb*fst z*t1*s1, nb*snd z*t1*s1))
      (cmul (cmul c b)
      (t1*s0 + na*fst z*t0*s1, na*snd z*t0*s1)).
  Definition polar_product (a b c d:cplane) t0 t1 s0 s1 :=
    qproduct (cpair (cscale t0 a) (cscale t1 b))
             (cpair (cscale s0 c) (cscale s1 d)).
  Definition angular_product (a b c z:cplane) t0 t1 s0 s1 :=
    polar_product a b c (cmul (cmul (cmul a b) c) z) t0 t1 s0 s1.
  Theorem angular_product_factors a b c z t0 t1 s0 s1 :
    angular_product a b c z t0 t1 s0 s1 = angular_output a b c z t0 t1 s0 s1 (cnorm a) (cnorm b).
  Proof.
    apply quaternion_ext;
      cbv beta iota zeta delta
        [angular_product polar_product angular_output cpair cscale cmul cnorm qproduct re qi qj qk fst snd];
      let env:=constr:(fun n:nat=>match n with
        | O=>fst a | 1%nat=>snd a | 2%nat=>fst b | 3%nat=>snd b
        | 4%nat=>fst c | 5%nat=>snd c | 6%nat=>fst z | 7%nat=>snd z
        | 8%nat=>t0 | 9%nat=>t1 | 10%nat=>s0 | _=>s1 end) in certify_poly env.
  Qed.
  Theorem unit_phase_comparison a b c z (ua:cnorm a=1) (ub:cnorm b=1) t0 t1 s0 s1 :
    angular_product a b c z t0 t1 s0 s1 = angular_output a b c z t0 t1 s0 s1 1 1.
  Proof. rewrite angular_product_factors, ua, ub. reflexivity. Qed.

  Definition coordinate_phase a b c d :=
    cmul (cmul (cmul (cconj c) (cconj a)) d) (cconj b).
  Definition restore_phases (a b c:cplane) (p:quaternion) :=
    cpair (cmul (cscale (-1) (cmul a c)) (re p,qi p)) (cmul (cmul c b) (qj p,qk p)).
  Local Lemma coordinate_phase_recovers a b c d :
    cmul (cmul (cmul a b) c) (coordinate_phase a b c d) =
    cscale (cnorm a*cnorm b*cnorm c) d.
  Proof.
    apply path_prod;
      cbv beta iota zeta delta [coordinate_phase cscale cmul cnorm cconj fst snd];
      let env:=constr:(fun n:nat=>match n with
        | O=>fst a | 1%nat=>snd a | 2%nat=>fst b | 3%nat=>snd b
        | 4%nat=>fst c | 5%nat=>snd c | 6%nat=>fst d | _=>snd d end) in certify_poly env.
  Qed.

  (** For arbitrary four unit phases, the two functions applied to the
      universal diamond are multiplication by -ac and cb, respectively.
      The phase is ordered as in [phase_parameter] of the BR construction. *)
  Theorem four_phase_comparison a b c d (ua:cnorm a=1) (ub:cnorm b=1) (uc:cnorm c=1)
    t0 t1 s0 s1 :
    polar_product a b c d t0 t1 s0 s1 =
    restore_phases a b c (rational_diamond t0 t1 s0 s1 1
      (fst (coordinate_phase a b c d)) (snd (coordinate_phase a b c d))).
  Proof.
    pose (z:=coordinate_phase a b c d).
    assert (p: cmul (cmul (cmul a b) c) z=d).
    { unfold z. rewrite coordinate_phase_recovers, ua, ub, uc, !mult_1_l.
      destruct d as [u v]. unfold cscale; cbn. rewrite !mult_1_l. reflexivity. }
    refine (ap (fun v=>polar_product a b c v t0 t1 s0 s1) p^ @ _).
    refine (unit_phase_comparison a b c z ua ub t0 t1 s0 s1 @ _).
    rewrite rational_diamond_coords. unfold angular_output, restore_phases. cbn [re qi qj qk].
    rewrite !mult_1_l. reflexivity.
  Qed.
End Coordinates.
