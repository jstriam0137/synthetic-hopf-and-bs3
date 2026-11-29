(** Move a complex phase between the two arguments of the BR product.
    We transport the chosen diamond, including the four endpoint
    identifications used in the original construction. *)
From HoTT Require Import Basics Types Pointed Cubical.DPath Cubical.PathSquare
  Homotopy.Suspension Homotopy.Join.Core Homotopy.HSpaceS1 Homotopy.CayleyDickson
  Spaces.Spheres.
From Octonionic Require Import QuaternionicImaginaroid BRDiamond BRDiamondNaturality BRPhases.
Local Open Scope path_scope.

Definition four_corners (A B : Type) := ((A * A) * (B * B))%type.
Definition corner_diamond {A B : Type} (s : four_corners A B)
  := Diamond (fst (fst s)) (snd (fst s)) (fst (snd s)) (snd (snd s)).

Section Balance.
  Context `{Univalence}.
  Local Notation C := (Sphere 1).
  Local Notation m := sgop_s1.
  Local Notation j := (conjugate_susp (Sphere 0) (susp_neg Empty)).
  Local Notation n := (negate_susp (Sphere 0) (susp_neg Empty)).
  Local Notation K := (four_corners C C).
  Local Definition recipe := (C * ((C -> C) * (C -> C)))%type.
  Local Definition endpoints (s : recipe) : K :=
    let '(z,(f,g)) := s in ((f South, f z), (g North, g z)).
  Local Definition normalized (s : recipe) : corner_diamond (endpoints s) :=
    match s as t return corner_diamond (endpoints t) with
    | (z,(f,g)) => diamond_map f g (br_diamond (Sphere 0) z)
    end.
  Local Definition br_recipe (a b c d : C) : recipe :=
    (phase_parameter circle_imaginaroid a b c d,
      (diamond_first m n a c, diamond_second m b c)).
  Definition middle_recipe_path (v a b c d : C)
    : br_recipe (m a v) (m v b) c d = br_recipe a b (m v c) (m (j v) d).
  Proof.
    apply path_prod'.
    - exact (br_phase_balance v a b c d).
    - apply path_prod'.
      + exact (path_forall _ _
          (first_balance m n associative_sgop_s1 v a c)).
      + exact (path_forall _ _
          (second_balance m associative_sgop_s1 commutative_sgop_s1 v b c)).
  Defined.

  Definition br_corners (a b c d : C) : K :=
    ((m a c, m (n d) (j b)), (m c b, m (j a) d)).
  Local Definition attach (a b c d : C)
    : endpoints (br_recipe a b c d) = br_corners a b c d :=
    path_prod' (path_prod' (lemma1 circle_imaginaroid a c)
      (lemma2 circle_imaginaroid associative_sgop_s1 a b c d))
      (path_prod' (lemma3 circle_imaginaroid b c)
        (lemma4 circle_imaginaroid associative_sgop_s1 a b c d)).
  Definition br_corner_square (a b c d : C) : corner_diamond (br_corners a b c d)
    := transport corner_diamond (attach a b c d) (normalized (br_recipe a b c d)).
  Definition move_middle_corners (v a b c d : C)
    : br_corners (m a v) (m v b) c d = br_corners a b (m v c) (m (j v) d)
    := (attach (m a v) (m v b) c d)^ @
       ap endpoints (middle_recipe_path v a b c d) @ attach a b (m v c) (m (j v) d).

  Local Definition transport_rebased {S T : Type} (f : S -> T) (P : T -> Type)
    (w : forall x, P (f x)) {x y : S} (p : x=y) {t u:T} (q:f x=t) (r:f y=u)
    : transport P (q^ @ ap f p @ r) (transport P q (w x)) = transport P r (w y).
  Proof. destruct p, q, r. reflexivity. Defined.

  Definition br_middle_square (v a b c d : C)
    : transport corner_diamond (move_middle_corners v a b c d)
        (br_corner_square (m a v) (m v b) c d)
      = br_corner_square a b (m v c) (m (j v) d)
    := transport_rebased endpoints corner_diamond normalized (middle_recipe_path v a b c d)
         (attach (m a v) (m v b) c d) (attach a b (m v c) (m (j v) d)).
End Balance.
