From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Colimits Require Import Pushout Colimit Colimit_Sigma Sequential.
From HoTT.Diagrams Require Import Diagram Sequence.
From HoTT.Homotopy Require Import Cofiber Join Suspension.
From HoTT.Spaces Require Import Spheres.
From HoTT.Spaces.Nat Require Import Core.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module QuaternionicProjectiveSpace.
Section Projective.
Context (B:pType).

(** Over b, a stage records a point of the join of n+1 copies of
    the path space from the basepoint to b. *)
Fixpoint homogeneous_coordinates (n:nat)(b:B) : Type :=
  match n with
  | O => point B=b
  | S k => Join (homogeneous_coordinates k b) (point B=b)
  end.
Definition HP (n:nat) := sig (homogeneous_coordinates n).
Fixpoint coordinate_point (n:nat) : homogeneous_coordinates n (point B) :=
  match n return homogeneous_coordinates n (point B) with
  | O=>idpath | S k=>joinl (coordinate_point k) end.
Definition HP_pointed (n:nat) : pType := [HP n,(point B;coordinate_point n)].
Definition inclusion (n:nat)(x:HP n) : HP n.+1 := (x.1;joinl x.2).
Definition pointed_inclusion n : HP_pointed n ->* HP_pointed n.+1 :=
  @Build_pMap _ _ (inclusion n) 1.
Definition classifier (n:nat)(x:HP n) : B := x.1.
Definition principal (n:nat)(x:HP n) := point B=classifier n x.
Definition total (n:nat) := sig (principal n).

(** A path from the basepoint trivializes the principal bundle.  Loop
    concatenation carries any chosen element of a fiber to every other
    element in a unique way, including all higher identifications. *)
Definition orbit (n:nat)(x:HP n)(u:principal n x) : loops B <~> principal n x :=
  equiv_concat_r u (point B).
Definition loop_action (n:nat)(x:HP n)(g:loops B)(u:principal n x) := g@u.
Definition free_transitive (n:nat)(x:HP n)(u v:principal n x) :
  Contr {g:loops B & loop_action n x g u=v} :=
  contr_map_isequiv (orbit n x u) v.

Definition total_coordinates (n:nat) : total n <~> homogeneous_coordinates n (point B).
Proof.
  refine (equiv_adjointify
    (fun z:total n=>transport (homogeneous_coordinates n) z.2^ z.1.2)
    (fun u=>((point B;u);1)) _ _).
  - reflexivity.
  - intros [[b u] p]. change (point B=b) in p. revert u. destruct p. reflexivity.
Defined.

Definition projection_fiber n (x:HP n) :
  hfiber (@pr1 (HP n) (principal n)) x <~> principal n x.
Proof.
  refine (equiv_adjointify
    (fun z:hfiber (@pr1 (HP n) (principal n)) x =>
      transport (principal n) z.2 z.1.2)
    (fun u=>((x;u);1)) _ _).
  - reflexivity.
  - intros [[y u] p]. cbn in p. destruct p. reflexivity.
Defined.

Definition zero : HP 0 <~> Unit := equiv_contr_unit.

Local Definition pairs n :
  {b:B & (homogeneous_coordinates n b * (point B=b))%type} <~> total n.
Proof.
  refine (@equiv_adjointify
     {b:B & (homogeneous_coordinates n b * (point B=b))%type} (total n)
     (fun z=>((z.1;fst z.2);snd z.2))
     (fun z:total n=>(z.1.1;(z.1.2,z.2))) _ _).
  - intros [[b u] p]. reflexivity.
  - intros [b [u p]]. reflexivity.
Defined.

(** Passing to the next stage attaches a cone on the total space
    along its bundle projection. *)
Definition successor n : HP n.+1 <~> Cofiber (@pr1 (HP n) (principal n)).
Proof.
  refine (_ oE equiv_sigma_pushout
    (fun b:B=>(homogeneous_coordinates n b*(point B=b))%type)
    (homogeneous_coordinates n) (fun b=>point B=b)
    (fun _=>fst) (fun _=>snd)).
  refine (equiv_pushout (pairs n) (equiv_idmap _) zero _ _).
  - intros [b [u p]]. reflexivity.
  - intros [b [u p]]. reflexivity.
Defined.

Definition successor_on_inclusion n (x:HP n) :
  successor n (inclusion n x) = cofib (@pr1 (HP n) (principal n)) x := 1.

Definition line_suspension : HP 1 <~> Susp (loops B).
Proof.
  refine (_ oE successor 0).
  exact (equiv_pushout (total_coordinates 0) zero (equiv_idmap Unit)
    (fun _=>1) (fun _=>1)).
Defined.

Context (quaternions:loops B <~>* psphere 3).

Local Definition coordinate_sphere n :
  homogeneous_coordinates n (point B) <~> Sphere ((3+n*4)%nat).
Proof.
  induction n as [|n smaller].
  - exact quaternions.
  - refine (equiv_join_sphere 4 (4+n*4)%nat oE _).
    exact (equiv_functor_join quaternions smaller oE equiv_join_sym' _ _).
Defined.

Definition sphere_total n : total n <~> Sphere ((3+n*4)%nat) :=
  coordinate_sphere n oE total_coordinates n.

Definition trivialize n (x:HP n)(u:principal n x) :
  [principal n x,u] <~>* psphere 3.
Proof.
  refine (quaternions o*E _).
  snapply Build_pEquiv'.
  - exact (equiv_concat_r u^ (point B)).
  - exact (concat_pV u).
Defined.
Definition line : HP 1 <~> Sphere 4.
Proof.
  refine (_ oE successor 0).
  exact (equiv_pushout (sphere_total 0) zero (equiv_idmap Unit)
    (fun _=>1) (fun _=>1)).
Defined.

(** The induced quaternionic Hopf projection and its attaching cofiber. *)
Definition hopf : Sphere 7 -> Sphere 4 :=
  line o (@pr1 (HP 1) (principal 1)) o (sphere_total 1)^-1.
Definition hopf_fiber (y:Sphere 4) : hfiber hopf y <~> principal 1 (line^-1 y).
Proof.
  refine (projection_fiber 1 (line^-1 y) oE _). symmetry.
  refine (@equiv_functor_hfiber2 _ _ _ _ (@pr1 (HP 1) (principal 1)) hopf
    (sphere_total 1) line _ (line^-1 y) y (eisretr line y)).
  intro z. exact (ap (line o (@pr1 (HP 1) (principal 1))) (eissect (sphere_total 1) z)^).
Defined.
Definition plane : HP 2 <~> Cofiber hopf.
Proof.
  refine (_ oE successor 1).
  refine (equiv_pushout (sphere_total 1) line (equiv_idmap Unit) _ (fun _=>1)).
  intro z. exact (ap (line o (@pr1 (HP 1) (principal 1))) (eissect (sphere_total 1) z)^).
Defined.

Section Infinite.
Context `{Univalence} (connected:IsConnected (Tr 0) B).
Definition merely_spherical n (x:HP n) : merely (principal n x <~> Sphere 3).
Proof.
  pose proof (@merely_path_is0connected _ B connected (point B) x.1) as w.
  strip_truncations. exact (tr (trivialize n x w : principal n x <~> Sphere 3)).
Defined.
Local Definition coordinate_sequence (b:B) :=
  Build_Sequence (fun n=>homogeneous_coordinates n b) (fun _=>joinl).
Definition projective_diagram := sigma_diagram coordinate_sequence.
Definition infinity := Colimit projective_diagram.
Definition into_infinity n (x:HP n) : infinity := @colim _ projective_diagram n x.
Definition into_infinity_inclusion n (x:HP n) :
  into_infinity n.+1 (inclusion n x) = into_infinity n x :=
  @colimp _ projective_diagram n (S n) idpath x.

Local Definition collapse_coordinates (b:B) : Contr (Colimit (coordinate_sequence b)).
Proof.
  pose proof (@merely_path_is0connected _ B connected (point B) b) as w.
  strip_truncations.
  pose (centers:=fun n=>match n return homogeneous_coordinates n b with
    | O=>w | S k=>joinr w end).
  exact (contr_colim_seq_into_prop (coordinate_sequence b) centers (fun n u=>(jglue u w)^)).
Defined.

Definition infinity_equiv : infinity <~> B.
Proof.
  refine (@equiv_sigma_contr B (fun b=>Colimit (coordinate_sequence b)) collapse_coordinates oE _).
  exact (colimit_unicity (iscolimit_colimit projective_diagram)
    (iscolimit_sigma coordinate_sequence (fun b=>iscolimit_colimit (coordinate_sequence b)))).
Defined.
Definition at_stage n (x:HP n) : infinity_equiv (into_infinity n x) = classifier n x := 1.
Definition infinity_pointed : pType := [infinity,into_infinity 0 (point (HP_pointed 0))].
Definition infinity_pequiv : infinity_pointed <~>* B :=
  Build_pEquiv' infinity_equiv (at_stage 0 (point (HP_pointed 0))).
End Infinite.
End Projective.
End QuaternionicProjectiveSpace.
