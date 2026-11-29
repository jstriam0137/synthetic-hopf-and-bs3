From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Classes.interfaces Require Import canonical_names.
From HoTT.Homotopy Require Import CayleyDickson HSpace Hopf Join Suspension.
From HoTT.Spaces Require Import Spheres.
Require OctonionicReflection.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

Module OctonionicHopf.

Section QuaternionicImaginaries.
  Context {B:pType} (e:psphere 3 <~>* loops B) (m:IsHSpace (psphere 3)).
  Let mul:=@hspace_op _ m.
  Context (product:forall x y,e(mul x y)=e x @ e y).
  Let reflect:Negate (Sphere 2):=susp_neg (Sphere 1).
  Let conjugate:=conjugate_susp (Sphere 2) reflect.
  Let negative:=negate_susp (Sphere 2) reflect.

  Definition conjugation (x:Sphere 3):e(conjugate x)=(e x)^:=
    ap e (susp_neg_stable (Sphere 1) x) @
    OctonionicReflection.OctonionicReflection.suspension_inversion
      (@North (Sphere 1)) (point B) e (point_eq e) x.

  Definition negation (x:Sphere 3):negative x=x:=
    ap (susp_neg (Sphere 2)) (susp_neg_stable (Sphere 1) x) @ susp_neg_inv (Sphere 2) x.

  Definition imaginaries:CayleyDicksonImaginaroid (Sphere 2).
  Proof.
    snapply Build_CayleyDicksonImaginaroid.
    - exact reflect.
    - exact (susp_neg_inv (Sphere 1)).
    - exact m.
    - intros x y. exact (ap (mul x) (negation y) @ (negation (mul x y))^).
    - intro x. apply (equiv_inj (pointed_equiv_equiv e)).
      exact (product (conjugate x) x @ whiskerR (conjugation x) (e x)
        @ concat_Vp _ @ (point_eq e)^).
    - intros x y. apply (equiv_inj (pointed_equiv_equiv e)).
      refine (conjugation (mul x y) @ ap inverse (product x y) @ inv_pp _ _ @ _).
      exact ((conjugation y)^ @@ (conjugation x)^ @ (product (conjugate y) (conjugate x))^).
  Defined.

  Context (assoc:Associative mul).
  Definition unit_octonions:IsHSpace (psphere 7).
  Proof.
    pose (j:=@hspace_cdi_susp_assoc (Sphere 2) imaginaries assoc).
    assert (coord:pjoin (psphere 3) (psphere 3) <~>* psphere 7).
    { snapply Build_pEquiv'; [exact (equiv_join_sphere 4 4)|reflexivity]. }
    exact (@ishspace_equiv_hspace _ _ j coord^-1*).
  Defined.
End QuaternionicImaginaries.

Section Fibration.
  Context `{Univalence} {B:pType} (e:psphere 3 <~>* loops B) (m:IsHSpace(psphere 3))
    (product:forall x y,e(@hspace_op _ m x y)=e x @ e y)
    (assoc:Associative (@hspace_op _ m)).
  Local Instance octonion_hspace:IsHSpace (psphere 7):=unit_octonions e m product assoc.

  Definition family:pFam (psphere 8):=hopf_construction (psphere 7).
  Definition base_fiber:[family North, dpoint family] <~>* psphere 7:=pequiv_pmap_idmap.

  Definition total:psigma family <~>* psphere 15.
  Proof.
    refine (_ o*E pequiv_hopf_total_join (psphere 7)).
    snapply Build_pEquiv'; [exact (equiv_join_sphere 8 8)|reflexivity].
  Defined.

  Local Definition forget:psigma family ->* psphere 8:=Build_pMap pr1 1.
  Definition projection:psphere 15 ->* psphere 8:=forget o* total^-1*.

  Definition fiber:pfiber projection <~>* psphere 7.
  Proof.
    refine (_ o*E @pequiv_pfiber _ _ _ _ projection forget total^-1* pequiv_pmap_idmap (pmap_postcompose_idmap _)).
    snapply Build_pEquiv'; [exact (hfiber_fibration North family)^-1%equiv|reflexivity].
  Defined.
  Definition inclusion:psphere 7 ->* psphere 15:=pfib projection o* fiber^-1*.
End Fibration.
End OctonionicHopf.
