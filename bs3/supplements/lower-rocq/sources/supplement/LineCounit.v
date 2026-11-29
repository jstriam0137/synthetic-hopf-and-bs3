From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Colimits Require Import Pushout.
From HoTT.Homotopy Require Import Cofiber Join Suspension.
From HoTT.Spaces Require Import Spheres.
Require QuaternionicProjectiveSpace.
Module P := QuaternionicProjectiveSpace.QuaternionicProjectiveSpace.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Section Line.
  Context (B:pType).
  Local Definition coordinate (b:B) := point B=b.
  Local Definition pair (b:B) := (coordinate b * coordinate b)%type.
  Local Definition pack b : Join (coordinate b) (coordinate b) -> P.HP B 1 := fun w=>(b;w).
  Local Definition distribute : P.HP B 1 <~> _ :=
    equiv_sigma_pushout pair coordinate coordinate (fun _=>fst) (fun _=>snd).
  Local Definition attach : Pushout (functor_sigma idmap (fun b:B => @fst (coordinate b) (coordinate b)))
    (functor_sigma idmap (fun b:B => @snd (coordinate b) (coordinate b))) <~> Cofiber (@pr1 (P.HP B 0) (P.principal B 0)).
  Proof. refine (equiv_pushout (P.pairs B 0) (equiv_idmap _) (P.zero B) _ _);
    intros [b [u p]]; reflexivity. Defined.
  Local Definition collapse : Cofiber (@pr1 (P.HP B 0) (P.principal B 0)) <~> Susp (loops B).
  Proof. refine (equiv_pushout (P.total_coordinates B 0) (P.zero B) (equiv_idmap Unit) _ _);
    intro; reflexivity. Defined.
  (** Fubini for the fibrewise pushout preserves its actual gluing path. *)
  Local Definition glued (b:B)(p q:coordinate b) :
    ap (distribute o pack b) (jglue p q) = pglue (b;(p,q)).
  Proof. refine (ap_compose (pack b) distribute (jglue p q) @ _).
    refine (ap (ap distribute) (ap_exist _ b _ _ (jglue p q)) @ _).
    exact (@Pushout.esp1_beta_pglue B pair coordinate coordinate (fun _=>fst) (fun _=>snd) b (p,q)). Defined.
  Definition line_glue (b:B)(p q:coordinate b) :
    ap (P.line_suspension B o pack b) (jglue p q)
     = merid (transport coordinate q^ p).
  Proof.
    change (ap (collapse o (attach o (distribute o pack b))) (jglue p q) = merid (transport coordinate q^ p)).
    rewrite (ap_compose (attach o (distribute o pack b)) collapse).
    rewrite (ap_compose (distribute o pack b) attach).
    rewrite glued.
    unfold attach.
    refine (ap (ap collapse) (@equiv_pushout_pglue _ _ _ 
      (functor_sigma idmap (fun b : B => @fst (coordinate b) (coordinate b)))
      (functor_sigma idmap (fun b : B => @snd (coordinate b) (coordinate b)))
      _ _ _ (@pr1 (P.HP B 0) (P.principal B 0)) (const_tt _)
      (P.pairs B 0) (equiv_idmap _) (P.zero B) (fun _=>idpath) (fun _=>idpath) (b;(p,q))) @ _).
    cbn beta. rewrite concat_1p, concat_p1.
    unfold collapse.
    refine (@equiv_pushout_pglue _ _ _ (@pr1 (P.HP B 0) (P.principal B 0)) (const_tt _)
      _ _ _ (const_tt _) (const_tt _) (P.total_coordinates B 0) (P.zero B)
      (equiv_idmap Unit) (fun _=>idpath) (fun _=>idpath) _ @ _).
    cbn beta. rewrite concat_1p, concat_p1. reflexivity.
  Defined.
  (** The two legs over b carry their marked paths from the basepoint to b. *)
  Definition classifier_counit (z:P.HP B 1) :
    loop_susp_counit B (P.line_suspension B z) = P.classifier B 1 z.
  Proof.
    destruct z as [b t]. revert t.
    refine (Pushout_ind (fun t=>loop_susp_counit B (P.line_suspension B (pack b t)) = b)
      (fun p=>p) (fun q=>q) _).
    intros [p q].
    pose (r:= ap_compose (P.line_suspension B o pack b) (loop_susp_counit B) (jglue p q)
        @ ap (ap (loop_susp_counit B)) (line_glue b p q)
        @ @Susp_rec_beta_merid _ _ (point B) (point B) idmap (transport coordinate q^ p)).
    refine (transport_paths_Fl (jglue p q) p @ _).
    rewrite r. destruct q. cbn. apply concat_Vp.
  Defined.
End Line.

Definition suspend_equiv {X Y : Type} (e : X <~> Y) : Susp X <~> Susp Y.
Proof. exact (equiv_pushout e (equiv_idmap Unit) (equiv_idmap Unit) (fun _=>1) (fun _=>1)). Defined.

Definition suspend_equiv_meridian {X Y : Type} (e : X <~> Y) (x:X) :
  ap (suspend_equiv e) (merid x) = merid (e x).
Proof.
  refine (@equiv_pushout_pglue _ _ _ (const_tt X) (const_tt X) _ _ _
    (const_tt Y) (const_tt Y) e (equiv_idmap Unit) (equiv_idmap Unit)
    (fun _=>idpath) (fun _=>idpath) x @ _).
  cbn beta. rewrite concat_1p, concat_p1. reflexivity.
Defined.

Section Counit.
  Context (B:pType) {W:Type} (e:loops B <~> W) (k:Susp W -> B)
          (north:k North = point B) (south:k South = point B)
          (chart:forall t, ap k (merid t) @ south = north @ e^-1 t).
  Definition suspend_counit : k o suspend_equiv e == loop_susp_counit B.
  Proof.
    refine (Susp_ind_FlFr _ _ north south _).
    intro p. refine (whiskerR (ap_compose (suspend_equiv e) k (merid p)
       @ ap (ap k) (suspend_equiv_meridian e p)) south @ _).
    refine (chart (e p) @ whiskerL north (eissect e p @ _)).
    exact (@Susp_rec_beta_merid _ _ (point B) (point B) idmap p)^.
  Defined.

  Definition classify_line (x:P.HP B 1) :
    k (suspend_equiv e (P.line_suspension B x)) = P.classifier B 1 x :=
    suspend_counit (P.line_suspension B x) @ classifier_counit B x.
End Counit.


