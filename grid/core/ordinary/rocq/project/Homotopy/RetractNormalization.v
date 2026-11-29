(** Prescribe the value of a homotopy on a retract. The target has a
    uniform identification of its loop spaces, as happens for maps into
    a connected H-space. No truncation of the homotopy is required. *)
From HoTT Require Import Basics Types Pointed Homotopy.HSpace.Core.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Definition uniform_loops (T L:Type) := forall t:T,(t=t) <~> L.

Definition loops_of_equivalent_space {T U L:Type} (e:T<~>U) (ch:uniform_loops U L) :
  uniform_loops T L := fun t=>ch (e t) oE (equiv_ap e t t).

Definition loops_of_function_space `{Funext} (A:Type) {T L:Type} (ch:uniform_loops T L) :
  uniform_loops (A->T) (A->L) :=
  fun f=>equiv_functor_forall_id (fun a=>ch (f a)) oE equiv_apD10 (fun _:A=>T) f f.

Definition loops_of_translations (T:pType) (e:forall t:T,T <~>* [T,t]) :
  uniform_loops T (point T=point T) :=
  fun t=>(pointed_equiv_equiv (pequiv_fmap_iterated_loops 1 (e t)))^-1%equiv.

Section Normalize.
  Context {P D T L:Type} (c:P->D) (r:D->P) (retract:forall p,r (c p)=p)
    (ch:uniform_loops T L) (f g:D->T) (h:f==g) (v:forall p,f (c p)=g (c p)).
  Definition homotopy_on_retract (x:D) : f x=g x :=
    (ch (f x))^-1 (ch (f (c (r x))) (v (r x) @ (h (c (r x)))^)) @ h x.
  Definition homotopy_on_retract_beta p : homotopy_on_retract (c p)=v p.
  Proof.
    unfold homotopy_on_retract. rewrite (retract p),eissect.
    apply concat_pV_p.
  Defined.
End Normalize.

Definition prescribe_constants `{Funext} {Z P Q L T:Type} (z:Z + (Z->Empty))
  (ch:uniform_loops Q L) (e:(Z->Q) <~> T) (f g:(Z->P)->T) (h:f==g)
  (v:forall p,f (fun _=>p)=g (fun _=>p)) :
  {w:f==g & forall p,w (fun _=>p)=v p}.
Proof.
  destruct z as [z|no].
  - pose (ct:=fun p:P=>fun _:Z=>p). pose (ev:=fun t:Z->P=>t z).
    pose (loops:=loops_of_equivalent_space e^-1 (loops_of_function_space Z ch)).
    exact (homotopy_on_retract ct ev loops f g h v;
      homotopy_on_retract_beta ct ev (fun _=>1) loops f g h v).
  - assert (u:Contr (Z->Q)).
    { refine (Build_Contr _ (fun z=>Empty_rec (no z)) _). intro b.
      apply path_forall. intro z. exact (Empty_rec (no z)). }
    assert (t:Contr T) by exact (@contr_equiv' _ _ e u).
    exists h. intro p. apply path_ishprop.
Defined.
