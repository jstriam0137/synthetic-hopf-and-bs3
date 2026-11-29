(** Extending a cell carried by a target region whose constant-section
    map is an equivalence. A functional relation on the boundary retains
    the specified computation on constant inputs for the next stage. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.CochainMatching.
Local Open Scope path_scope.

Section Extension.
  Context {X T B:Type} (unit:X <~> T) (boundary:T->B) (constant:X->B)
    (R:B->B->Type) (functional:forall v,Contr {w:B & R v w})
    (on_constants:forall x,R (constant x) (boundary (unit x)))
    (diagonal:forall x y,x=y->R (constant x) (constant y)).
  Local Definition collapse (x:X) :
    (boundary (unit x);on_constants x)=(constant x;diagonal x x 1)
      :> {w:B & R (constant x) w} :=
    @path_contr _ (functional (constant x)) _ _.
  Local Definition constant_cell (x:X) : {y:X & boundary (unit x)=constant y} :=
    (x;ap pr1 (collapse x)).
  Definition carrier_cell (s:T) : {y:X & boundary s=constant y} :=
    equiv_ind unit (fun t=>{y:X & boundary t=constant y}) constant_cell s.
  Definition carrier_cell_constant (x:X) :
    {p:x=(carrier_cell (unit x)).1 &
      transport_two R 1 (carrier_cell (unit x)).2 (on_constants x) =
        diagonal x (carrier_cell (unit x)).1 p}.
  Proof.
    unfold carrier_cell. rewrite equiv_ind_comp.
    exists 1. exact (Cochains.CochainMatching.second_transport R (on_constants x) _
      @ pr2_path (collapse x)).
  Defined.
  Definition normalized_cell :=
    {f:forall t:T,{y:X & boundary t=constant y} &
      forall x:X,{p:x=(f (unit x)).1 & transport_two R 1 (f (unit x)).2 (on_constants x)
        =diagonal x (f (unit x)).1 p}}.
  Definition unique_carrier_cell `{Funext} : Contr normalized_cell.
  Proof.
    pose (Z:=fun t:T=>{y:X & boundary t=constant y}).
    pose (W:=fun (x:X) (z:Z (unit x))=>{p:x=z.1 &
      transport_two R 1 z.2 (on_constants x)=diagonal x z.1 p}).
    pose (v:=@equiv_functor_forall _ T Z X (fun x=>Z (unit x)) unit _
      (fun _=>idmap) (fun _=>isequiv_idmap _)).
    assert (c:Contr (forall x,{z:Z (unit x) & W x z})).
    { snapply contr_forall. intro x. exact (cell_functional paths R 1 (on_constants x) constant
      (diagonal x) (contr_basedpaths x) (functional (constant x))). }
    refine (@contr_equiv' _ _ _ c).
    apply equiv_inverse. refine (@equiv_sig_coind X (fun x=>Z (unit x)) W oE _).
    exact (equiv_functor_sigma' (Q:=fun f=>forall x,W x (f x)) v (fun _=>equiv_idmap _)).
  Defined.
End Extension.
