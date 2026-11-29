(** Simultaneous reversal of the two join inputs in a packed BR diagram. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join.Core Spaces.Spheres.
From Octonionic Require Import BRDiagrams BRPinnedDiagram BRDiamondSymmetry
  JoinRec2Naturality JoinRec2Reversal.
Local Open Scope path_scope.

Definition reverse_inputs (s:br_diagram) : br_diagram.
Proof.
  refine (exist _ (fun k=>let '(t,(x,y)):=k in s.1
    ((match t with AC=>BD | BD=>AC | BC=>AD | AD=>BC end),(x,y))) _).
  exact (fun a b c d=>reverse_diamond (s.2 b a d c)).
Defined.

Definition rebase_polygon {X} {a b c d:X} {p p':a=b} {q q':c=d}
  {r r':a=c} {s s':b=d} (i:p=p') (j:q=q') (k:r=r') (l:s=s')
  (w:p@s=r@q) : p'@s'=r'@q'.
Proof. destruct i,j,k,l. exact w. Defined.

Local Definition three_pointwise `{Funext} {A B C:Type} {P:A->B->C->Type}
  (f g:forall a b c,P a b c) : f=g <~> (forall a b c, f a b c=g a b c) :=
    (equiv_functor_forall_id (fun a=>equiv_functor_forall_id (fun b=>
        equiv_apD10 _ (f a b) (g a b)) oE equiv_apD10 _ (f a) (g a)))
       oE equiv_apD10 _ f g.

Section Rebase.
  Context `{Funext} {A B C D P:Type}
    (ac:A->C->P) (ad:A->D->P) (bc:B->C->P) (bd:B->D->P).
  Local Definition fixed_fields :=
    { p:forall a c d,ac a c=ad a d & { q:forall b c d,bc b c=bd b d &
    { r:forall c a b,ac a c=bc b c & { s:forall d a b,ad a d=bd b d &
        forall a b c d,p a c d@s d a b=r c a b@q b c d }}}}.
  Local Definition include_fields (t:fixed_fields) := Build_Join2Data ac ad bc bd
    t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.
  Context
    (p p':forall a c d, ac a c=ad a d) (q q':forall b c d,bc b c=bd b d)
    (r r':forall c a b, ac a c=bc b c) (s s':forall d a b,ad a d=bd b d)
    (i:forall a c d,p a c d=p' a c d) (j:forall b c d,q b c d=q' b c d)
    (k:forall c a b,r c a b=r' c a b) (l:forall d a b,s d a b=s' d a b)
    (u:forall a b c d,p a c d@s d a b=r c a b@q b c d)
    (v:forall a b c d,p' a c d@s' d a b=r' c a b@q' b c d)
    (eq_cell:forall a b c d,rebase_polygon (i a c d) (j b c d) (k c a b) (l d a b)
          (u a b c d)=v a b c d).
  Local Definition rebase_join2_fields :
     (p;(q;(r;(s;u)))) = (p';(q';(r';(s';v)))) :> fixed_fields.
  Proof.
    revert v eq_cell. revert s' l. revert r' k. revert q' j. revert p' i.
    srapply (equiv_path_ind (three_pointwise p)). srapply (equiv_path_ind (three_pointwise q)).
    srapply (equiv_path_ind (three_pointwise r)). srapply (equiv_path_ind (three_pointwise s)).
    intros v0 eq. apply ap. apply ap. apply ap. apply ap.
    funext a b c d. exact (eq a b c d).
  Defined.
  Definition rebase_join2_data : Build_Join2Data ac ad bc bd p q r s u =
                                Build_Join2Data ac ad bc bd p' q' r' s' v
    := ap include_fields rebase_join2_fields.

  Local Definition field_beta_ac {v0 w0:fixed_fields} (g0:v0=w0) (a:A) (c:C)
    : ap (fun v=>jl_l v a c) (ap include_fields g0)^=1.
  Proof. destruct g0. reflexivity. Defined.
  Local Definition field_beta_ad {v0 w0:fixed_fields} (g0:v0=w0) (a:A) (d:D)
    : ap (fun v=>jl_r v a d) (ap include_fields g0)^=1.
  Proof. destruct g0. reflexivity. Defined.
  Local Definition field_beta_bc {v0 w0:fixed_fields} (g0:v0=w0) (b:B) (c:C)
    : ap (fun v=>jr_l v b c) (ap include_fields g0)^=1.
  Proof. destruct g0. reflexivity. Defined.
  Local Definition field_beta_bd {v0 w0:fixed_fields} (g0:v0=w0) (b:B) (d:D)
    : ap (fun v=>jr_r v b d) (ap include_fields g0)^=1.
  Proof. destruct g0. reflexivity. Defined.
End Rebase.

Local Definition reverse_packed_cell {X} {x x' y y':X}
    {p:x=y} {q:x'=y'} {r:x=y'} {s:x'=y} (d:PathSquare q p^ s r^)
    : rebase_polygon (inv_V r) 1 (inv_V p) 1 (reverse_polygon (sq_path^-1 d)^)
      = (sq_path^-1 (reverse_edges d))^.
Proof.
  revert x x' y y' p q r s d. srapply reverse_edges_ind. reflexivity.
Defined.

Definition swap_packed `{Funext} (d:br_diagram)
  : swap_join2 (data_of_diagram d) = data_of_diagram (reverse_inputs d).
Proof.
  destruct d as [labels fills]. unfold swap_join2, reverse_inputs, data_of_diagram.
  cbn beta iota zeta. srapply rebase_join2_data.
  - intros. apply inv_V.
  - reflexivity.
  - intros. apply inv_V.
  - reflexivity.
  - intros b a d c. exact (reverse_packed_cell (fills a b c d)).
Defined.

Definition evaluate_reverse_inputs `{Funext} (s:br_diagram)
  (x y:Join (Sphere 1) (Sphere 1))
  : evaluate_join2 (data_of_diagram (reverse_inputs s)) x y =
      evaluate_join2 (data_of_diagram s) (join_sym _ _ x) (join_sym _ _ y) :=
  ap (fun k=>evaluate_join2 k x y) (swap_packed s)^ @ (evaluate_join2_swap _ x y)^.

Local Ltac vertex_beta s lemma x y :=
  destruct s as [labels fills]; unfold evaluate_reverse_inputs;
  refine (concat_p1 _ @ _); unfold swap_packed, rebase_join2_data;
  cbn beta iota zeta; lazymatch goal with
  | |- context [ap (include_fields ?ac ?ad ?bc ?bd) ?eq0] =>
    exact (lemma _ _ _ _ _ ac ad bc bd _ _ eq0 x y)
  end.

Definition evaluate_reverse_inputs_ac `{Funext} (s:br_diagram) (a c:Sphere 1)
  : evaluate_reverse_inputs s (joinl a) (joinl c)=1.
Proof. vertex_beta s (@field_beta_ac) a c. Defined.
Definition evaluate_reverse_inputs_ad `{Funext} (s:br_diagram) (a d:Sphere 1)
  : evaluate_reverse_inputs s (joinl a) (joinr d)=1.
Proof. vertex_beta s (@field_beta_ad) a d. Defined.
Definition evaluate_reverse_inputs_bc `{Funext} (s:br_diagram) (b c:Sphere 1)
  : evaluate_reverse_inputs s (joinr b) (joinl c)=1.
Proof. vertex_beta s (@field_beta_bc) b c. Defined.
Definition evaluate_reverse_inputs_bd `{Funext} (s:br_diagram) (b d:Sphere 1)
  : evaluate_reverse_inputs s (joinr b) (joinr d)=1.
Proof. vertex_beta s (@field_beta_bd) b d. Defined.
