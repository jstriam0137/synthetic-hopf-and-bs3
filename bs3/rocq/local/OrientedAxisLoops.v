Require BinaryOctahedral OctahedralAction.
From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
Require Import TorsorCoordinates TorsorFundamentalGroup RotationNormalGeneration WindingPushout.
Require OctahedralFrames RotationTorsors OctahedralOrbits.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Local Unset Universe Minimization ToSet.
Module OrientedAxisLoops.
Module R := RotationTorsors.RotationTorsors.
Module W := OctahedralFrames.OctahedralFrames.
Module M := OctahedralOrbits.OctahedralOrbits.
Module N := RotationNormalGeneration.RotationNormalGeneration.
Module O := OctahedralAction.OctahedralAction.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Local Definition pole : O.vertex := (O.z_axis,true).
Local Definition carry_to (v:O.vertex) : R.rotation :=
  let r:=M.transporter (fst v) M.main_diagonal in
  if @BinaryOctahedral.BinaryOctahedral.eqb Bool decidable_paths_bool (snd (R.act r pole)) (snd v) then r else R.compose r (R.quotient BinaryOctahedral.BinaryOctahedral.u).
Local Definition reaches (v:O.vertex) : R.act (carry_to v) pole=v.
Proof. destruct v as [j s]. destruct j as [[[[]|[]]|[]]|[]]; destruct s; reflexivity. Qed.
Local Definition chosen `{Funext} := R.vertices_at_origin^-1 pole.
Local Definition based_marks `{Funext} := {t:R.base & R.vertices t}.
Definition connected_marks `{Univalence} : IsConnected (Tr 0) based_marks.
Proof.
  apply isconnected_from_elim. intros X hx f. exists (f (R.origin;chosen)).
  intros [[t u] v]. revert v. strip_truncations. destruct u. intro v. apply ap. symmetry.
  pose (r:=carry_to (R.vertices_at_origin v)).
  refine (path_sigma R.vertices (R.origin;chosen) (R.origin;v) (torsor_turn R.rotation_group r) _).
  apply (equiv_inj R.vertices_at_origin).
  exact (R.vertex_monodromy r chosen @ ap (R.act r) (eisretr R.vertices_at_origin pole) @ reaches _).
Defined.
Local Definition fiber_connected `{Univalence}(T:R.base) : IsConnected (Tr 0) (W.frames_at T).
Proof.
  refine (@isconnected_sigma (Tr 0) (W.sphere T) _ (@isconnected_pred 0 _ (W.sphere_connected T)) _).
  intro x. exact (@isconnected_paths _ 0 _ (@isconnected_trunc _ 1 2 (W.sphere_connected T)) _ _).
Defined.
Definition oriented `{Univalence} := {w:W.octahedral_frames & R.vertices w.1}.
Definition oriented_connected `{Univalence} : IsConnected (Tr 0) oriented.
Proof.
  refine (@isconnected_equiv' (Tr 0) {m:based_marks & W.frames_at m.1} oriented _
    (@isconnected_sigma (Tr 0) based_marks _ connected_marks (fun m=>fiber_connected m.1))).
  snapply equiv_adjointify.
  - intros [[t s] f]. exact ((t;f);s).
  - intros [[t f] s]. exact ((t;s);f).
  - intros [[t f] s]. reflexivity.
  - intros [[t s] f]. reflexivity.
Defined.
Section LoopTest.
Context `{Univalence} (tangent:W.frames_at R.origin).
Local Definition w : W.octahedral_frames := (R.origin;tangent).
Local Definition m : oriented := (w;chosen).
Local Definition proj := @pr1 R.base W.frames_at.
Local Instance base_loops_set : IsHSet (R.origin=R.origin) := @istrunc_paths R.base 0 (torsors_one_type R.rotation_group) R.origin R.origin.
Local Definition q := grp_homo_compose (torsor_pi_read R.rotation_group) (WindingPushout.group_action_on_paths proj w).
Local Definition q_surj (a:R.rotation) : merely (hfiber q a).
Proof.
  pose (p := (torsor_loops R.rotation_group)^-1 a).
  pose (l := @isconnmap_ap_isconnmap _ (-1) _ _ proj (@conn_map_pr1 (Tr 0) _ _ fiber_connected) w w).
  refine (Trunc_functor (-1) _ (@center _ (l p))). intros [k h].
  exists (tr k). change (torsor_pi_read R.rotation_group (tr (ap proj k))=a).
  refine (ap (fun z=>torsor_pi_read R.rotation_group (tr z)) h @ _).
  exact (TorsorFundamentalGroup.carried R.rotation_group p mon_unit @ eisretr (torsor_loops R.rotation_group) a).
Defined.
Local Definition quarter_turn_fixes (p:R.origin=R.origin)
  (h:torsor_pi_read R.rotation_group (tr p)=N.quarter) : transport R.vertices p chosen=chosen.
Proof.
  pose (g:=R.inverse N.quarter).
  assert (u:@tr 0 _ p=tr (torsor_turn R.rotation_group g)).
  { apply (equiv_inj (equiv_groupisomorphism (torsor_pi_isom R.rotation_group))).
    refine (h @ _ @ (turn_is_inverse R.rotation_group g)^). exact (@grp_inv_inv R.rotation_group N.quarter)^. }
  pose (r:=@equiv_inj _ _ (@tr 0 (R.origin=R.origin)) (equiv_isequiv (equiv_tr 0 (R.origin=R.origin))) _ _ u).
  rewrite r. apply (equiv_inj R.vertices_at_origin).
  refine (R.vertex_monodromy g chosen @ ap (R.act g) (eisretr R.vertices_at_origin pole)
    @ _ @ (eisretr R.vertices_at_origin pole)^). reflexivity.
Defined.
Context {K:Group}(f:GroupHomomorphism (Pi1 [W.octahedral_frames,w]) K)
  (kill:forall p:m=m, f (tr (ap (@pr1 _ (fun u:W.octahedral_frames=>R.vertices u.1)) p))=mon_unit).
Local Definition fixed_kills (p:w=w) (e:transport R.vertices (ap proj p) chosen=chosen) : f (tr p)=mon_unit.
Proof.
  pose (h:=transport_compose R.vertices proj p chosen @ e).
  pose (u:=path_sigma (fun z=>R.vertices (proj z)) m m p h).
  exact (ap (fun k=>f (tr k)) (@ap_pr1_path_sigma _ _ m m p h)^ @ kill u).
Defined.
Definition oriented_stabilizer_normally_generates (x:Pi1 [W.octahedral_frames,w]) : f x=mon_unit.
Proof.
  refine (killing_lifts q q_surj f _ N.quarter N.quarter_normally_generates _ x).
  - simple refine (Trunc_ind _ _). intros p h. apply fixed_kills.
    assert (u:@tr 0 _ (ap proj p)=tr (idpath R.origin)).
    { apply (equiv_inj (equiv_groupisomorphism (torsor_pi_isom R.rotation_group))). exact h. }
    assert (r:ap proj p=1) by exact (@equiv_inj _ _ (@tr 0 (R.origin=R.origin)) (equiv_isequiv (equiv_tr 0 (R.origin=R.origin))) _ _ u).
    rewrite r. reflexivity.
  - simple refine (Trunc_ind _ _). intros p h. apply fixed_kills,quarter_turn_fixes. exact h.
Defined.
End LoopTest.
End OrientedAxisLoops.
