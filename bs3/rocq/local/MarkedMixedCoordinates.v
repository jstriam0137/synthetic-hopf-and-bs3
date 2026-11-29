From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require MarkedJoinChanges MarkedAngularReading.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedMixedCoordinates.
Module M:=MarkedCoordinateMaps.MarkedCoordinateMaps.
Module J:=MarkedJoinChanges.MarkedJoinChanges.
Module R:=MarkedAngularReading.MarkedAngularReading.
Local Ltac align x y:=lazymatch x with ?f ?a=>lazymatch y with ?k ?b=>align f k;align a b|_=>idtac end
 | _=>first [constr_eq x y|is_const x;is_const y;unify x y|idtac] end.
Section Diagonal.
Context `{Univalence}{X A:Type}{src:Bool->X}.
Definition diagonal_change : forall (D:Type)(e:A<~>D)(C:Type)(j:Join Bool D<~>C)
 (m:M.maps src (fun b=>@joinr D C (j(joinl b)))),
 M.post (functor_join (idmap:Bool->Bool) (functor_join e (idmap:D->D)))
 (M.post (functor_join (idmap:Bool->Bool) (join_sym D A))
 (M.pull (@joinl Bool (Join D A)) (equiv_trijoin_twist Bool D A)
 (R.read (j oE equiv_functor_join (equiv_idmap:Bool<~>Bool) e) m)))
 =
 M.pull (@joinl Bool (Join D D)) (equiv_functor_join (equiv_idmap:Bool<~>Bool) (equiv_join_sym D D))
 (M.pull (@joinl Bool (Join D D)) (equiv_trijoin_twist Bool D D) (R.read j m)).
Proof.
 snapply equiv_induction. intros C j m.
 lazymatch goal with |- ?rename (?swap (?twist ?marked)) = _ =>
 pose (post_labels:=rename); pose (post_swap:=swap); pose (in_coordinates:=twist); pose (m1:=marked) end.
 pose (m0:=R.read j m).
 pose (reading:=@R.compose _ X A A A C src (equiv_idmap A) j m @ @J.right _ X A A src m0).
 pose (q:=@J.left _ X A A src (post_swap(in_coordinates m1))).
 pose (s:=ap (fun v=>post_swap(in_coordinates v)) reading).
 pose (t:=@J.switch _ X A src (in_coordinates m0)).
 Local Opaque M.post M.pull equiv_trijoin_twist R.read.
 let qT:=type of q in let sT:=type of s in let tT:=type of t in
 let norm x:=eval cbv beta iota zeta delta [post_labels post_swap in_coordinates m1 m0 J.nested equiv_idmap equiv_fun] in x in
 lazymatch qT with _ = ?x=>lazymatch sT with ?y = ?y'=>lazymatch tT with ?z = _=>
 let xx:=norm x in let yy:=norm y in align xx yy;
 let yy':=norm y' in let zz:=norm z in align yy' zz end end end.
 pose (qs:=q @ s).
 pose (out:=qs @ t).
 let h:=type of out in let g:=match goal with |- ?g=>g end in
 let u:=eval cbv beta iota zeta delta [post_labels post_swap in_coordinates m1 m0 J.nested equiv_idmap equiv_fun] in h in
 let v:=eval cbv beta iota zeta delta [equiv_idmap equiv_fun] in g in align u v.
 exact out.
Defined.
End Diagonal.

Section Comparison.
Context `{Univalence}{X A D C:Type}{src:Bool->X}(e:A<~>D)(j:Join Bool D<~>C)
 (s:M.maps src (fun b=>@joinr A (Join Bool A) (joinl b)))
 (t:M.maps src (fun b=>@joinr D C (j(joinl b)))).
Let k:=equiv_functor_join (equiv_idmap:Bool<~>Bool) e.
Let ax:=M.post (functor_join (idmap:Bool->Bool) (functor_join (idmap:A->A) e))
 (M.pull (@joinl Bool (Join A A)) (equiv_trijoin_twist Bool A A) s).
Let dg:=M.post (functor_join (idmap:Bool->Bool) (join_sym D A))
 (M.pull (@joinl Bool (Join D A)) (equiv_trijoin_twist Bool D A) (R.read (j oE k) t)).
Context (p:A->D)(labels:p==e)(h:M.compare ax dg).
Let rel:=functor_join (idmap:Bool->Bool) (functor_join e (idmap:D->D)).
Let turn:=equiv_trijoin_twist Bool D D.
Let rechart (v:A->D):=M.pull (@joinl Bool (Join D D)) turn (M.post (functor_join v (functor_join (idmap:Bool->Bool) v)) s).
Let one:=ap rechart (path_forall p e labels).
Let two:=@J.square_change H X A src D e s.
Let three:=ap (@M.post X (Join Bool (Join A D)) (Join Bool (Join D D)) src (@joinl Bool (Join A D)) rel)
 (@M.to_path _ _ _ _ _ ax dg h).
Let four:=@diagonal_change H X A src D e C j t.
Local Opaque M.post M.pull R.read equiv_trijoin_twist.
Local Ltac paste a b:=let s:=type of a in let t:=type of b in
 lazymatch s with _ = ?target=>lazymatch t with ?source = _=>
 let norm v:=eval cbv beta iota zeta delta [ax dg turn rel rechart k] in v in
 let u:=norm target in let v:=norm source in align u v; exact (a @ b) end end.
Let first:=ltac:(paste one two).
Let second:=ltac:(paste first three).
Let total:=ltac:(paste second four).
Definition compare:=M.from_path total.
End Comparison.
End MarkedMixedCoordinates.
