From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require Import ProjectivePlane UniversalAxis PolarAssembly.
Require MixedToNormalizedRays FlagCertificateComparison.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagComparisonFromCells.
Module G:=MixedToNormalizedRays.MixedToNormalizedRays.
Module F:=FlagCertificateComparison.FlagCertificateComparison.
Module M:=MarkedCoordinateMaps.MarkedCoordinateMaps.
Module R:=MarkedAngularReading.MarkedAngularReading.
Section Cells.
Universe i.
Context `{Univalence}{X:Set}(r:X->X)(src:Bool->X)(move:r(src true)=src false)(conn:IsConnected (Tr 1) X).
Context {T U:two_point_sets@{i Set Set Set}}(p:T=U)(e:T.1<~>U.1)
 (labels:FlagAngleTransport.FlagAngleTransport.labels_change p==e)
 (C:Set)(j:Join Bool U.1<~>C)(f:X<~>Join T.1 (Join Bool T.1))(g:X<~>Join U.1 (Join Bool U.1))
 (n:forall b,f(src b)=joinr(joinl b))(d:forall b,g(src b)=joinr(joinl b)).
Let sm:M.maps src (fun b=>@joinr T.1 (Join Bool T.1) (joinl b)):=(equiv_fun f;n).
Let dm:M.maps src (fun b=>@joinr U.1 (Join Bool U.1) (joinl b)):=(equiv_fun g;d).
Context (m:M.maps src (fun b=>@joinr U.1 C (j(joinl b))))(reading:R.read j m=dm).
Let k:=equiv_functor_join (equiv_idmap:Bool<~>Bool) e.
Let ax (q:M.maps src (fun b=>@joinr T.1 (Join Bool T.1) (joinl b))):=
 M.post (functor_join (idmap:Bool->Bool) (functor_join (idmap:T.1->T.1) e))
  (M.pull (@joinl Bool (Join T.1 T.1)) (equiv_trijoin_twist Bool T.1 T.1) q).
Let hx (q:M.maps src (fun b=>@joinr U.1 (Join Bool T.1) (joinl b))):=
 M.post (functor_join (idmap:Bool->Bool) (join_sym U.1 T.1))
  (M.pull (@joinl Bool (Join U.1 T.1)) (equiv_trijoin_twist Bool U.1 T.1) q).
Context (s_cell:M.maps src (fun b=>@joinr T.1 (Join Bool T.1) (joinl b)))
 (d_cell:M.maps src (fun b=>@joinr U.1 (Join Bool T.1) (joinl b)))
 (s_read:sm=s_cell)(d_read:R.read (j oE k) m=d_cell)(h:M.compare (ax s_cell) (hx d_cell)).
Let s_adjust:=ap ax s_read.
Let d_adjust:=ap hx d_read.
Let mix:=M.from_path (s_adjust @ M.to_path h @ d_adjust^).
Let comparison:=@G.homotopy H X src T U p e labels C j f g n d m reading.
Local Ltac align x y:=lazymatch x with ?f ?a=>lazymatch y with ?g ?b=>align f g;align a b|_=>idtac end
 | _=>first [constr_eq x y|is_const x;is_const y;unify x y|idtac] end.
Let supplied:ltac:(let t:=type of comparison in lazymatch t with ?Q->_=>exact Q end).
Proof. let h0:=type of mix in let g0:=match goal with |- ?v=>v end in
 let a:=eval cbv beta iota zeta delta [ax hx sm k] in h0 in
 let b:=eval cbv beta iota zeta delta [G.mixed] in g0 in align a b; exact mix.
Defined.
Let on_sphere:=comparison supplied.
Let at_rays:=@G.at_ray H X src T U p e labels C j f g n d m reading supplied.
Definition frames:=@F.compare H X r src move conn T U p f g on_sphere n d at_rays.
End Cells.
End FlagComparisonFromCells.
