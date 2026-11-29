(** Functoriality of the normalized Buchholtz--Rijke square. *)
From HoTT Require Import Basics Types Cubical.DPath Cubical.PathSquare
  Homotopy.Suspension Homotopy.Join.Core Homotopy.Join.JoinSusp Spaces.Spheres.
From Octonionic Require Import BRDiamond.
Local Open Scope path_scope.

Section SquareMap.
  Context {X Y : Type} (f : X -> Y).

  (** A diamond uses two of its four edges in reverse. *)
  Definition map_oriented_square {x x' y y' : X}
    {p:x=y} {q:x'=y'} {r:x=y'} {s:x'=y}
    {p':f x=f y} {q':f x'=f y'} {r':f x=f y'} {s':f x'=f y}
    (bp:ap f p=p') (bq:ap f q=q') (br:ap f r=r') (bs:ap f s=s')
    (d:PathSquare p q^ r s^) : PathSquare p' q'^ r' s'^
    := sq_GGGG bp (ap_V f q @ ap inverse bq) br
        (ap_V f s @ ap inverse bs) (sq_ap f d).

  Definition map_vertical_cap {x x' y : X} {p:x=y} {q:x'=y}
    {p':f x=f y} {q':f x'=f y} (bp:ap f p=p') (bq:ap f q=q')
    : map_oriented_square bp bq bp bq (sq_path 1) = sq_path 1.
  Proof. destruct bp, bq, p, q. reflexivity. Defined.

  Definition map_horizontal_cap {x y y' : X} {p:x=y} {q:x=y'}
    {p':f x=f y} {q':f x=f y'} (bp:ap f p=p') (bq:ap f q=q')
    : map_oriented_square bp bq bq bp
        (sq_path (concat_pV p @ (concat_pV q)^))
       = sq_path (concat_pV p' @ (concat_pV q')^).
  Proof. destruct bp, bq, p, q. reflexivity. Defined.

  Definition cap_switch {x y : X} (p:x=y)
    : sq_path (idpath (p @ p^)) = sq_path (concat_pV p @ (concat_pV p)^)
    := (ap sq_path (concat_pV (concat_pV p)))^.

  Definition map_cap_switch {x y : X} {p:x=y} {p':f x=f y}
    (bp:ap f p=p')
    : (map_vertical_cap bp bp)^ @
        ap (map_oriented_square bp bp bp bp) (cap_switch p)
        @ map_horizontal_cap bp bp = (ap sq_path (concat_pV (concat_pV p')))^.
  Proof. destruct bp, p. reflexivity. Defined.
End SquareMap.

Definition diamond_map {A B C D : Type} (f:A->C) (g:B->D)
  {a a':A} {b b':B} : Diamond a a' b b' -> Diamond (f a) (f a') (g b) (g b')
  := map_oriented_square (functor_join f g)
    (functor_join_beta_jglue f g a b) (functor_join_beta_jglue f g a' b')
    (functor_join_beta_jglue f g a b') (functor_join_beta_jglue f g a' b).

Definition diamond_map_v {A B C D : Type} (f:A->C) (g:B->D)
  (a a':A) (b:B)
  : diamond_map f g (diamond_v_sq a a' (idpath b))
    = diamond_v_sq (f a) (f a') (idpath (g b))
  := map_vertical_cap (functor_join f g)
       (functor_join_beta_jglue f g a b) (functor_join_beta_jglue f g a' b).

Definition diamond_map_h {A B C D : Type} (f:A->C) (g:B->D)
  (a:A) (b b':B)
  : diamond_map f g (diamond_h_sq b b' (idpath a))
    = diamond_h_sq (g b) (g b') (idpath (f a))
  := map_horizontal_cap (functor_join f g)
       (functor_join_beta_jglue f g a b) (functor_join_beta_jglue f g a b').

Definition map_fiber_path {I J} (u:I->J) {P:I->Type} {Q:J->Type}
  (m:forall i, P i -> Q (u i)) {i j:I} (p:i=j) {v:P i} {w:P j}
  (d:DPath P p v w) : DPath Q (ap u p) (m i v) (m j w).
Proof. destruct p. exact (ap (m i) d). Defined.

Definition change_fiber_endpoints {I} {P:I->Type} {i j:I} {p:i=j}
  {v v':P i} {w w':P j} (left:v=v') (right:w=w')
  (d:DPath P p v w) : DPath P p v' w'.
Proof. destruct p. exact (left^ @ d @ right). Defined.

Definition diamond_map_twist {A B:Type} (f:A->B) {a a':A} (p:a=a')
  : change_fiber_endpoints (P:=fun y=>Diamond (f a') y (f a) y)
      (diamond_map_v f f a' a a) (diamond_map_h f f a' a a')
      (map_fiber_path f (fun z=> @diamond_map _ _ _ _ f f a' z a z)
          p (diamond_twist p)) = diamond_twist (ap f p).
Proof.
  destruct p. exact (map_cap_switch (functor_join f f)
      (functor_join_beta_jglue f f a a)).
Defined.

Definition compare_fiber_paths {I J} (u:I->J) {P:I->Type} {Q:J->Type}
  (m:forall i, P i -> Q (u i)) (d:forall i,P i) (k:forall j,Q j)
  {i j:I} (p:i=j) (left:m i (d i)=k (u i)) (right:m j (d j)=k (u j))
  (h: change_fiber_endpoints left right (map_fiber_path u m p (apD d p))
       = apD k (ap u p))
  : DPath (fun t=>m t (d t)=k(u t)) p left right.
Proof.
  destruct p. apply (cancelL left^).
  exact (concat_Vp left @ h^ @ ap (fun w=>w @ right) (concat_p1 left^)).
Defined.

Definition br_diamond_beta {A : Type} (a:A)
  : apD (br_diamond A) (merid a) = diamond_twist (merid a)
  := Susp_ind_beta_merid _ _ _ _ a.

(** Both inclusions of a closed semicircle preserve the entire normalized
    filler, endpoints and the chosen comparison between its two contractions. *)
Definition br_diamond_natural {A B : Type} (f:A->B) (z:Susp A)
  : diamond_map (functor_susp f) (functor_susp f) (br_diamond A z)
     = br_diamond B (functor_susp f z).
Proof.
  revert z. refine (Susp_ind (fun z=>diamond_map (functor_susp f) (functor_susp f)
       (br_diamond A z) = br_diamond B (functor_susp f z))
       (diamond_map_v (functor_susp f) (functor_susp f) South North North)
       (diamond_map_h (functor_susp f) (functor_susp f) South North South) _).
    intro a. refine (compare_fiber_paths (functor_susp f)
       (fun z=> @diamond_map _ _ _ _ (functor_susp f) (functor_susp f) South z North z)
       (br_diamond A) (br_diamond B) (merid a) _ _ _).
    rewrite br_diamond_beta.
    refine (diamond_map_twist (functor_susp f) (merid a) @ _).
    rewrite functor_susp_beta_merid. symmetry. apply br_diamond_beta.
Defined.

Definition chamber_interval := Susp Unit.
Definition chamber_inclusion {A:Type} (a:A) : chamber_interval -> Susp A
  := functor_susp (fun _:Unit => a).

Definition diamond_family (A:Type) (z:Susp A) := Diamond South z North z.
Definition north_cap (A:Type) : diamond_family A North := diamond_v_sq South North 1.
Definition south_cap (A:Type) : diamond_family A South := diamond_h_sq North South 1.

(** A chamber cube is an entire family of squares along the semicircle.
    Its contained face is the join of two closed semicircles. *)
Definition ChamberCube := DPath (diamond_family Unit) (merid tt)
  (north_cap Unit) (south_cap Unit).

Definition canonical_chamber_cube : ChamberCube := diamond_twist (merid tt).

Definition chamber_cube_unique (c:ChamberCube) : c = canonical_chamber_cube.
Proof.
  apply path_ishprop.
Defined.

Definition include_chamber_cube {A:Type} (a:A) (c:ChamberCube)
  : DPath (diamond_family A) (merid a) (north_cap A) (south_cap A).
Proof.
  refine (transport (fun p=> DPath (diamond_family A) p (north_cap A) (south_cap A))
      (functor_susp_beta_merid (fun _:Unit=>a) tt) _).
  refine (change_fiber_endpoints (P:=diamond_family A)
    (diamond_map_v (chamber_inclusion a) (chamber_inclusion a) South North North)
    (diamond_map_h (chamber_inclusion a) (chamber_inclusion a) South North South) _).
  exact (map_fiber_path (chamber_inclusion a)
    (fun z=> @diamond_map _ _ _ _ (chamber_inclusion a) (chamber_inclusion a)
         South z North z) (merid tt) c).
Defined.

Definition include_chamber_cube_is_twist {A:Type} (a:A) (c:ChamberCube)
  : include_chamber_cube a c = diamond_twist (merid a).
Proof.
  rewrite (chamber_cube_unique c). unfold include_chamber_cube, canonical_chamber_cube.
  refine (ap (transport (fun p=> DPath (diamond_family A) p (north_cap A) (south_cap A))
       (functor_susp_beta_merid (fun _:Unit=>a) tt))
       (diamond_map_twist (chamber_inclusion a) (merid tt)) @ _).
  exact (apD (fun p:@North A = South => diamond_twist p)
         (functor_susp_beta_merid (fun _:Unit=>a) tt)).
Defined.

Definition chambered_diamond {A:Type} (cubes:A->ChamberCube) : NormalizedDiamond A
  := Susp_ind (diamond_family A) (north_cap A) (south_cap A)
       (fun a=>include_chamber_cube a (cubes a)).

Definition chambered_diamond_is_br `{Funext} {A:Type} (cubes:A->ChamberCube)
  : chambered_diamond cubes = br_diamond A
  := ap (Susp_ind (diamond_family A) (north_cap A) (south_cap A))
       (path_forall _ _ (fun a=>include_chamber_cube_is_twist a (cubes a))).

(** The two angular chambers meet along a copy of S0*S0. Every fixed
    boundary in this circle has at most one square. Thus a lifted endpoint
    admits a canonical comparison to the caps above. *)
Definition seam_square_unique `{Univalence} (a a' b b':Sphere 0)
  (u v:Diamond a a' b b') : u=v.
Proof.
  assert (one : IsTrunc 1 (Join (Sphere 0) (Sphere 0))).
  { exact (istrunc_equiv_istrunc (Sphere 1) (equiv_join_sphere 1 1)^-1). }
  unfold Diamond in *. apply path_ishprop.
Defined.

Definition seam_into_chamber : Sphere 0 -> chamber_interval
  := functor_susp (fun e:Empty => match e with end).

Definition chamber_cube_from_seam `{Univalence}
  (n:diamond_family Empty North) (s:diamond_family Empty South)
  (r:DPath (diamond_family Unit) (merid tt)
       (diamond_map seam_into_chamber seam_into_chamber n)
       (diamond_map seam_into_chamber seam_into_chamber s)) : ChamberCube.
Proof.
  refine (change_fiber_endpoints (P:=diamond_family Unit) _ _ r).
  - exact (ap (diamond_map seam_into_chamber seam_into_chamber)
           (seam_square_unique _ _ _ _ n (north_cap Empty))
        @ diamond_map_v seam_into_chamber seam_into_chamber South North North).
  - exact (ap (diamond_map seam_into_chamber seam_into_chamber)
           (seam_square_unique _ _ _ _ s (south_cap Empty))
        @ diamond_map_h seam_into_chamber seam_into_chamber South North South).
Defined.

Definition compare_pathovers {I} {P:I->Type} (d e:forall i,P i)
  {i j:I} (p:i=j) (left:d i=e i) (right:d j=e j)
  (h: change_fiber_endpoints left right (apD d p) = apD e p)
  : DPath (fun t=>d t=e t) p left right.
Proof.
  destruct p. apply (cancelL left^).
  exact (concat_Vp left @ h^ @ ap (fun w=>w @ right) (concat_p1 left^)).
Defined.

(** A criterion for an independently constructed candidate. The two paths
    at the poles must be fixed for both arcs. The remaining witness is a
    lift of each resulting meridian cube to the join of closed semicircles. *)
Definition recognizes_chambered_filler {A:Type} (d:NormalizedDiamond A)
  (n:d North=north_cap A) (s:d South=south_cap A)
  (c:forall a:A, { r:ChamberCube &
    change_fiber_endpoints (P:=diamond_family A) n s (apD d (merid a))
      = include_chamber_cube a r })
  : d == br_diamond A.
Proof.
  refine (Susp_ind (fun z=>d z=br_diamond A z) n s _).
  intro a. refine (compare_pathovers d (br_diamond A) (merid a) n s _).
  exact ((c a).2 @ include_chamber_cube_is_twist a (c a).1 @ (br_diamond_beta a)^).
Defined.

