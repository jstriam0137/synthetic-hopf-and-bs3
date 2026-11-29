From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells SignedFlags Hemisphere CapFlagCarriers.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** The carrier of a vertex or edge contains exactly the signed normal,
    axial and diagonal rays used by the two readings of its endpoints. *)
Module FlagIncidenceSupports.
Section Supports.
Context `{Funext} {N A D:Type} `{IsHSet N,IsHSet A,IsHSet D}.
Local Notation label := (N + (A + D))%type.
Local Notation space := (Join N (Join A D)).
Definition normal (n:N):label:=inl n.
Definition axial (i:A):label:=inr (inl i).
Definition diagonal (d:D):label:=inr (inr d).
Definition occur {K U:Type}(read:K->label)(ray:U->label)(x:U) :=
  merely {k:K & read k=ray x}.
Definition support {K:Type} (read:K->label) :=
  Join (sig (occur read normal)) (Join (sig (occur read axial)) (sig (occur read diagonal))).
Definition render {K:Type} (read:K->label) : support read->space :=
  functor_join pr1 (functor_join pr1 pr1).
Local Definition point_at {K:Type} (read:K->label)(k:K)(z:label)(q:read k=z) : support read.
Proof.
  destruct z as [n|[i|d]].
  - exact (joinl (n;tr (k;q))).
  - exact (joinr (joinl (i;tr (k;q)))).
  - exact (joinr (joinr (d;tr (k;q)))).
Defined.
Definition point {K:Type} (read:K->label)(k:K) := point_at read k (read k) 1.
Definition as_ray (z:label) : space :=
  match z with inl n=>joinl n | inr (inl a)=>joinr (joinl a) | inr (inr d)=>joinr (joinr d) end.
Local Definition point_at_ray {K:Type}(read:K->label)(k:K)(z:label)(q:read k=z) :
  render read (point_at read k z q)=as_ray z.
Proof. destruct z as [n|[a|d]];reflexivity. Defined.
Definition render_point {K:Type}(read:K->label)(k:K): render read (point read k)=as_ray (read k) :=
  point_at_ray read k (read k) 1.
Definition bound (n:N)(i:A)(d:D)(c:label):Type :=
  match c with inl u=>u = n | inr (inl u)=>u = i | inr (inr u)=>u = d end.
Definition single {K U:Type} (read:K->label) (ray:U->label) (s:U)
  (hs:IsHSet U) (h:forall k x, read k=ray x->x=s) : IsHProp (sig (occur read ray)).
Proof.
  apply hprop_allpath. intros [x p] [y q]. apply path_sigma_hprop.
  strip_truncations. exact (h p.1 x p.2 @ (h q.1 y q.2)^).
Defined.
Definition has_bounds {K:Type}(read:K->label) :=
  {n:N & {i:A & {d:D & forall k,bound n i d (read k)}}}.
Definition contracted {K:Type}(read:K->label)(k:K)(h:merely (has_bounds read)) : Contr (support read).
Proof.
  strip_truncations. destruct h as [n [i [d certified]]].
  assert (sn:IsHProp (sig (occur read normal))).
  { refine (single read normal n _ _). intros u t p. exact (transport (bound n i d) p (certified u)). }
  assert (sa:IsHProp (sig (occur read axial))).
  { refine (single read axial i _ _). intros u t p. exact (transport (bound n i d) p (certified u)). }
  assert (sd:IsHProp (sig (occur read diagonal))).
  { refine (single read diagonal d _ _). intros u t p. exact (transport (bound n i d) p (certified u)). }
  exact (@contr_inhabited_hprop _ _ (point read k)).
Defined.
Section Inclusion.
Context {K K':Type} (f:K->label)(g:K'->label)(inc:K->K')(h:g o inc==f).
Local Definition incl {U}(r:U->label) (x:sig (occur f r)) : sig (occur g r) :=
  (x.1;Trunc_functor (-1) (fun v:{k:K & f k=r x.1}=>(inc v.1;h v.1@v.2)) x.2).
Definition include : support f->support g := functor_join (incl normal) (functor_join (incl axial) (incl diagonal)).
Definition render_include : render g o include == render f.
Proof.
  intro x. refine ((functor_join_compose _ _ _ _ x)^ @ _).
  exact (functor2_join (fun _=>1) (fun y=>(functor_join_compose (incl axial) (incl diagonal) pr1 pr1 y)^) _).
Defined.
End Inclusion.
End Supports.
End FlagIncidenceSupports.
