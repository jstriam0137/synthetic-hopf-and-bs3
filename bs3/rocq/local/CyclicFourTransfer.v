From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Spaces Require Import Int Nat.Core Finite.Fin Finite.Finite.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
Require CyclicEight FourPointTranslation.
Local Open Scope nat_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module CyclicFourTransfer.
Section Cyclic.
Context `{Univalence} (G:Group)(h:GroupHomomorphism abgroup_Z G)
  (onto:forall y,merely(hfiber h y))(size:merely(G<~>Fin 4)).
Local Notation g := (h 1%int).
Local Notation val := (CyclicEight.val G h).
Local Definition four := FourPointTranslation.FourPointTranslation.exponent G size g.
Local Definition normal (y:G) := @center _ (CyclicEight.surj G h onto four y).
Local Definition inverse_cube:g*(g*g)=inv g.
Proof. apply (grp_cancelL g)^-1. exact (grp_assoc g g (g*g) @ four @ (grp_inv_r g)^). Defined.
Local Definition inverse_square:inv(g*g)=g*g.
Proof. apply (grp_cancelL (g*g))^-1. exact (grp_inv_r _ @ four^). Defined.
Definition nontrivial_square:g*g<>mon_unit.
Proof.
  intro no. pose (two:=fun b:Bool=>if b then g else mon_unit).
  assert (hits:IsSurjection two).
  { intro y. refine (contr_inhabited_hprop (merely (hfiber two y)) _). pose proof (normal y) as r. strip_truncations.
    destruct r as [[[|] [|]] p]; apply tr.
    - exists true. exact ((ap (g *.) no @ grp_unit_r g)^ @ p).
    - exists false. exact (no^ @ p).
    - exists true. exact p.
    - exists false. exact p. }
  pose (bounded:=@geq_surj_finite Bool G FrameFundamentalGroup.FrameFundamentalGroup.bool_finite
    (Build_Finite G 4 size) two hits).
  pose (bad:=path_zero_leq_zero_r 2 (equiv_leq_succ 2 0 (equiv_leq_succ 3 1 bounded))).
  discriminate bad.
Defined.
Definition comm (a b:G):a*b=b*a.
Proof.
  pose proof (onto a) as u. pose proof (onto b) as v. strip_truncations.
  destruct u as [m p],v as [n q]. destruct p,q.
  exact ((grp_homo_op h m n)^ @ ap h (abgroup_commutative abgroup_Z m n) @ grp_homo_op h n m).
Defined.
Definition squares (y:G): (y*y=mon_unit)+(y*y=g*g).
Proof.
  pose (fin:=Build_Finite G 4 size).
  destruct (@decidablepaths_finite _ G fin (y*y) mon_unit) as [yes|no]. 1: exact (inl yes).
  right. pose proof (normal y) as r. strip_truncations.
  destruct r as [[[|] [|]] p]; destruct p.
  - change ((g*(g*g))*(g*(g*g))=g*g).
    rewrite inverse_cube. exact ((grp_inv_op g g)^ @ inverse_square).
  - exact (Empty_rec (no four)).
  - reflexivity.
  - exact (Empty_rec (no (grp_unit_l _))).
Defined.
Definition odd_automorphism (t:GroupHomomorphism G G)(odd:t g*t g=g*g):IsEquiv t.
Proof.
  assert (twice:t (t g)=g).
  { simple refine (Trunc_rec _ (normal (t g))). intros [[[|] [|]] p].
    - change (g*(g*g)=t g) in p. pose (q:=p^ @ inverse_cube).
      exact (ap t q @ grp_homo_inv t g @ ap inv q @ grp_inv_inv g).
    - change (g*g=t g) in p. exact (Empty_rec (nontrivial_square (odd^ @ ap (fun x:G=>x*x) p^ @ four))).
    - change (g=t g) in p. exact (ap t p^ @ p^).
    - change (mon_unit=t g) in p. exact (Empty_rec (nontrivial_square (odd^ @ ap (fun x:G=>x*x) p^ @ grp_unit_l _))). }
  assert (all:forall y:G,t(t y)=y).
  { intro y. pose proof (onto y) as r. strip_truncations. destruct r as [n j]. destruct j.
    pose (p:=CyclicEight.power_formula G h n).
    exact (ap (fun x=>t(t x)) p @ ap t (grp_pow_natural t n g) @ grp_pow_natural t n (t g) @
      ap (fun x=>grp_pow x n) twice @ p^). }
  exact (isequiv_adjointify t t all all).
Defined.
End Cyclic.
End CyclicFourTransfer.
