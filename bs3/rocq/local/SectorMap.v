From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
Require AngularSector.
Import AngularSector.AngularSector.
Local Open Scope path_scope.
Definition along {N D Y:Type}(l r:D->N){f g:Coeq l r->Y}(h:f==g){north:Y}
 (c:sector l r f north):sector l r g north.
Proof.
 simple refine (Build_sector _ _ _ _ _ _ _ (member c) (member_prop c) _ _).
 - intros x a. exact (radius c x a @ h (coeq x)).
 - intros e a b. refine (concat_pp_p _ _ _ @ whiskerL _ (concat_Ap h (cglue e))^ @ _).
   exact (concat_p_pp _ _ _ @ whiskerR (commute c e a b) _).
Defined.
