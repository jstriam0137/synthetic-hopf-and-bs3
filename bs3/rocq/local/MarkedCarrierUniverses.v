From HoTT Require Import Basics Types.
Require CyclicMarkedFrames.
Definition domain_of_generator {X:Type}{P:X->Type}(f:forall x,P x):=X.
Definition signed_circle_space `{Univalence}:=domain_of_generator (@CyclicMarkedFrames.CyclicMarkedFrames.signed_cyclic H).
Definition flag_circle_space `{Univalence}:=domain_of_generator (@CyclicMarkedFrames.CyclicMarkedFrames.flagged_cyclic H).
(** Keep the same universe instance of the frame family as the geometric
    circle generator when choosing the base frame for its fundamental group. *)
Local Ltac frame_family_of theorem :=
 let T:=type of theorem in
 lazymatch T with forall x:?X, _ =>
   let X':=eval hnf in X in
   lazymatch X' with @sig ?B ?V =>
     let B':=eval hnf in B in
     lazymatch B' with @sig ?T ?F => exact F end
   end
 end.
Definition signed_circle_frames `{Univalence}:=
 ltac:(frame_family_of (@CyclicMarkedFrames.CyclicMarkedFrames.signed_cyclic H)).
Definition flag_circle_frames `{Univalence}:=
 ltac:(frame_family_of (@CyclicMarkedFrames.CyclicMarkedFrames.flagged_cyclic H)).
