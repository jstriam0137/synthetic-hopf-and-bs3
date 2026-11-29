From HoTT Require Import Basics Types Truncations.
Local Open Scope path_scope.
Definition reindexed_representatives `{Funext}{A B X W:Type}(enter:A->B)(leave:B->A)
 (left:forall a,leave(enter a)=a)(ev:W->B->X)
 (gen:forall g,merely{w:W & g=ev w}):
 forall g,merely {w:W & g=ev w o enter}.
Proof.
 intro g. pose proof(gen (g o leave)) as k. strip_truncations. destruct k as [w h].
 apply tr. exists w. apply path_forall;intro x. exact(ap g(left x)^ @ apD10 h(enter x)).
Defined.
