{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableFiberPullback where

-- For the projection from a fibre, surjectivity in degree d follows
-- from injectivity one degree higher. The kernel consists of pullbacks
-- along the map defining the fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (squash₂)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective; isInjective)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomHom∙; 0ₕ∙)
import StableFiberCohomology
open IsGroupHom

module At (n : ℕ) {A B : Pointed₀} (f : A →∙ B)
  (source : isConnected (2 + n) (typ A)) (target : isConnected (3 + n) (typ B)) (R : AbGroup ℓ-zero) where
  private module M = StableFiberCohomology.At n f source target
  open M public using (connected; F; p; limit)
  module Range (d : ℕ) (bound : suc d ≤ limit) where
    private module N = M.Range R d bound
    j = coHomHom∙ {G = R} d p
    abstract
      onto : isInjective N.High.u → isSurjective j
      onto i x = N.D.kernel-connecting-image-restriction x
        (sym (N.boundary x) ∙ cong N.High.pull (i _ (N.kernel x)) ∙ pres1 (snd N.High.iso))

      low : isProp (coHomRed (suc d) R B) → isSurjective j
      low small = onto (λ _ _ → small _ _)

      from-target : (x : coHomRed d R A) → isInKer j x → isInIm N.Low.u x
      from-target x h = T.map (λ { (v , t) → N.Low.down v , N.Low.restrict v ∙ t })
        (N.Low.X.kernel-to-image x h)

      mono : isProp (coHomRed d R B) → isInjective j
      mono small x h = T.rec (squash₂ _ _) (λ { (v , t) → sym t
        ∙ cong (fst N.Low.u) (small v (0ₕ∙ d)) ∙ pres1 (snd N.Low.u) }) (from-target x h)
