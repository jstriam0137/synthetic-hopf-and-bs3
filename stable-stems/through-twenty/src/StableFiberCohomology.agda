{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableFiberCohomology where

-- The stable window of the reduced cohomology sequence of a fibre.
-- In particular, if f* is onto, the next group identifies with a kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-suc; ≤-refl)
open import Cubical.Data.Sigma using (fiberProjIso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Homotopy.Connected
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as Connecting
import HopfInvariantOne.Geometry.LayerEvaluationConnectivity as Layer
open IsGroupHom

module At (n : ℕ) {A B : Pointed₀} (f : A →∙ B)
  (source : isConnected (2 + n) (typ A)) (target : isConnected (3 + n) (typ B)) where
  F = fiber∙ f
  p : F →∙ A
  p = fst , refl

  connected : isConnected (2 + n) (typ F)
  connected = connected-sigma (2 + n) source (λ a → isConnectedPath (2 + n) target (fst f a) (pt B))

  private
    projection : isConnectedFun (2 + n) (fst p)
    projection a = isConnectedRetractFromIso (2 + n)
      (invIso (fiberProjIso (typ A) (λ x → fst f x ≡ pt B) a))
      (isConnectedPath (2 + n) target (fst f a) (pt B))
    module L = Layer.Evaluation.Range f (suc n) (suc n) connected projection
    module C = Layer.Evaluation.C f
    module E = Layer.Evaluation.E f

  limit = suc n + suc n

  module AtDegree (V : AbGroup ℓ-zero) (d : ℕ) (bound : d ≤ limit) where
    module X = Exact.Exact {A = F} {B = A} p V d
    u = coHomHom∙ {G = V} d f
    iso = L.cohomology-equivalence V d bound (isConnectedSubtr' n 3 target)
    pull = fst (fst iso)
    down = invEq (fst iso)

    abstract
      read : (x : coHomRed d V B) → fst X.quotient-pullback (pull x) ≡ fst u x
      read x = Exact.Functor.compose V d X.C.quotient E.evaluation x
        ∙ Exact.Functor.homotopy V d (E.evaluation ∘∙ X.C.quotient) f (λ _ → refl) x

      project : isSurjective u → isSurjective X.quotient-pullback
      project onto x = T.map (λ { (v , t) → pull v , read v ∙ t }) (onto x)

      restrict : (x : coHomRed d V E.layer) → fst u (down x) ≡ fst X.quotient-pullback x
      restrict x = sym (read (down x)) ∙ cong (fst X.quotient-pullback) (secEq (fst iso) x)

  module Range (V : AbGroup ℓ-zero) (d : ℕ) (bound : suc d ≤ limit) where
    module Low = AtDegree V d (≤-trans (≤-suc ≤-refl) bound)
    module High = AtDegree V (suc d) bound
    module D = Connecting.Sequence {A = F} {B = A} p V d

    δ : AbGroupHom (coHomRedGr d V F) (coHomRedGr (suc d) V B)
    δ = compGroupHom D.connecting (GroupEquiv→GroupHom (invGroupEquiv High.iso))

    abstract
      boundary : (x : coHomRed d V F) → High.pull (fst δ x) ≡ fst D.connecting x
      boundary x = secEq (fst High.iso) (fst D.connecting x)

      kernel : (x : coHomRed d V F) → isInKer High.u (fst δ x)
      kernel x = High.restrict (fst D.connecting x) ∙ D.quotient-connecting-zero x

      realize : (y : coHomRed (suc d) V B) → isInKer High.u y → isInIm δ y
      realize y h = T.map (λ { (x , e) → x , cong High.down e ∙ retEq (fst High.iso) y })
        (D.kernel-quotient-image-connecting (High.pull y) (High.read y ∙ h))

      mono : isSurjective Low.u → isInjective δ
      mono s x e = D.connecting-injective-if-quotient-surjective (Low.project s) x
        (sym (boundary x) ∙ cong High.pull e ∙ pres1 (snd High.iso))

      vanish : isSurjective Low.u → isInjective High.u → isContr (coHomRed d V F)
      vanish s i = 0ₕ∙ d , λ x → sym (mono s x (i _ (kernel x)))
