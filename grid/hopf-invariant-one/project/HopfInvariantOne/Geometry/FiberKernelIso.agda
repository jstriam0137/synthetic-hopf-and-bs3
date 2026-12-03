{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiberKernelIso where

-- If the next homotopy group of the target vanishes, the fiber LES
-- identifies the current homotopy group of the fiber with the actual
-- kernel, by its canonical projection, without choosing lifts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES

module Construction {ℓ : Level} {A B : Pointed ℓ} (f : A →∙ B) (k : ℕ)
  (vanishes : isContr (πAb (suc k) B .fst)) where
  module E = FiberLES f
  module F = AbGroupStr (πAb k (fiber∙ f) .snd)
  module N = AbGroupStr (πAb (suc k) B .snd)
  G = AbGroup→Group (πAb k (fiber∙ f))
  K = kerGroup (E.forward k)

  mapping : GroupHom G K
  mapping .fst x = E.projection k .fst x , E.forward-projection-zero k x
  mapping .snd = makeIsGroupHom (λ x y → Σ≡Prop (isPropIsInKer (E.forward k))
    (IsGroupHom.pres· (E.projection k .snd) x y))

  injective : isInjective mapping
  injective x q = PT.rec (F.is-set _ _)
    (λ { (b , eq) → sym eq ∙ cong (E.boundary k .fst) (isContr→isProp vanishes b N.0g)
      ∙ IsGroupHom.pres1 (E.boundary k .snd) })
    (E.kernel-projection k x (cong fst q))

  surjective : isSurjective mapping
  surjective (y , kernel) = PT.map (λ { (x , p) → x , Σ≡Prop (isPropIsInKer (E.forward k)) p })
    (E.kernel-forward k y kernel)

  equivalence : GroupEquiv G K
  equivalence = BijectionIsoToGroupEquiv (bijIso mapping injective surjective)

  projection : (x : G .fst) → equivalence .fst .fst x .fst ≡ πAbMap k E.inclusion .fst x
  projection x = funExt⁻ (E.projection-is-actual-map k) x
