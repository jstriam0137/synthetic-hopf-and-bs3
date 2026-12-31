{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FinitePostnikov where

-- Preserve finiteness of the approximation problem when removing
-- successive Postnikov layers. The only lower-degree information
-- requested is finite type of the corresponding classifying spaces.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.HLevels using (isOfHLevelPlus'; isOfHLevel)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; +-suc)
open import Cubical.Data.Nat.Order using (_<_; zero-≤; suc-≤-suc)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr')
open import Cubical.Homotopy.Group.Base using (π; 1π)
open import Cubical.Homotopy.Group.LES using (module πLES)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; EM≃ΩEM+1)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv; idGroupEquiv)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Serre.HomotopyVanishing using (truncated-homotopy-contractible)
open import GeneratedFrames using (Generated)
open import FirstPostnikov using (projection)
open import FiniteApproximations using (FiniteType; via; sum)
import GeneratedCoefficients
import GaneaApproximations as Ganea

Small : AbGroup ℓ-zero → Type₁
Small V = FiniteType (EM V 1)

module Remove (n : ℕ) (X : Pointed₀) (c : isConnected (3 + n) (typ X)) where
  private
    V = πAb n X
    d = 2 + n
    Y = EM∙ V d
    p = projection (suc n) X c V idGroupEquiv
    f = fst p

  F = fiber∙ f
  conn : isConnected (4 + n) (typ F)
  conn = snd p (pt Y)

  generated : FiniteType (typ X) → Generated V
  generated h = GeneratedCoefficients.At.generated V d (h (3 + d)) (fst f) (snd p)

  private
    module L = πLES f

    vanish : (j : ℕ) → isContr (π (3 + (j + n)) Y)
    vanish j = truncated-homotopy-contractible Y (3 + (j + n))
      (subst (λ r → isOfHLevel (4 + r) (typ Y)) (+-comm n j)
        (isOfHLevelPlus' {n = j} (4 + n) (hLevelEM V d)))

    module At (j : ℕ) where
      k = 2 + (j + n)
      inj : isInjective (L.fib→A k)
      inj x h = T.rec (ST.squash₂ _ _) (λ { (v , q) → sym q
        ∙ cong (fst (L.B→fib k)) (isContr→isProp (vanish (suc j)) v (1π (2 + k)))
        ∙ IsGroupHom.pres1 (snd (L.B→fib k)) }) (L.Ker-fib→A⊂Im-B→fib k x h)

      surj : isSurjective (L.fib→A k)
      surj x = L.Ker-A→B⊂Im-fib→A k x (isContr→isProp (vanish j) _ _)

  higher : (j : ℕ) → πAb (suc (j + n)) F ≡ πAb (suc (j + n)) X
  higher j = fst (AbGroupPath _ _)
    (BijectionIsoToGroupEquiv (bijIso (L.fib→A (2 + (j + n))) (At.inj j) (At.surj j)))

  private
    finite-em : Small V → (j : ℕ) → FiniteType (EM V (suc j))
    finite-em a zero = a
    finite-em a (suc j) k = Ganea.Connected.deloop (0ₖ (2 + j))
      (isConnectedSubtr' (suc j) 2 (isConnectedEM (2 + j))) k
      (via (EM≃ΩEM+1 (suc j)) (finite-em a j k))

  finite : Small V → FiniteType (typ X) → FiniteType (typ F)
  finite a h k = sum _ (h k) λ x →
    via (isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl)))
      (Ganea.Connected.paths (pt Y) (isConnectedSubtr' (suc n) 2 (isConnectedEM d)) k
        (via (EM≃ΩEM+1 (suc n)) (finite-em a n k)) (fst f x))

Below : (n r : ℕ) (X : Pointed₀) → Type₁
Below n r X = (j : ℕ) → j < r → Small (πAb (j + n) X)

through : (r n : ℕ) (X : Pointed₀) → isConnected (3 + n) (typ X) →
  FiniteType (typ X) → Below n r X → Generated (πAb (r + n) X)
through zero n X c h b = Remove.generated n X c h
through (suc r) n X c h b = subst Generated (step r)
  (through r (suc n) R.F R.conn (R.finite (b zero (suc-≤-suc zero-≤)) h) smaller)
  where
  module R = Remove n X c
  step : (j : ℕ) → πAb (j + suc n) R.F ≡ πAb (suc (j + n)) X
  step j = cong (λ z → πAb z R.F) (+-suc j n) ∙ R.higher j
  smaller : Below (suc n) r R.F
  smaller j u = subst Small (sym (step j)) (b (suc j) (suc-≤-suc u))
