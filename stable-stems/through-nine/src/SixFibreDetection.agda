{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixFibreDetection where

-- For a simply connected space, vanishing reduced cohomology in
-- degree n with all abelian coefficients kills πₙ. Each loop step
-- uses the abelian fundamental group of a loop space as coefficients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoFunInjective)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Homotopy.Group.Base
  using (πGr; π'Gr; π-comm; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import FibreCohomology using (Acyclic; loop-space; down)
import FirstDetection

All : Pointed₀ → ℕ → Type₁
All X n = (A : AbGroup ℓ-zero) → Acyclic (typ X) A n

private
  bottom : (n : ℕ) (X : Pointed₀) → All X (suc n) → All X 1
  bottom zero X a = a
  bottom (suc n) X a = bottom n X (λ A → down A (suc n) (a A))

  module Step (X : Pointed₀) (c : isConnected 3 (typ X)) where
    private
      shift = GrIso-πΩ-π {A = X} 0
      module G = GroupStr (snd (πGr 0 (Ω X)))
      open IsGroupHom
      ab : (x y : fst (πGr 0 (Ω X))) → x G.· y ≡ y G.· x
      ab x y = isoFunInjective (fst shift) _ _
        (pres· (snd shift) x y ∙ π-comm 0 {A = X} _ _ ∙ sym (pres· (snd shift) y x))

    connected : (n : ℕ) → All (Ω X) (suc n) → isConnected 3 (typ (Ω X))
    connected n a = FirstDetection.On.detect (Ω X) (isConnectedPath 2 c _ _)
      ab (bottom n (Ω X) a _)

  loops : (n : ℕ) (X : Pointed₀) → isConnected 3 (typ X) → All X (suc n)
    → isContr (fst (πGr n X))
  loops zero X c a = isOfHLevelRetractFromIso 0 setTruncTrunc2Iso
    (isConnectedPath 2 c (pt X) (pt X))
  loops (suc n) X c a = isOfHLevelRetractFromIso 0 (invIso (fst (GrIso-πΩ-π {A = X} n)))
    (loops n (Ω X) (Step.connected X c n b) b)
    where
    b : All (Ω X) (suc n)
    b A = loop-space X c A (suc n) (a A)

abstract
  detect : (n : ℕ) (X : Pointed₀) → isConnected 3 (typ X) → All X (suc n)
    → isContr (fst (π'Gr n X))
  detect n X c a = isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr n X)) (loops n X c a)
