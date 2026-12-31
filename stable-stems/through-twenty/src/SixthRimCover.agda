{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthRimCover where

-- All of π₂₀ of the relative fibre and every double in π₂₁
-- come from the rim S¹¹. The quotient detects only the first
-- relative class of S⁵ → ΩJ₂(S⁶) in these degrees.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp^'; Susp∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import RelativeMultiple using (Killed)
open import CofibrePowers using (Power; based; along; onto; module Cut)
open import SixthRimBase using (module M; W; d; C; connected; high; bottom)
import DesuspendPowers as B
import JamesRimQuotient

F = M.Q.fib
V = π'Gr 20 F
private module R = JamesRimQuotient.At 4

private
  Y = Susp∙ (Susp^' 11 (typ W))
  f : S₊∙ 17 →∙ Y
  f = up 12 (fst d) , refl
  abstract
    raised : isConnectedFun 22 (fst f)
    raised = cf-up 12 10 _ connected

    cy : isConnected 2 (typ Y)
    cy = isConnectedSubtr 2 10 (c-up 12 0 (isConnectedZero (typ W)))

  module D = Cut 21 17 6 refl f (sphereConnected 17) (isConnectedFunSubtr 7 15 _ raised)

  abstract
    low : isContr (π' 21 (S₊∙ 17)) → Power 19 1 (typ R.Q)
    low c = B.down 1 15 19 1 R.connected (10 , refl)
      (along 20 1 R.quotient (based 20 1 {X = Y} cy
        (onto (π'∘∙Hom 20 f) 1 (λ x → isContr→isProp c _ _) (post-surjective 20 f raised))))

    relative : Killed 2 (π'Gr 9 C) → Power 21 2 (typ D.E.Y)
    relative p = along 21 2 (quotient 12 (fst d) (idEquiv _))
      (B.raise 12 9 9 2 {X = C} high (8 , refl)
        (based 9 2 {X = C} (isConnectedSubtr 2 9 high) p))

    top : isContr (π' 22 (S₊∙ 17)) → Killed 2 (π'Gr 9 C) → Power 20 2 (typ R.Q)
    top c p = B.down 1 15 20 2 R.connected (9 , refl)
      (along 21 2 R.quotient (based 21 2 {X = Y} cy
        (D.power 1 2 (based 21 1 {X = S₊∙ 17} (isConnectedSubtr 2 16 (sphereConnected 17))
          (λ _ → isContr→isProp c _ _)) (relative p))))

  module L = Cut 19 11 10 refl M.rim (sphereConnected 11)
    (isConnectedFunSubtr 11 5 _ M.rim-connected)
  module H = Cut 20 11 11 refl M.rim (sphereConnected 11)
    (isConnectedFunSubtr 12 4 _ M.rim-connected)

abstract
  twenty : isContr (π' 21 (S₊∙ 17)) → isSurjective (π'∘∙Hom 19 M.rim)
  twenty c x = subst (isInIm L.h) (GroupStr.·IdR (snd L.G) x) (L.lift 1 (low c) x)

  twenty-one : isContr (π' 22 (S₊∙ 17)) → isContr (π' 12 (S₊∙ 7)) →
    Killed 2 (π'Gr 8 (S₊∙ 5)) → (x : fst V) → isInIm (π'∘∙Hom 20 M.rim) (pos 2 ℤ[ V ]· x)
  twenty-one c z t = H.lift 2 (top c (bottom z t))
