{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighthRimGap where

-- The quotient of the S¹⁵ rim is stably S²² through degree 27.
-- The fourth and fifth stems therefore make both relative groups vanish.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (toSuspPointed; Susp∙; Susp^')
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInIm)
open import StemSeven.NineRunExcision using (up; c-up; cf-up)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import CofibrePowers using (Power; based; along; onto; module Cut)
open import RelativeMultiple using (Killed)
import JamesRimQuotient
import DesuspendPowers

module R = JamesRimQuotient.At 6
open R using (module M; W)
F = M.Q.fib
V = π'Gr 25 F
r = π'∘∙Hom 25 M.rim

private
  d : S₊∙ 7 →∙ W
  d = Ω→ M.bottom ∘∙ toSuspPointed (S₊∙ 7)

  b : isConnectedFun 16 (fst M.bottom)
  b = inrConnected 16 (λ _ → tt) (fold⋁ ∘ M.J₂.W)
    (isConnected→isConnectedFun _ (isConnectedRetractFromIso 16 (IsoSphereJoin 7 7)
      (sphereConnected 15)))

  Y = Susp∙ (Susp^' 15 (typ W))
  f : S₊∙ 23 →∙ Y
  f = up 16 (fst d) , refl
  abstract
    connected : isConnectedFun 14 (fst d)
    connected = isConnectedComp _ _ 14 (isConnectedFunSubtr 14 1 _ (isConnectedΩ→ 15 M.bottom b))
      (isConnectedσ 6 (sphereConnected 7))

    raised : isConnectedFun 30 (fst f)
    raised = cf-up 16 14 _ connected

    cy : isConnected 2 (typ Y)
    cy = isConnectedSubtr 2 14 (c-up 16 0 (isConnectedZero (typ W)))

    low : isContr (π' 27 (S₊∙ 23)) → Power 25 1 (typ R.Q)
    low c = DesuspendPowers.down 1 21 25 1 R.connected (16 , refl)
      (along 26 1 R.quotient (based 26 1 {X = Y} cy (onto (π'∘∙Hom 26 f) 1
        (λ x → isContr→isProp c _ _) (post-surjective 26 f (isConnectedFunSubtr 28 2 _ raised)))))

    high : isContr (π' 28 (S₊∙ 23)) → Power 26 1 (typ R.Q)
    high c = DesuspendPowers.down 1 21 26 1 R.connected (15 , refl)
      (along 27 1 R.quotient (based 27 1 {X = Y} cy (onto (π'∘∙Hom 27 f) 1
        (λ x → isContr→isProp c _ _) (post-surjective 27 f (isConnectedFunSubtr 29 1 _ raised)))))

    sixth : Killed 2 (π'Gr 28 (S₊∙ 23)) → Power 27 2 (typ R.Q)
    sixth k = DesuspendPowers.down 1 21 27 2 R.connected (14 , refl)
      (along 28 2 R.quotient (based 28 2 {X = Y} cy (onto (π'∘∙Hom 28 f) 2
        k (post-surjective 28 f raised))))

  module L = Cut 27 15 14 refl M.rim (sphereConnected 15)
    (isConnectedFunSubtr 15 7 _ M.rim-connected)
  module K = Cut 25 15 12 refl M.rim (sphereConnected 15)
    (isConnectedFunSubtr 13 9 _ M.rim-connected)
  module H = Cut 26 15 13 refl M.rim (sphereConnected 15)
    (isConnectedFunSubtr 14 8 _ M.rim-connected)

abstract
  cover : isContr (π' 27 (S₊∙ 23)) → isSurjective r
  cover c x = subst (isInIm r)
    (GroupStr.·IdR (snd V) x) (K.lift 1 (low c) x)

  next : isContr (π' 28 (S₊∙ 23)) → isContr (π' 27 (S₊∙ 15)) → Killed 1 (π'Gr 26 F)
  next c t = H.power 1 1 (based 26 1 {X = S₊∙ 15}
    (isConnectedSubtr 2 14 (sphereConnected 15)) (λ x → isContr→isProp t _ _)) (high c)

  twice : Killed 2 (π'Gr 28 (S₊∙ 23)) → (x : π' 28 F) →
    isInIm (π'∘∙Hom 27 M.rim) (pos 2 ℤ[ π'Gr 27 F ]· x)
  twice k = L.lift 2 (sixth k)
