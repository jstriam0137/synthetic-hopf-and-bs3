{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthRimBase where

-- The first relative group of S⁵ → ΩJ₂(S⁶) injects into π₉(S⁵),
-- since π₁₁ J₂(S⁶) ≅ π₁₂(S⁷) vanishes. Blakers–Massey
-- identifies this relative group with the bottom of the cofiber.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCogapConnectivity using (module Cogap)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import RelativeMultiple using (Killed)
open import CofibrePowers using (onto)
import StemSeven.JamesStage as Stage

module M = Stage.At 4
W = Ω M.stage
d : S₊∙ 5 →∙ W
d = Ω→ M.bottom ∘∙ toSuspPointed (S₊∙ 5)
C = P.cofib∙ (fst d)
module L = Cogap d
module Q = π'LES L.quotient

private
  b : isConnectedFun 12 (fst M.bottom)
  b = inrConnected 12 (λ _ → tt) (fold⋁ ∘ M.J₂.W)
    (isConnected→isConnectedFun _ (isConnectedRetractFromIso 12 (IsoSphereJoin 5 5)
      (sphereConnected 11)))

abstract
  connected : isConnectedFun 10 (fst d)
  connected = isConnectedComp _ _ 10 (isConnectedFunSubtr 10 1 _ (isConnectedΩ→ 11 M.bottom b))
    (isConnectedσ 4 (sphereConnected 5))

  high : isConnected 11 (typ C)
  high = isConnectedCofib 9 {f = fst d} connected

  vanishes : isContr (π' 12 (S₊∙ 7)) → isContr (π' 10 W)
  vanishes t = isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr 9 W))
    (isOfHLevelRetractFromIso 0 (fst (GrIso-πΩ-π {A = M.stage} 9))
      (isOfHLevelRetractFromIso 0 (invIso (fst (π'Gr≅πGr 10 M.stage)))
        (isOfHLevelRetractFromIso 0 (equivToIso (fst (M.InDegree.equiv 10 (5 , refl)))) t)))

  bottom : isContr (π' 12 (S₊∙ 7)) → Killed 2 (π'Gr 8 (S₊∙ 5)) → Killed 2 (π'Gr 9 C)
  bottom t small x = T.rec (S.squash₂ _ _) (λ { (v , p) → sym p ∙
      cong (fst (Q.A→B 9)) (isContr→isProp (vanishes t) v _) ∙ IsGroupHom.pres1 (snd (Q.A→B 9)) })
    (Q.Ker-B→fib⊂Im-A→B 8 _ (homPresℤ· (Q.B→fib 8) x (pos 2)
      ∙ onto (π'∘∙Hom 8 L.cogap) 2 small (post-surjective 8 L.cogap
          (isConnectedFunSubtr 10 4 _ (L.Connectivity.cogap-connected 5 9 (sphereConnected 5) connected))) _))
