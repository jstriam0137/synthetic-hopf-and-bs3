{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreCone where

-- Exactness around π₉ of a cone on a self-map of Sⁿ, for n ≥ 5.
-- Blakers–Massey gives a surjection onto the term at the right. No
-- condition on the degree or basepoint of the map is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms
open import HopfKernel.AttachmentKernel using (post-surjective)

module On (r : ℕ) (f : S₊ (suc r) → S₊ (suc r)) where
  n = suc r
  X : Pointed₀
  X = S₊ n , f (ptSn n)
  Y = P.cofib∙ f
  bottom : X →∙ Y
  bottom = P.inr , sym (P.push (ptSn n))
  module Q = π'LES bottom

  private
    conn : isConnectedFun n f
    conn = isConnectedFunCancel' f (λ _ → tt) n
      (isConnected→isConnectedFun _ (sphereConnected n))
      (isConnected→isConnectedFun _ (isConnectedSubtr n 1 (sphereConnected n)))
    module BM = BlakersMassey□ (λ (_ : S₊ n) → tt) f n r
      (isConnected→isConnectedFun _ (sphereConnected n)) conn
    reindex : Iso (Σ (Unit × S₊ n) BM.PushoutPath×) (typ Q.fib)
    Iso.fun reindex ((tt , x) , p) = x , sym p
    Iso.inv reindex (x , p) = (tt , x) , sym p
    Iso.sec reindex _ = refl
    Iso.ret reindex _ = refl

  rim : S₊∙ n →∙ Q.fib
  rim = Iso.fun reindex ∘ BM.toPullback , refl

  R = π'∘∙Hom 7 rim
  ∂ = Q.B→fib 7
  push = Q.A→B 8

  abstract
    connected : isConnectedFun (n + r) (fst rim)
    connected = isConnectedComp _ _ _
      (isEquiv→isConnected _ (isoToIsEquiv reindex) _) BM.isConnected-toPullback

    cover : 9 ≤ n + r → isSurjective R
    cover p = post-surjective 7 rim (isConnectedFun≤ _ _ _ p connected)

    exact : (x : π' 9 Y) → isInKer ∂ x → isInIm push x
    exact = Q.Ker-B→fib⊂Im-A→B 7
