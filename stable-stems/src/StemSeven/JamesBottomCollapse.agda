{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesBottomCollapse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedFun; isConnected→isConnectedFun; isConnectedComp; isEquiv→isConnected)
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms
open import HopfKernel.AttachmentKernel using (post-surjective)
import StemSeven.JamesBottomLift as J
open import StemSeven.JamesBottomConnectivity using (bottom-connected)

-- Collapse the S⁴ bottom in the *relative fibre*. This is the quotient
-- after the first James-stage collapse, not the original J₂ → S⁸.
C : Pointed₀
C = P.cofib (fst J.bottom) , P.inl tt
quote-bottom : J.Q.fib →∙ C
quote-bottom = P.inr , sym (P.push (pt (S₊∙ 4)))
module L = π'LES quote-bottom
module B = π'LES J.bottom

private
  terminal : typ (S₊∙ 4) → Unit
  terminal _ = tt
  module BM = BlakersMassey□ terminal (fst J.bottom) 4 10
    (isConnected→isConnectedFun 5 (sphereConnected 4)) bottom-connected

  reverse-path : Iso (Σ (Unit × typ J.Q.fib) BM.PushoutPath×) (typ L.fib)
  Iso.fun reverse-path ((tt , y) , p) = y , sym p
  Iso.inv reverse-path (y , q) = (tt , y) , sym q
  Iso.sec reverse-path _ = refl
  Iso.ret reverse-path _ = refl

bottom-comparison : S₊∙ 4 →∙ L.fib
bottom-comparison = Iso.fun reverse-path ∘ BM.toPullback , refl

abstract
  bottom-comparison-connected : isConnectedFun 14 (fst bottom-comparison)
  bottom-comparison-connected = isConnectedComp _ _ 14
    (isEquiv→isConnected _ (isoToIsEquiv reverse-path) 14)
    BM.isConnected-toPullback

private
  T = π'∘∙Hom 10 bottom-comparison
  onto : isSurjective T
  onto = post-surjective 10 bottom-comparison (isConnectedFunSubtr 12 2 _ bottom-comparison-connected)

  triangle : (x : π' 11 (S₊∙ 4)) → fst (L.fib→A 10) (fst T x) ≡ fst (B.A→B 10) x
  triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    cong ST.∣_∣₂ (sym (∘∙-assoc (fst , refl) bottom-comparison f) ∙ cong (_∘∙ f)
      (Cubical.Data.Sigma.ΣPathP (refl , sym (Cubical.Foundations.GroupoidLaws.rUnit refl))))

-- At π₁₁ this collapse exactly tests whether the relative class comes
-- from the bottom.  The new BM gap map has index 14 in Cubical.
zero→bottom : (v : π' 11 J.Q.fib) → isInKer (L.A→B 10) v → isInIm (B.A→B 10) v
zero→bottom v p = PT.rec PT.squash₁ (λ { (y , q) → PT.map (λ { (d , r) → d ,
  sym (triangle d) ∙ cong (fst (L.fib→A 10)) r ∙ q }) (onto y) }) (L.Ker-A→B⊂Im-fib→A 10 v p)

bottom→zero : (v : π' 11 J.Q.fib) → isInIm (B.A→B 10) v → isInKer (L.A→B 10) v
bottom→zero v p = L.Im-fib→A⊂Ker-A→B 10 v (PT.map (λ { (d , q) → fst T d , triangle d ∙ q }) p)
