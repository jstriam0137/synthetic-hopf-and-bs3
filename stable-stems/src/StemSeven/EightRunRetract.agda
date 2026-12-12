{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EightRunRetract where

-- The S² axis is a retract of the *whole* fibre of the second James
-- collapse. Transport in the clutching family removes the attachment.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; join→Sphere)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import JamesRimPrimaryLift as J
import StemSeven.JamesShear as A
open import StemSeven.JamesEtaLift using (attaching)

X = S₊ 2
F = typ J.Q.fib
Retraction : Type₀
Retraction = Σ[ r ∈ (F → X) ] ((x : X) → r (fst J.bottom x) ≡ x)

module Construction where
  module Along (a : A.Action) where
    e : S₊ 3 → X ≃ X
    e z = fst (fst a) z , A.pointwise a z
    family : S₊ 4 → Type₀
    family north = X
    family south = X
    family (merid z i) = ua (e z) (~ i)

    section : (y : typ J.stage) → family (fst J.collapse y)
    section (P.inl _) = ptSn 2
    section (P.inr x) = x
    section (P.push k i) = toPathP (uaβ (e z) (ptSn 2)
      ∙ cong (λ f → fst f z) (snd a)
      ∙ sym (attaching z)
      ∙ cong (λ t → fold⋁ (J.J₂.W t)) (Iso.ret (IsoSphereJoin 1 1) k)) i
      where z = join→Sphere 1 1 k

    r : F → X
    r (y , p) = subst family p (section y)

    result : Retraction
    result = r , λ x → transportRefl x

abstract
  retract : T.∥ Retraction ∥₁
  retract = T.map Construction.Along.result A.exists
