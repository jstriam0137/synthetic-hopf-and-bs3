{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimBinaryAxes where

-- Once the bottom sphere has been collapsed, the suspended wedge
-- contributes at most one bit. This uses cyclicity before taking
-- multiples, so no additional binary classes are lost.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; Susp^'; north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.NineRunExcision using (up; compose; quotient; c-up; cf-up)
open import Cubical.HITs.Wedge using (⋁↪; cofibInl-⋁)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspendedClasses using (pointed)
open import QuaternionicAxes using (B; Y; b; d; u; other; unit; y-connected)
open import Cubical.HITs.Sn.Degree using (degree)
import RimDegree
import SphericalQuotient

open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer)
open import Cubical.Data.Fin.Base using (fzero)
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound
open import StableStems.Third using (third-stem)
open import RimAxes using (Σ₈; lift₈; V)
import BinarySummand
open import RimSmash using (identity; constant)

private
  left : S₊ 3 → typ B
  left = P.inl
  right : S₊ 6 → typ B
  right = P.inr
  pr : typ B → S₊ 6
  pr = snd ∘ ⋁↪ {A = S₊∙ 3} {B = S₊∙ 6}

  high : isConnectedFun 8 (up 8 left)
  high = cf-up 8 0 left (λ _ → isConnectedZero _)

  module Split = SphericalQuotient.At 13 (lift₈ left) (sphereConnected 11) high
    (quotient 8 left (isoToEquiv (cofibInl-⋁ {A = S₊∙ 3} {B = S₊∙ 6})))
    (up 8 pr) north (λ x → funExt⁻ (sym (sym (compose 8 pr left) ∙ constant 7 (ptSn 6))) x)
    (lift₈ right) (funExt⁻ (sym (compose 8 pr right) ∙ identity 8))

  h = π'∘∙Hom 16 (lift₈ (fst d))
  L = π'∘∙Hom 16 (lift₈ left)
  R = π'∘∙Hom 16 (lift₈ right)


Low : {G : Group₀} → GroupHom V G → Type₀
Low g = (a : S₊∙ 11 →∙ Σ₈ (typ Y)) (x : π' 17 (S₊∙ 11)) →
  isInKer g (fst (π'∘∙Hom 16 a) x)

module With {G : Group₀} (c : Comm G) (g : GroupHom V G) (low : Low g)
  (ρ : S₊ 6 → S₊ 6) (weight : degree 6 ρ ≡ pos 2)
  (l : S₊ 6 → S₊ 3)
  (compare : (y : S₊ 6) → fst b (fst other (ρ y)) ≡ fst b (sym (fst unit (l y)))) where

  private
    module A = Chart 23 _ (third-stem 9)
    module Z = BinarySummand.Sum c (compGroupHom h g) L R Split.kill
    first = compGroupHom (compGroupHom L h) g

    abstract
      trivial : (x : π' 17 (S₊∙ 11)) → isInKer first x
      trivial = S.elim (λ _ → isProp→isSet (GroupStr.is-set (snd G) _ _)) λ z →
        let p = lift₈ (fst d)
            q = lift₈ left
        in cong (fst g) (cong S.∣_∣₂ (sym (∘∙-assoc p q z))) ∙ low (p ∘∙ q) S.∣ z ∣₂

      small : ImageBound 1 (fst first)
      small _ f = T.∣ (λ _ → fzero) , (λ i j _ → trivial (f i) ∙ sym (trivial (f j))) ∣₁

      second : (x : π' 17 (S₊∙ 14)) → isInIm first (pos 2 ℤ[ G ]· fst g (fst h (fst R x)))
      second x = T.∣ 1π' 17 , trivial _ ∙ sym (
        sym (homPresℤ· (compGroupHom (compGroupHom R h) g) x (pos 2))
         ∙ cong (fst (compGroupHom (compGroupHom R h) g)) (sym (RimDegree.fourteen ρ weight x))
         ∙ cong (fst g) (same x) ∙ low (lift₈ f) (fst (π'∘∙Hom 16 (lift₈ l)) x)) ∣₁
        where
        f : S₊ 3 → typ Y
        f y = fst b (sym (fst unit y))
        line : (y : S₊ 6) → fst d (right y) ≡ fst b (fst other y)
        line y = cong (fst b) (cong (fst other y ∙_) (snd unit) ∙ sym (rUnit (fst other y)))
        same : (x : π' 17 (S₊∙ 14)) →
          fst h (fst R (fst (π'∘∙Hom 16 (lift₈ ρ)) x)) ≡
          fst (π'∘∙Hom 16 (lift₈ f)) (fst (π'∘∙Hom 16 (lift₈ l)) x)
        same = S.elim (λ _ → S.isSetPathImplicit) λ z →
          pointed (isConnectedSubtr 3 9 (c-up 8 4 y-connected)) _ _
            (cong (_∘ fst z) (cong (up 8 (fst d) ∘_) (sym (compose 8 right ρ))
              ∙ sym (compose 8 (fst d) (right ∘ ρ))
              ∙ cong (up 8) (funExt λ y → line (ρ y) ∙ compare y)
              ∙ compose 8 f l))

  abstract
    bound : ImageBound 2 (fst g ∘ fst h)
    bound = Z.bound {m = 1} small A.generator (λ x → pos _ , A.generates x) (second _)
