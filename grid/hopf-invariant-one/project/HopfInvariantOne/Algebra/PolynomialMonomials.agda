{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PolynomialMonomials where

-- A genuine monomial-basis presentation of the free F2 polynomial HIT.
-- The coefficient module is the library's direct-sum HIT, indexed by
-- the free commutative monoid of variables. Both inverse maps and the
-- ring structure are proved; this is not a spanning-only interface.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.CommMonoid.Base
open import Cubical.Algebra.CommMonoid.Instances.FreeComMonoid
open import Cubical.Algebra.GradedRing.DirectSumHIT
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as DSU
import Cubical.HITs.FreeComMonoids.Base as FCM
import Cubical.Algebra.CommRing.Polynomials.Typevariate.UniversalProperty as U
open import Cubical.Tactics.CommRingSolver
import HopfInvariantOne.Algebra.CubicPolynomial as CP

module Construction (I : Type₀) where
  Monomial : Type₀
  Monomial = FCM.FreeComMonoid I

  private
    module B = CommRingStr (BoolCR .snd)
    module BT = RingTheory (CommRing→Ring BoolCR)
    BGroup = CommRing→AbGroup BoolCR

  module Sum = GradedRing-⊕HIT-index (CommMonoid→Monoid (FCMCommMonoid {A = I}))
    (λ _ → Bool) (λ _ → BGroup .snd)
  module Product = Sum.GradedRing-⊕HIT-⋆ true B._·_
    BT.0LeftAnnihilates BT.0RightAnnihilates
    (λ {k} {l} {m} a b c → ΣPathP (FCM.assoc k l m , B.·Assoc a b c))
    (λ {k} a → ΣPathP (FCM.identityᵣ k , B.·IdR a))
    (λ {l} b → ΣPathP (FCM.identityₗ l , B.·IdL b))
    B.·DistR+ B.·DistL+
  module Commutative = Product.ExtensionCommRing
    (λ {k} {l} a b → ΣPathP (FCM.comm k l , B.·Comm a b))

  Coefficients : CommRing ℓ-zero
  Coefficients = Commutative.⊕HITgradedRing-CommRing
  module C = CommRingStr (Coefficients .snd)

  base : Monomial → Bool → Coefficients .fst
  base = DS.base

  constant : CommRingHom BoolCR Coefficients
  constant = (base FCM.ε) , makeIsCommRingHom refl
    (λ a b → sym (DS.base-add FCM.ε a b))
    (λ a b → cong (λ m → base m (a B.· b)) (sym (FCM.identityᵣ FCM.ε)))

  encode : CommRingHom (CP.PolynomialRing I) Coefficients
  encode = U.inducedHom Coefficients constant (λ i → base FCM.⟦ i ⟧ true)

  private
    P = CP.PolynomialRing I
    module Pg = CommRingStr (P .snd)
    module PT = RingTheory (CommRing→Ring P)

  monomial-value : Monomial → P .fst
  monomial-value = FCM.Rec.f Pg.is-set CP.Polynomial.var Pg.1r Pg._·_
    Pg.·Comm Pg.·IdR Pg.·IdL Pg.·Assoc

  component : (m : Monomial) → AbGroupHom BGroup (CommRing→AbGroup P)
  component m = (λ b → CP.Polynomial.const b Pg.· monomial-value m) ,
    makeIsGroupHom (λ a b →
      cong (Pg._· monomial-value m) (CP.Polynomial.+HomConst a b)
      ∙ Pg.·DistL+ (CP.Polynomial.const a) (CP.Polynomial.const b) (monomial-value m))

  decode-additive : AbGroupHom (CommRing→AbGroup Coefficients) (CommRing→AbGroup P)
  decode-additive = DSU.⊕HIT→H-hom Monomial (λ _ → Bool) (λ _ → BGroup .snd)
    (CommRing→AbGroup P) component

  decode : Coefficients .fst → P .fst
  decode = decode-additive .fst

  private
    rearrange : (a b x y : P .fst)
      → (a Pg.· b) Pg.· (x Pg.· y) ≡ (a Pg.· x) Pg.· (b Pg.· y)
    rearrange a b x y = solve! P

  decode-multiplicative : (x y : Coefficients .fst)
    → decode (x C.· y) ≡ decode x Pg.· decode y
  decode-multiplicative = DS.DS-Ind-Prop.f Monomial (λ _ → Bool) (λ _ → BGroup .snd) _
    (λ _ → isPropΠ λ _ → Pg.is-set _ _)
    (λ y → sym (PT.0LeftAnnihilates (decode y)))
    (λ m a → DS.DS-Ind-Prop.f Monomial (λ _ → Bool) (λ _ → BGroup .snd) _
      (λ _ → Pg.is-set _ _)
      (sym (PT.0RightAnnihilates (decode (base m a))))
      (λ n b → cong (Pg._· (monomial-value m Pg.· monomial-value n))
          (CP.Polynomial.·HomConst a b)
        ∙ rearrange (CP.Polynomial.const a) (CP.Polynomial.const b)
            (monomial-value m) (monomial-value n))
      (λ {x} {y} px py → cong₂ Pg._+_ px py
        ∙ sym (Pg.·DistR+ (decode (base m a)) (decode x) (decode y))))
    (λ {x} {y} px py z → cong₂ Pg._+_ (px z) (py z)
      ∙ sym (Pg.·DistL+ (decode x) (decode y) (decode z)))

  decode-hom : CommRingHom Coefficients P
  decode-hom = decode , makeIsCommRingHom (Pg.·IdR Pg.1r)
    (λ _ _ → refl) decode-multiplicative

  decode-encode : (p : P .fst) → decode (encode .fst p) ≡ p
  decode-encode = CP.hom-agreement (decode-hom ∘cr encode) (idCommRingHom P)
    (λ b → Pg.·IdR (CP.Polynomial.const b))
    (λ i → Pg.·IdL (CP.Polynomial.var i))

  encode-monomial : (m : Monomial) → encode .fst (monomial-value m) ≡ base m true
  encode-monomial = FCM.ElimProp.f (C.is-set _ _) (λ _ → refl) refl
    (λ {x} {y} px py → IsCommRingHom.pres· (encode .snd) (monomial-value x) (monomial-value y)
      ∙ cong₂ C._·_ px py)

  encode-decode : (p : Coefficients .fst) → encode .fst (decode p) ≡ p
  encode-decode = DS.DS-Ind-Prop.f Monomial (λ _ → Bool) (λ _ → BGroup .snd) _
    (λ _ → C.is-set _ _)
    (IsCommRingHom.pres0 (encode .snd))
    (λ m b → IsCommRingHom.pres· (encode .snd) (CP.Polynomial.const b) (monomial-value m)
      ∙ cong (C._·_ (base FCM.ε b)) (encode-monomial m)
      ∙ (λ t → base (FCM.identityₗ m t) (B.·IdR b t)))
    (λ {x} {y} px py → IsCommRingHom.pres+ (encode .snd) (decode x) (decode y)
      ∙ cong₂ C._+_ px py)

  presentation : CommRingEquiv P Coefficients
  presentation = isoToEquiv (iso (encode .fst) decode encode-decode decode-encode) , encode .snd
