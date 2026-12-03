{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PolynomialSelection where

-- Decidable monomial subsets give actual split additive subgroups of
-- the original polynomial HIT. A basiswise multiplicative containment
-- constructs a bilinear product of these subgroups.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; not; _and_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.PolynomialMonomials as PM
import HopfInvariantOne.Algebra.DirectSumSelection as DSS

module Construction (I : Type₀) where
  module Presentation = PM.Construction I
  open Presentation
  module S = DSS.Construction Monomial (λ _ → CommRing→AbGroup BoolCR)
  private
    R = CP.PolynomialRing I
    GroupR = CommRing→AbGroup R
  open CommRingStr (R .snd)
  module CT = RingTheory (CommRing→Ring Coefficients)
  module B = CommRingStr (BoolCR .snd)

  select : (Monomial → Bool) → AbGroupHom GroupR GroupR
  select keep .fst p = decode (S.select keep .fst (encode .fst p))
  select keep .snd = makeIsGroupHom λ p q →
    cong (λ z → decode (S.select keep .fst z)) (IsCommRingHom.pres+ (encode .snd) p q)

  select-included : (keep : Monomial → Bool) (m : Monomial)
    → keep m ≡ true → select keep .fst (monomial-value m) ≡ monomial-value m
  select-included keep m chosen = cong decode
    (cong (S.select keep .fst) (encode-monomial m) ∙ S.select-included keep m true chosen)
    ∙ ·IdL (monomial-value m)

  select-excluded : (keep : Monomial → Bool) (m : Monomial)
    → keep m ≡ false → select keep .fst (monomial-value m) ≡ 0r
  select-excluded keep m omitted = cong decode
    (cong (S.select keep .fst) (encode-monomial m) ∙ S.select-excluded keep m true omitted)

  select-idempotent : (keep : Monomial → Bool) (p : R .fst)
    → select keep .fst (select keep .fst p) ≡ select keep .fst p
  select-idempotent keep p = cong (λ z → decode (S.select keep .fst z))
    (encode-decode (S.select keep .fst (encode .fst p)))
    ∙ cong decode (S.select-idempotent keep (encode .fst p))

  complement-annihilates : (keep : Monomial → Bool) (p : R .fst)
    → select (λ m → not (keep m)) .fst (select keep .fst p) ≡ 0r
  complement-annihilates keep p = cong (λ z → decode (S.select (λ m → not (keep m)) .fst z))
    (encode-decode (S.select keep .fst (encode .fst p)))
    ∙ cong decode (S.complement-annihilates keep (encode .fst p))

  cover : (keep : Monomial → Bool) (p : R .fst)
    → select keep .fst p + select (λ m → not (keep m)) .fst p ≡ p
  cover keep p = cong decode (S.cover keep (encode .fst p)) ∙ decode-encode p

  module Subset (keep : Monomial → Bool) where
    discard = select (λ m → not (keep m))

    Group : AbGroup ℓ-zero
    Group = Group→AbGroup (kerGroup discard)
      (λ x y → kerGroup≡ discard (+Comm (x .fst) (y .fst)))

    inclusion : AbGroupHom Group GroupR
    inclusion = fst , makeIsGroupHom (λ _ _ → refl)

    project : AbGroupHom GroupR Group
    project .fst p = select keep .fst p , complement-annihilates keep p
    project .snd = makeIsGroupHom λ p q → kerGroup≡ discard
      (IsGroupHom.pres· (select keep .snd) p q)

    fixed : (p : Group .fst) → select keep .fst (p .fst) ≡ p .fst
    fixed p = sym (+IdR (select keep .fst (p .fst)))
      ∙ cong (select keep .fst (p .fst) +_) (sym (p .snd)) ∙ cover keep (p .fst)

    retract : (p : Group .fst) → project .fst (inclusion .fst p) ≡ p
    retract p = kerGroup≡ discard (fixed p)

    encoded-fixed : (p : Group .fst)
      → S.select keep .fst (encode .fst (p .fst)) ≡ encode .fst (p .fst)
    encoded-fixed p = sym (encode-decode (S.select keep .fst (encode .fst (p .fst))))
      ∙ cong (encode .fst) (fixed p)

  module Multiplication (left right target : Monomial → Bool)
    (closed : (m n : Monomial) → left m ≡ true → right n ≡ true
      → target (m FCM.· n) ≡ true) where
    module Left = Subset left
    module Right = Subset right
    module Target = Subset target
    private
      discardC = S.select (λ m → not (target m))

      basis-zero : (m n : Monomial) (a b : Bool)
        → discardC .fst (S.select left .fst (base m a) C.· S.select right .fst (base n b)) ≡ C.0r
      basis-zero m n a b = cases (left m) (right n) refl refl
        where
        cases : (c d : Bool) → left m ≡ c → right n ≡ d
          → discardC .fst (S.select left .fst (base m a) C.· S.select right .fst (base n b)) ≡ C.0r
        cases false d absent any = cong (discardC .fst)
          (cong (C._· S.select right .fst (base n b)) (S.select-excluded left m a absent)
           ∙ CT.0LeftAnnihilates (S.select right .fst (base n b)))
          ∙ IsGroupHom.pres1 (discardC .snd)
        cases true false present absent = cong (discardC .fst)
          (cong (C._·_ (S.select left .fst (base m a))) (S.select-excluded right n b absent)
           ∙ CT.0RightAnnihilates (S.select left .fst (base m a)))
          ∙ IsGroupHom.pres1 (discardC .snd)
        cases true true presentL presentR = cong (discardC .fst)
          (cong₂ C._·_ (S.select-included left m a presentL) (S.select-included right n b presentR))
          ∙ S.select-excluded (λ z → not (target z)) (m FCM.· n) (a B.· b)
              (cong not (closed m n presentL presentR))

      projected-zero : (p q : Coefficients .fst)
        → discardC .fst (S.select left .fst p C.· S.select right .fst q) ≡ C.0r
      projected-zero = S.bilinear-vanishes S.Total
        (λ p q → discardC .fst (S.select left .fst p C.· S.select right .fst q))
        (λ p q r → refl)
        (λ p q r → cong (discardC .fst)
          (C.·DistR+ (S.select left .fst p) (S.select right .fst q) (S.select right .fst r)))
        basis-zero

    product : Left.Group .fst → Right.Group .fst → Target.Group .fst
    product p q = (p .fst · q .fst) ,
      (cong (λ z → decode (discardC .fst z)) (IsCommRingHom.pres· (encode .snd) (p .fst) (q .fst))
       ∙ cong decode
          (cong (discardC .fst) (cong₂ C._·_ (sym (Left.encoded-fixed p)) (sym (Right.encoded-fixed q)))
           ∙ projected-zero (encode .fst (p .fst)) (encode .fst (q .fst))))

    leftLinear : (q : Right.Group .fst) → AbGroupHom Left.Group Target.Group
    leftLinear q = (λ p → product p q) , makeIsGroupHom λ p p′ →
      kerGroup≡ Target.discard (·DistL+ (p .fst) (p′ .fst) (q .fst))

    rightLinear : (p : Left.Group .fst) → AbGroupHom Right.Group Target.Group
    rightLinear p = product p , makeIsGroupHom λ q q′ →
      kerGroup≡ Target.discard (·DistR+ (p .fst) (q .fst) (q′ .fst))
