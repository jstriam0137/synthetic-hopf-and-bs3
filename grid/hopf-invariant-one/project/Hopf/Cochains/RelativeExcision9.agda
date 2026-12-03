{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.RelativeExcision9 where

-- A map between two actual cochain pullback squares is an equivalence
-- when it is so on the two pieces and their intersection.  The full
-- matching-path comparison is constructed from ordinary hProp incidence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Cochains.SectionPullback
open import Hopf.Cochains.PullbackComparison
import Hopf.Cochains.BoundedCochains as Cochains

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) where

  module C = Cochains.Construction Cell proper inclusive weaken rank
  open C

  Inclusion : Region → Region → Type ℓ
  Inclusion V U = (p : Cell) → V p → U p

  module Diagram
    (U L R O V M N P : Region)
    (propU : (p : Cell) → isProp (U p))
    (propL : (p : Cell) → isProp (L p))
    (propR : (p : Cell) → isProp (R p))
    (propV : (p : Cell) → isProp (V p))
    (lu : Inclusion L U) (ru : Inclusion R U)
    (ol : Inclusion O L) (orr : Inclusion O R)
    (lv : Inclusion M V) (rv : Inclusion N V)
    (pm : Inclusion P M) (pn : Inclusion P N)
    (uv : Inclusion V U) (lm : Inclusion M L)
    (rn : Inclusion N R) (op : Inclusion P O)
    where

    oldPath : I → Inclusion O U
    oldPath i p o = propU p (lu p (ol p o)) (ru p (orr p o)) i

    newPath : I → Inclusion P V
    newPath i p o = propV p (lv p (pm p o)) (rv p (pn p o)) i

    topLeftPath : I → Inclusion M U
    topLeftPath i p m = propU p (lu p (lm p m)) (uv p (lv p m)) i

    topRightPath : I → Inclusion N U
    topRightPath i p n = propU p (ru p (rn p n)) (uv p (rv p n)) i

    leftEdgePath : I → Inclusion P L
    leftEdgePath i p o = propL p (ol p (op p o)) (lm p (pm p o)) i

    rightEdgePath : I → Inclusion P R
    rightEdgePath i p o = propR p (orr p (op p o)) (rn p (pn p o)) i

    rawLeft : Path (Inclusion P U)
      (λ p o → lu p (ol p (op p o))) (λ p o → lu p (lm p (pm p o)))
    rawLeft i p o = lu p (leftEdgePath i p o)

    rawMiddle : Path (Inclusion P U)
      (λ p o → lu p (ol p (op p o))) (λ p o → ru p (orr p (op p o)))
    rawMiddle i p o = oldPath i p (op p o)

    rawRight : Path (Inclusion P U)
      (λ p o → ru p (orr p (op p o))) (λ p o → ru p (rn p (pn p o)))
    rawRight i p o = ru p (rightEdgePath i p o)

    rawComposite : Path (Inclusion P U)
      (λ p o → lu p (lm p (pm p o))) (λ p o → ru p (rn p (pn p o)))
    rawComposite = (sym rawLeft ∙ rawMiddle) ∙ rawRight

    rawNew : Path (Inclusion P U)
      (λ p o → uv p (lv p (pm p o))) (λ p o → uv p (rv p (pn p o)))
    rawNew i p o = uv p (newPath i p o)

    rawSquare : PathP
      (λ i → Path (Inclusion P U) (λ p o → topLeftPath i p (pm p o))
        (λ p o → topRightPath i p (pn p o))) rawComposite rawNew
    rawSquare = isProp→PathP
      (λ i → isProp→isSet (isPropΠ (λ p → isPropΠ (λ _ → propU p))) _ _)
      rawComposite rawNew

    module Target (X : Type ℓ) where

      squareOld9 : (s : Cochain9 U X)
        → res9 ol {X = X} (res9 lu s) ≡ res9 orr (res9 ru s)
      squareOld9 s i = res9 (oldPath i) s

      squareNew9 : (s : Cochain9 V X)
        → res9 pm {X = X} (res9 lv s) ≡ res9 pn (res9 rv s)
      squareNew9 s i = res9 (newPath i) s

      leftNaturality9 : (s : Cochain9 L X)
        → res9 op {X = X} (res9 ol s) ≡ res9 pm (res9 lm s)
      leftNaturality9 s i = res9 (leftEdgePath i) s

      rightNaturality9 : (s : Cochain9 R X)
        → res9 op {X = X} (res9 orr s) ≡ res9 pn (res9 rn s)
      rightNaturality9 s i = res9 (rightEdgePath i) s

      topLeft9 : (s : Cochain9 U X)
        → res9 lm {X = X} (res9 lu s) ≡ res9 lv (res9 uv s)
      topLeft9 s i = res9 (topLeftPath i) s

      topRight9 : (s : Cochain9 U X)
        → res9 rn {X = X} (res9 ru s) ≡ res9 rv (res9 uv s)
      topRight9 s i = res9 (topRightPath i) s

      matching9 : (s : Cochain9 U X)
        → res9 pm {X = X} (res9 lm (res9 lu s))
          ≡ res9 pn (res9 rn (res9 ru s))
      matching9 s =
        (sym (leftNaturality9 (res9 lu s)) ∙ cong (res9 op) (squareOld9 s))
          ∙ rightNaturality9 (res9 ru s)

      mappedComposite9 : (s : Cochain9 U X)
        → cong (λ a → res9 a {X = X} s) rawComposite ≡ matching9 s
      mappedComposite9 s =
        cong-∙ (λ a → res9 a s) (sym rawLeft ∙ rawMiddle) rawRight
        ∙ cong (λ p → p ∙ cong (λ a → res9 a s) rawRight)
          (cong-∙ (λ a → res9 a s) (sym rawLeft) rawMiddle)

      matchingSquare9 : (s : Cochain9 U X)
        → PathP (λ i → res9 pm {X = X} (topLeft9 s i)
          ≡ res9 pn (topRight9 s i))
          (matching9 s) (squareNew9 (res9 uv s))
      matchingSquare9 s = toPathP
        (cong (transport (λ i → Family i)) (sym (mappedComposite9 s))
          ∙ fromPathP mappedSquare)
        where
        Family : I → Type ℓ
        Family i = res9 pm {X = X} (topLeft9 s i) ≡ res9 pn (topRight9 s i)
        mappedSquare : PathP Family
          (cong (λ a → res9 a {X = X} s) rawComposite)
          (squareNew9 (res9 uv s))
        mappedSquare i j = res9 (rawSquare i j) s

      comparison9 : isEquiv (res9 lm {X = X}) → isEquiv (res9 rn {X = X})
        → isEquiv (res9 op {X = X})
        → Pullback (res9 ol {X = X}) (res9 orr {X = X})
          ≃ Pullback (res9 pm {X = X}) (res9 pn {X = X})
      comparison9 eL eR eO = pullbackEquiv
        (res9 ol {X = X}) (res9 orr {X = X}) (res9 pm {X = X}) (res9 pn {X = X})
        (res9 lm , eL) (res9 rn , eR) (res9 op , eO)
        leftNaturality9 rightNaturality9

      abstract
        relative9 :
          IsPullback {lb = res9 ol {X = X}} {rb = res9 orr {X = X}}
            (res9 lu {X = X}) (res9 ru {X = X}) squareOld9
          → IsPullback {lb = res9 pm {X = X}} {rb = res9 pn {X = X}}
            (res9 lv {X = X}) (res9 rv {X = X}) squareNew9
          → isEquiv (res9 lm {X = X}) → isEquiv (res9 rn {X = X})
          → isEquiv (res9 op {X = X}) → isEquiv (res9 uv {X = X})
        relative9 oldPB newPB eL eR eO = relativePullback
          (res9 lu {X = X}) (res9 ru {X = X}) (res9 ol {X = X}) (res9 orr {X = X}) squareOld9
          (res9 lv {X = X}) (res9 rv {X = X}) (res9 pm {X = X}) (res9 pn {X = X}) squareNew9
          oldPB newPB (comparison9 eL eR eO) (res9 uv {X = X})
          (λ s i → topLeft9 s i , topRight9 s i , matchingSquare9 s i)
