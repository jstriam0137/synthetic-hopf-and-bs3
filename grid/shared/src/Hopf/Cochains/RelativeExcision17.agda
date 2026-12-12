{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.RelativeExcision17 where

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

      squareOld17 : (s : Cochain17 U X)
        → res17 ol {X = X} (res17 lu s) ≡ res17 orr (res17 ru s)
      squareOld17 s i = res17 (oldPath i) s

      squareNew17 : (s : Cochain17 V X)
        → res17 pm {X = X} (res17 lv s) ≡ res17 pn (res17 rv s)
      squareNew17 s i = res17 (newPath i) s

      leftNaturality17 : (s : Cochain17 L X)
        → res17 op {X = X} (res17 ol s) ≡ res17 pm (res17 lm s)
      leftNaturality17 s i = res17 (leftEdgePath i) s

      rightNaturality17 : (s : Cochain17 R X)
        → res17 op {X = X} (res17 orr s) ≡ res17 pn (res17 rn s)
      rightNaturality17 s i = res17 (rightEdgePath i) s

      topLeft17 : (s : Cochain17 U X)
        → res17 lm {X = X} (res17 lu s) ≡ res17 lv (res17 uv s)
      topLeft17 s i = res17 (topLeftPath i) s

      topRight17 : (s : Cochain17 U X)
        → res17 rn {X = X} (res17 ru s) ≡ res17 rv (res17 uv s)
      topRight17 s i = res17 (topRightPath i) s

      matching17 : (s : Cochain17 U X)
        → res17 pm {X = X} (res17 lm (res17 lu s))
          ≡ res17 pn (res17 rn (res17 ru s))
      matching17 s =
        (sym (leftNaturality17 (res17 lu s)) ∙ cong (res17 op) (squareOld17 s))
          ∙ rightNaturality17 (res17 ru s)

      mappedComposite17 : (s : Cochain17 U X)
        → cong (λ a → res17 a {X = X} s) rawComposite ≡ matching17 s
      mappedComposite17 s =
        cong-∙ (λ a → res17 a s) (sym rawLeft ∙ rawMiddle) rawRight
        ∙ cong (λ p → p ∙ cong (λ a → res17 a s) rawRight)
          (cong-∙ (λ a → res17 a s) (sym rawLeft) rawMiddle)

      matchingSquare17 : (s : Cochain17 U X)
        → PathP (λ i → res17 pm {X = X} (topLeft17 s i)
          ≡ res17 pn (topRight17 s i))
          (matching17 s) (squareNew17 (res17 uv s))
      matchingSquare17 s = toPathP
        (cong (transport (λ i → Family i)) (sym (mappedComposite17 s))
          ∙ fromPathP mappedSquare)
        where
        Family : I → Type ℓ
        Family i = res17 pm {X = X} (topLeft17 s i) ≡ res17 pn (topRight17 s i)
        mappedSquare : PathP Family
          (cong (λ a → res17 a {X = X} s) rawComposite)
          (squareNew17 (res17 uv s))
        mappedSquare i j = res17 (rawSquare i j) s

      comparison17 : isEquiv (res17 lm {X = X}) → isEquiv (res17 rn {X = X})
        → isEquiv (res17 op {X = X})
        → Pullback (res17 ol {X = X}) (res17 orr {X = X})
          ≃ Pullback (res17 pm {X = X}) (res17 pn {X = X})
      comparison17 eL eR eO = pullbackEquiv
        (res17 ol {X = X}) (res17 orr {X = X}) (res17 pm {X = X}) (res17 pn {X = X})
        (res17 lm , eL) (res17 rn , eR) (res17 op , eO)
        leftNaturality17 rightNaturality17

      abstract
        relative17 :
          IsPullback {lb = res17 ol {X = X}} {rb = res17 orr {X = X}}
            (res17 lu {X = X}) (res17 ru {X = X}) squareOld17
          → IsPullback {lb = res17 pm {X = X}} {rb = res17 pn {X = X}}
            (res17 lv {X = X}) (res17 rv {X = X}) squareNew17
          → isEquiv (res17 lm {X = X}) → isEquiv (res17 rn {X = X})
          → isEquiv (res17 op {X = X}) → isEquiv (res17 uv {X = X})
        relative17 oldPB newPB eL eR eO = relativePullback
          (res17 lu {X = X}) (res17 ru {X = X}) (res17 ol {X = X}) (res17 orr {X = X}) squareOld17
          (res17 lv {X = X}) (res17 rv {X = X}) (res17 pm {X = X}) (res17 pn {X = X}) squareNew17
          oldPB newPB (comparison17 eL eR eO) (res17 uv {X = X})
          (λ s i → topLeft17 s i , topRight17 s i , matchingSquare17 s i)
