{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.MarkedSuspension where

-- Compare complete suspension cones by a path of their marked reference
-- points, equator operator, and constant paths.  A prescribed constant
-- homotopy supplies the square in the dependent record field.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.HITs.Susp.Base
open import Hopf.Cochains.SectionPullback
open import Hopf.Cochains.SuspensionDescent

private
  variable
    ℓA ℓL ℓR ℓB ℓZ ℓP ℓQ : Level

module Marked {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  (lb : L → B) (rb : R → B) where

  record Marks (Z : Type ℓZ) (P : Type ℓP)
    : Type (ℓ-max ℓZ (ℓ-max ℓP (ℓ-max ℓL (ℓ-max ℓR ℓB)))) where
    field
      reference : P → Pullback lb rb
      equator : (Z → P) → B
      constant : (p : P) → equator (constantFunction p) ≡ lb (fst (reference p))
  open Marks public

  meridianFunction : {Z : Type ℓZ} {P : Type ℓP} (g : Susp Z → P)
    → constantFunction (g north) ≡ constantFunction (g south)
  meridianFunction g i z = g (merid z i)

  readMarks : {Z : Type ℓZ} {P : Type ℓP} → Marks Z P → (Susp Z → P) → Pullback lb rb
  readMarks marks g = fst (reference marks (g north)) ,
    fst (snd (reference marks (g south))) ,
    (sym (constant marks (g north)) ∙ cong (equator marks) (meridianFunction g))
      ∙ (constant marks (g south) ∙ snd (snd (reference marks (g south))))

  reindex : {Z : Type ℓZ} {P : Type ℓP} {Q : Type ℓQ}
    → Marks Z Q → (P → Q) → Marks Z P
  reference (reindex marks a) p = reference marks (a p)
  equator (reindex marks a) t = equator marks (a ∘ t)
  constant (reindex marks a) p = constant marks (a p)

  module Comparison {Z : Type ℓZ} {P : Type ℓP} {Q : Type ℓQ}
    (before : Marks Z P) (after : Marks Z Q) (a : P → Q)
    (ends : (p : P) → reference before p ≡ reference after (a p)) where

    prescribed : (p : P)
      → equator before (constantFunction p) ≡ equator after (constantFunction (a p))
    prescribed p =
      (constant before p ∙ cong (λ cone → lb (fst cone)) (ends p))
        ∙ sym (constant after (a p))

    module Homotopy
      (w : (t : Z → P) → equator before t ≡ equator after (a ∘ t))
      (wc : (p : P) → w (constantFunction p) ≡ prescribed p) where

      constantSquare : (p : P) → PathP
        (λ i → w (constantFunction p) i ≡ lb (fst (ends p i)))
        (constant before p) (constant after (a p))
      constantSquare p = compPath→Square
        {p = w (constantFunction p)}
        {q = cong (λ cone → lb (fst cone)) (ends p)}
        {r = constant before p} {s = constant after (a p)}
        (cong (_∙ constant after (a p)) (wc p)
          ∙ compPathr-cancel (constant after (a p))
              (constant before p ∙ cong (λ cone → lb (fst cone)) (ends p)))

      marksPath : before ≡ reindex after a
      reference (marksPath i) p = ends p i
      equator (marksPath i) t = w t i
      constant (marksPath i) p = constantSquare p i

      stageNatural : (g : Susp Z → P) → readMarks before g ≡ readMarks after (a ∘ g)
      stageNatural g = cong (λ marks → readMarks marks g) marksPath

module DescentMarks
  {Z : Type ℓZ} {P : Type ℓP} {A : Type ℓA}
  {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  (al : A → L) (ar : A → R) (lb : L → B) (rb : R → B)
  (h : (a : A) → lb (al a) ≡ rb (ar a))
  (pb : IsPullback {lb = lb} {rb = rb} al ar h)
  (reference : P → A)
  (leftGood : isEquiv (λ p → al (reference p)))
  (rightGood : isEquiv (λ p → ar (reference p)))
  (overlapModel : (Z → P) ≃ B)
  (overlapConstant : (p : P) → equivFun overlapModel (constantFunction p)
    ≡ lb (al (reference p))) where

  module D = Descent al ar lb rb h pb reference leftGood rightGood overlapModel overlapConstant
  module M = Marked lb rb

  marks : M.Marks Z P
  M.reference marks p = pullbackMap {lb = lb} {rb = rb} al ar h (reference p)
  M.equator marks = equivFun overlapModel
  M.constant marks = overlapConstant

  chartReadback : (g : Susp Z → P)
    → equivFun D.pullbackChart (equivFun D.suspensionModel g) ≡ M.readMarks marks g
  chartReadback g = secEq D.pullbackChart
    (equivFun D.compareEnds (Iso.fun suspensionDataIso g))
