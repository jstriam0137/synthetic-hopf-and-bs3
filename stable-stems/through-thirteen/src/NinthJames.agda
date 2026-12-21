{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NinthJames where

-- The James–Hopf invariant is independent of every admissible choice
-- in degree 12. It is the quotient by the distinguished line, followed
-- by the inclusion of the subgroup of order two in π₁₂(S⁵).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero; fzero≠fone)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; IsGroupHom; isInIm; isSurjective; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; GroupEquiv→GroupHom; makeIsGroupHom; isInjective→isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemThree.CyclicPower using (module Generated)
open import NineGeometric using (A; U; target; nonzero; twice)
open import NineGeometricKernel using (b)
open import NineDetector using (Choice; two; module Complements)
open import MuClassification using (C₂; K; SplitCharts; module Charts; simultaneous)
open import LowClassification using (eleven-two)
open import NinthSelector using (Outside)
open import NinthSearch using (test; discrete)
import NineGeometric as Geo
import NineGeometricKernel as Kernel
import JamesTest
import StemSeven.RimRunJames as Pairs
open IsGroupHom

private
  module X = GroupStr (snd A)
  module Y = GroupStr (snd U)
  module C = GroupStr (snd C₂)
  o i : fst C₂
  o = 0 , tt
  i = 1 , tt
  u v : fst K
  u = i , o
  v = o , i

  bit : {P : Type₀} → Dec P → fst C₂
  bit (yes _) = i
  bit (no _) = o

  value : fst A → fst C₂
  value x = bit (test x)

  by-cases : {P Q R : Type₀} → Dec P → Dec Q → (P → R) → (Q → R)
    → (¬ ((¬ P) × (¬ Q))) → R
  by-cases (yes p) _ f _ _ = f p
  by-cases (no _) (yes q) _ g _ = g q
  by-cases (no p) (no q) _ _ r = Empty.rec (r (p , q))

inclusion : GroupHom C₂ U
inclusion = Generated.hom U target 1 twice

abstract
  marked : fst inclusion i ≡ target
  marked = Y.·IdR target

  faithful : isInjective inclusion
  faithful = ℤ/2-elim {A = λ k → fst inclusion k ≡ Y.1g → k ≡ o}
    (λ _ → refl) (λ p → Empty.rec (nonzero (sym marked ∙ p)))

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  open Geo.On h p using (H; realizes; detects)

  abstract
    bottom : fst H b ≡ Y.1g
    bottom = Kernel.On.killed h p (fst (fst eleven-two) (1 , tt))

  private
    module In (t : SplitCharts) where
      e = Charts.twelve-three t
      f = compGroupHom (GroupEquiv→GroupHom e) H
      enum = Complements.enumerate t
      abstract
        same : (j : fst C₂) → fst f (j , i) ≡ fst f v
        same = ℤ/2-elim {A = λ j → fst f (j , i) ≡ fst f v} refl
          (pres· (snd f) u v ∙ cong (Y._· fst f v)
            (cong (fst H) (Charts.mark t) ∙ bottom) ∙ Y.·IdL _)

        uniform : (x : Choice) → fst H (fst x) ≡ fst f v
        uniform x = cong (λ z → fst H (fst z)) (sym (secEq enum x)) ∙ same (invEq enum x)

    abstract
      common : (x y : Choice) → fst H (fst x) ≡ fst H (fst y)
      common x y = T.rec (Y.is-set _ _) (λ t → In.uniform t x ∙ sym (In.uniform t y)) simultaneous

  abstract
    outside : (x : fst A) → fst H x ≡ target → Outside x
    outside x e = detects x e , λ r → nonzero (sym e ∙ cong (fst H) r ∙ bottom)

    hits : (x : Choice) → fst H (fst x) ≡ target
    hits x = T.rec (Y.is-set _ _) (λ { (y , e) → common x (y , outside y e) ∙ e }) realizes

    factor : (x : fst A) → fst H x ≡ fst inclusion (value x)
    factor x = decide (test x)
      where
      decide : (d : Dec (Outside x)) → fst H x ≡ fst inclusion (bit d)
      decide (yes y) = hits (x , y) ∙ sym marked
      decide (no y) = by-cases (discrete x X.1g) (discrete x b)
        (λ r → cong (fst H) r ∙ pres1 (snd H)) (λ r → cong (fst H) r ∙ bottom) y
        ∙ sym (pres1 (snd inclusion))

    additive : (x y : fst A) → value (x X.· y) ≡ value x C.· value y
    additive x y = isInjective→isMono inclusion faithful {value (x X.· y)} {value x C.· value y}
      (sym (factor (x X.· y)) ∙ pres· (snd H) x y
        ∙ cong₂ Y._·_ (factor x) (factor y) ∙ sym (pres· (snd inclusion) (value x) (value y)))

quotient : GroupHom A C₂
fst quotient = value
snd quotient = makeIsGroupHom λ x y → T.rec (C.is-set _ _)
  (λ { (h , p) → On.additive h p x y }) Pairs.extension

abstract
  on-complement : (x : Choice) → fst quotient (fst x) ≡ i
  on-complement x = decide (test (fst x))
    where
    decide : (d : Dec (Outside (fst x))) → bit d ≡ i
    decide (yes _) = refl
    decide (no e) = Empty.rec (e (snd x))

  select : (x : fst A) → fst quotient x ≡ i → Choice
  select x eq = x , decide (test x) eq
    where
    decide : (d : Dec (Outside x)) → bit d ≡ i → Outside x
    decide (yes p) _ = p
    decide (no _) p = Empty.rec (fzero≠fone p)

  onto : isSurjective quotient
  onto = ℤ/2-elim {A = λ k → isInIm quotient k}
    T.∣ X.1g , pres1 (snd quotient) ∣₁
    (T.map (λ e → let x = fst e fzero in fst x , on-complement x) two)

  independent : (h k : JamesTest.James)
    (p : JamesTest.Agreement h) (q : JamesTest.Agreement k) (x : fst A)
    → fst (Geo.On.H h p) x ≡ fst (Geo.On.H k q) x
  independent h k p q x = On.factor h p x ∙ sym (On.factor k q x)
