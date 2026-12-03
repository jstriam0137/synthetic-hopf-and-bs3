{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.TensorContraction where

-- Explicit characteristic-two contractions tensor together. The
-- tensor differential and homotopy are actual maps of the pinned
-- tensor-product HIT; all identities hold on every tensor element.
-- Grading and module structures can be supplied by an application.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

record Contracted {ℓ} (A : AbGroup ℓ) : Type ℓ where
  private module G = AbGroupStr (A .snd)
  field
    differential homotopy projection : AbGroupHom A A
    double-zero : (x : A .fst) → G._+_ x x ≡ G.0g
    differential-squared : (x : A .fst) → differential .fst (differential .fst x) ≡ G.0g
    differential-projection : (x : A .fst) → differential .fst (projection .fst x) ≡ G.0g
    projection-differential : (x : A .fst) → projection .fst (differential .fst x) ≡ G.0g
    projection-squared : (x : A .fst) → projection .fst (projection .fst x) ≡ projection .fst x
    contraction : (x : A .fst)
      → G._+_ (differential .fst (homotopy .fst x)) (homotopy .fst (differential .fst x))
        ≡ G._+_ x (projection .fst x)

module Exactness {ℓ} (A : AbGroup ℓ) (C : Contracted A) where
  open Contracted C
  private
    module G = AbGroupStr (A .snd)
    d = differential .fst
    h = homotopy .fst
    p = projection .fst

  primitive-for-cycle : (x : A .fst) → d x ≡ G.0g → p x ≡ G.0g → d (h x) ≡ x
  primitive-for-cycle x closed projected = sym (G.+IdR (d (h x)))
    ∙ cong (G._+_ (d (h x)))
        (sym (cong h closed ∙ IsGroupHom.pres1 (homotopy .snd)))
    ∙ contraction x ∙ cong (G._+_ x) projected ∙ G.+IdR x

module Additive {ℓ} (A : AbGroup ℓ)
  (double-zero : (x : A .fst) → AbGroupStr._+_ (A .snd) x x ≡ AbGroupStr.0g (A .snd)) where
  open AbGroupStr (A .snd)

  cancel-middle : (x y z : A .fst) → (x + y) + (y + z) ≡ x + z
  cancel-middle x y z = cong ((x + y) +_) (+Comm y z)
    ∙ move4 x y z y _+_ +Assoc +Comm
    ∙ cong ((x + z) +_) (double-zero y) ∙ +IdR (x + z)

  eight : (u v w t z : A .fst)
    → ((u + z) + (0g + v)) + ((w + 0g) + (z + t)) ≡ (u + w) + (v + t)
  eight u v w t z = cong₂ _+_
      (cong ((u + z) +_) (+IdL v)) (cong (_+ (z + t)) (+IdR w))
    ∙ move4 (u + z) v w (z + t) _+_ +Assoc +Comm
    ∙ cong₂ _+_
      (sym (+Assoc u z w) ∙ cong (u +_) (+Comm z w) ∙ +Assoc u w z)
      (+Assoc v z t ∙ cong (_+ t) (+Comm v z) ∙ sym (+Assoc z v t))
    ∙ cancel-middle (u + w) z (v + t)

module Tensor {ℓ ℓ′} (A : AbGroup ℓ) (B : AbGroup ℓ′)
  (CA : Contracted A) (CB : Contracted B) where
  private
    module AG = AbGroupStr (A .snd)
    module BG = AbGroupStr (B .snd)
    module AC = Contracted CA
    module BC = Contracted CB
    da = AC.differential .fst
    ha = AC.homotopy .fst
    pa = AC.projection .fst
    db = BC.differential .fst
    hb = BC.homotopy .fst
    pb = BC.projection .fst

  T : AbGroup (ℓ-max ℓ ℓ′)
  T = A ⨂ B
  private module G = AbGroupStr (T .snd)

  hom-agreement : ∀ {ℓ″} (U : AbGroup ℓ″) (f g : AbGroupHom T U)
    → ((a : A .fst) (b : B .fst) → f .fst (a ⊗ b) ≡ g .fst (a ⊗ b))
    → (x : T .fst) → f .fst x ≡ g .fst x
  hom-agreement U f g pure = ⊗elimProp
    (λ _ → AbGroupStr.is-set (U .snd) _ _) pure
    (λ x y px py → IsGroupHom.pres· (f .snd) x y
      ∙ cong₂ (AbGroupStr._+_ (U .snd)) px py
      ∙ sym (IsGroupHom.pres· (g .snd) x y))

  double-zero : (x : T .fst) → G._+_ x x ≡ G.0g
  double-zero = hom-agreement T (addGroupHom T T idGroupHom idGroupHom) trivGroupHom
    (λ a b → sym (⊗DistL+⊗ a a b)
      ∙ cong (λ z → z ⊗ b) (AC.double-zero a) ∙ ⊗AnnihilL b)

  differential : AbGroupHom T T
  differential = addGroupHom T T
    (inducedHom⨂ AC.differential idGroupHom) (inducedHom⨂ idGroupHom BC.differential)

  homotopy : AbGroupHom T T
  homotopy = addGroupHom T T
    (inducedHom⨂ AC.homotopy idGroupHom) (inducedHom⨂ AC.projection BC.homotopy)

  projection : AbGroupHom T T
  projection = inducedHom⨂ AC.projection BC.projection

  private
    d = differential .fst
    h = homotopy .fst
    p = projection .fst

  differential-squared : (x : T .fst) → d (d x) ≡ G.0g
  differential-squared = hom-agreement T (compGroupHom differential differential) trivGroupHom pure
    where
    pure : (a : A .fst) (b : B .fst) → d (d (a ⊗ b)) ≡ G.0g
    pure a b = IsGroupHom.pres· (differential .snd) (da a ⊗ b) (a ⊗ db b)
      ∙ cong₂ G._+_
          (cong₂ G._+_ (cong (λ z → z ⊗ b) (AC.differential-squared a) ∙ ⊗AnnihilL b) refl)
          (cong₂ G._+_ refl (cong (λ z → a ⊗ z) (BC.differential-squared b) ∙ ⊗AnnihilR a))
      ∙ cong₂ G._+_ (G.+IdL (da a ⊗ db b)) (G.+IdR (da a ⊗ db b))
      ∙ double-zero (da a ⊗ db b)

  differential-projection : (x : T .fst) → d (p x) ≡ G.0g
  differential-projection = hom-agreement T (compGroupHom projection differential) trivGroupHom
    (λ a b → cong₂ G._+_
      (cong (λ z → z ⊗ pb b) (AC.differential-projection a) ∙ ⊗AnnihilL (pb b))
      (cong (λ z → pa a ⊗ z) (BC.differential-projection b) ∙ ⊗AnnihilR (pa a))
      ∙ G.+IdR G.0g)

  projection-differential : (x : T .fst) → p (d x) ≡ G.0g
  projection-differential = hom-agreement T (compGroupHom differential projection) trivGroupHom
    (λ a b → IsGroupHom.pres· (projection .snd) (da a ⊗ b) (a ⊗ db b)
      ∙ cong₂ G._+_
        (cong (λ z → z ⊗ pb b) (AC.projection-differential a) ∙ ⊗AnnihilL (pb b))
        (cong (λ z → pa a ⊗ z) (BC.projection-differential b) ∙ ⊗AnnihilR (pa a))
      ∙ G.+IdR G.0g)

  projection-squared : (x : T .fst) → p (p x) ≡ p x
  projection-squared = hom-agreement T (compGroupHom projection projection) projection
    (λ a b → cong₂ _⊗_ (AC.projection-squared a) (BC.projection-squared b))

  private
    pure-contraction : (a : A .fst) (b : B .fst)
      → G._+_ (d (h (a ⊗ b))) (h (d (a ⊗ b))) ≡ G._+_ (a ⊗ b) (p (a ⊗ b))
    pure-contraction a b = cong₂ G._+_
        (IsGroupHom.pres· (differential .snd) (ha a ⊗ b) (pa a ⊗ hb b))
        (IsGroupHom.pres· (homotopy .snd) (da a ⊗ b) (a ⊗ db b))
      ∙ cong₂ G._+_
        (cong (G._+_ ((da (ha a) ⊗ b) G.+ (ha a ⊗ db b)))
          (cong (G._+ (pa a ⊗ db (hb b)))
            (cong (λ z → z ⊗ hb b) (AC.differential-projection a) ∙ ⊗AnnihilL (hb b))))
        (cong (G._+ ((ha a ⊗ db b) G.+ (pa a ⊗ hb (db b))))
          (cong (G._+_ (ha (da a) ⊗ b))
            (cong (λ z → z ⊗ hb b) (AC.projection-differential a) ∙ ⊗AnnihilL (hb b))))
      ∙ Additive.eight T double-zero
        (da (ha a) ⊗ b) (pa a ⊗ db (hb b)) (ha (da a) ⊗ b)
        (pa a ⊗ hb (db b)) (ha a ⊗ db b)
      ∙ cong₂ G._+_
        (sym (⊗DistL+⊗ (da (ha a)) (ha (da a)) b)
          ∙ cong (λ z → z ⊗ b) (AC.contraction a)
          ∙ ⊗DistL+⊗ a (pa a) b)
        (sym (⊗DistR+⊗ (pa a) (db (hb b)) (hb (db b)))
          ∙ cong (λ z → pa a ⊗ z) (BC.contraction b)
          ∙ ⊗DistR+⊗ (pa a) b (pb b))
      ∙ Additive.cancel-middle T double-zero (a ⊗ b) (pa a ⊗ b) (pa a ⊗ pb b)

  contraction : (x : T .fst) → G._+_ (d (h x)) (h (d x)) ≡ G._+_ x (p x)
  contraction = hom-agreement T
    (addGroupHom T T (compGroupHom homotopy differential) (compGroupHom differential homotopy))
    (addGroupHom T T idGroupHom projection) pure-contraction

  contracted : Contracted T
  contracted .Contracted.differential = differential
  contracted .Contracted.homotopy = homotopy
  contracted .Contracted.projection = projection
  contracted .Contracted.double-zero = double-zero
  contracted .Contracted.differential-squared = differential-squared
  contracted .Contracted.differential-projection = differential-projection
  contracted .Contracted.projection-differential = projection-differential
  contracted .Contracted.projection-squared = projection-squared
  contracted .Contracted.contraction = contraction
