{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EvenFirstOccurrence where

-- For even sphere dimension 4 + 2r the first odd-primary class
-- is the suspension of the marked class in dimension 3 + 2r.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _^_)
open import Cubical.Data.Nat.Order using (_<_; ≤-trans; ≤-refl; ≤-sucℕ)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import PrimaryVanishing using (Free)
open import PrimeUnits using (Prime; units)
open import FirstWordRange using (Units)
import PrimaryVanishing
import FirstSuspension
import FirstOccurrence
import EvenFirstRange

-- The stem index is 1 + t and the sphere dimension is 4 + 2r.
EvenGroup : ℕ → ℕ → Group₀
EvenGroup t r = π'Gr (2 + (r · 2 + (2 + t))) (S₊∙ (2 + (r · 2 + 2)))

module With (q : ℕ) (u : Units q) (r : ℕ) where
  module F = FirstOccurrence.With q u using (module Below; module Odd; C; cutoff; p; stem)
  open F public using (p; C; cutoff; stem)
  module Range = EvenFirstRange.With q u r
  open Range public using (E; divide)

  module Below (t : ℕ) (small : t < cutoff) where
    abstract
      free : Free p (EvenGroup t r)
      free = PrimaryVanishing.At.along p (E t) (divide t (≤-trans ≤-sucℕ small))
        (F.Below.odd t small r)

      powers : (a : ℕ) → Free (p ^ a) (EvenGroup t r)
      powers = PrimaryVanishing.At.powers p {G = EvenGroup t r} free

  module First where
    module Odd = F.Odd r
    G = EvenGroup cutoff r
    module A = FirstSuspension.Image p
      (π'-comm (r · 2 + (2 + cutoff)) {A = S₊∙ (suc (r · 2 + 2))})
      (π'-comm (suc (r · 2 + (2 + cutoff))) {A = S₊∙ (2 + (r · 2 + 2))})
      (E cutoff) (divide cutoff ≤-refl)
    open A public using (module Primary; map)
    open A.Given Odd.reduced public using (equivalence; reduced; reduce; marked)

    chart : GroupEquiv C Primary.group
    chart = A.Given.chart Odd.reduced Odd.chart

    generator : fst G
    generator = fst map Odd.generator

    at-one : fst (fst (fst chart) fone) ≡ generator
    at-one = refl

    next = suspMapπ'Hom {A = S₊∙ (2 + (r · 2 + 2))} (2 + (r · 2 + (2 + cutoff)))

    from-odd : (x : fst C) → fst map (fst (fst (fst Odd.chart) x)) ≡ fst (fst (fst chart) x)
    from-odd x = refl

    to-odd : (x : fst C) → fst next (fst (fst (fst chart) x)) ≡
      fst (fst (fst (F.Odd.chart (suc r))) x)
    to-odd x = refl

    alive : ¬ generator ≡ GroupStr.1g (snd G)
    alive z = F.Odd.alive (suc r) (cong (fst next) z ∙ IsGroupHom.pres1 (snd next))

module At (q : ℕ) (prime : Prime (3 + q)) (r : ℕ) = With q (units q prime) r
