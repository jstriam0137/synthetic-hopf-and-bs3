{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSevenEta where

-- A specified involution on S⁷ whose double suspension is nonzero.

open import Cubical.Foundations.Prelude

private module EighteenEtaTransport where
  -- Compare the two suspension conventions by induction and factor
  -- the long chain at S¹⁹. No reduction of an iterated sphere map.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
  open import SuspensionComposition using (S; iterate; raise)
  open import SpectrumDescent using (outer)
  open import SuspendedEtaChain using (η₃)
  open import StableStems.ClassicalLow using (first)
  open import StableStems.Range using (module Stem)
  open import ThreeByThree using (send; Period)
  open import StemSeven.Cyclic120 using (module Chart)
  open import SuspensionThrough using (split)
  import IndexedSuspensions as I
  import RightSuspension
  import StemSeven.EtaPre as Pre

  private
    module A = RightSuspension.Along 22 23 6 (raise 3 2 20 η₃) using (by; after; natural)
    module C = Chart 1 (Stem.G 1 21) (first 21)

  X = π'Gr 23 (S₊∙ 7)
  Y = π'Gr 24 (S₊∙ 7)
  y = fst A.by
  double = iterate 24 6 2
  late = iterate 26 8 37
  to-stable = iterate 23 6 12
  f = fst (fst (Stem.stabilize 17 27))
  η₆₂ = raise 3 2 59 η₃
  mul = Pre.With.At.by η₆₂ (S₊∙ 46)
  private
    abstract
      compare : (m d k : ℕ) (x : π' (suc (suc m)) (S d)) →
        I.Classes.pack (k + suc m) (k + d) (fst (iterate (suc m) d k) x) ≡
          I.Classes.pack (suc (k + m)) (k + d) (fst (outer m d k) x)
      compare m d zero x = refl
      compare m d (suc k) x = cong I.Classes.step (compare m d k x)

      raised : (x : fst X) → fst (outer 22 6 39) x ≡ f (fst to-stable x)
      raised x = I.Classes.unpack 62 45 (fst (outer 22 6 39) x) (f (fst to-stable x))
        (sym (compare 22 6 39 x) ∙ split 23 6 12 27 x
          ∙ sym (I.through 17 0 27 (fst to-stable x)))

      mark : raise 23 22 39 (raise 3 2 20 η₃) ≡ η₆₂
      mark = I.Maps.unpack 62 61 (raise 23 22 39 (raise 3 2 20 η₃)) η₆₂
        (sym (I.combine 3 2 20 39 η₃))

      after : (x : fst Y) → fst (outer 23 6 39) x ≡ fst late (fst double x)
      after x = I.Classes.unpack 63 45 (fst (outer 23 6 39) x) (fst late (fst double x))
        (sym (compare 23 6 39 x) ∙ split 24 6 2 37 x)

  abstract
    two : (x : fst X) → Period 2 Y (y x)
    two = T.elim (λ _ → T.isSetPathImplicit) λ g →
      send {n = 2} (π'∘∙Hom 24 g) T.∣ raise 3 2 21 η₃ ∣₂ (C.period _)

    read : (x : fst X) → fst late (fst double (y x)) ≡ fst mul (f (fst to-stable x))
    read x = sym (after (y x)) ∙ A.natural 39 x ∙ cong (fst (A.after 39)) (raised x)
      ∙ cong (λ g → fst (Pre.With.At.by g (S₊∙ 46)) (f (fst to-stable x))) mark

open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import ThreeByThree using (Period)
open import NuStarPrimary using (module P)
open import SeventeenSevenProduct using (point; live)
open EighteenEtaTransport public using (double)
module R = EighteenEtaTransport
open IsGroupHom

y : fst R.Y
y = R.y point
stable = compGroupHom R.late P.binary

abstract
  two : Period 2 R.Y y
  two = R.two point

  detected : ¬ isInKer stable (fst double y)
  detected z = live (cong (fst P.binary) (sym (R.read point)) ∙ z)

  survives : ¬ isInKer double y
  survives z = detected (cong (fst stable) z ∙ pres1 (snd stable))
