{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaSuspensionBridge where

-- Read precomposition by η₆₀ at the sphere used for detection.
-- This is the same operation as multiplication by η on the
-- fifteenth Postnikov section, transported to S⁴⁶.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq; _≃_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import StableStems.Range using (module Stem)
open import SuspendedEtaChain using (η₃)
open import SuspensionComposition using (S; raise; iterate)
open import SpectrumCharts using (class; from-base; G)
open SpectrumCharts.Products using (image)
open import ReadSuspensions using (on-class)
open import FifteenSpectrumSigns using (module EtaRight; eta-sign)
open import HopfWitnesses using (η₆₀)
import FifteenEta as Eta
import ReadPrecomposition
import IndexedSuspensions as I
open ST using (∣_∣₂)

private
  module A = Stem 14
  module B = Stem 15
  module R = ReadPrecomposition.Pre 31 30 16 (raise 3 2 28 η₃)

  abstract
    base : (z : fst (A.G 0)) → R.pull 0 (fst (iterate 29 15 1) z) ≡ fst Eta.product z
    base = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      sym (retEq e ∣ raise 29 15 1 g ∘∙ raise 3 2 28 η₃ ∣₂)
        ∙ cong (invEq e)
          (sym (EtaRight.evaluate (class 14 1 g) Eta.hopf (raise 29 15 1 g) (raise 3 2 27 η₃)
            (on-class 29 15 1 (from-base 14 1) g) (on-class 3 2 27 (from-base 1 14) η₃))
          ∙ eta-sign Eta.hopf (class 14 1 g) ∙ Eta.evaluate ∣ g ∣₂)
        ∙ retEq e (fst Eta.product ∣ g ∣₂)
      where
      e : fst (B.G 0) ≃ fst (G 15 0)
      e = fst (from-base 15 0)

private
  abstract
    stable15 : (x : fst (B.G 0)) → fst (fst (B.stabilize 29)) x ≡ fst (iterate 31 16 29) x
    stable15 x = I.Classes.unpack 60 45 (fst (fst (B.stabilize 29)) x)
      (fst (iterate 31 16 29) x) (I.through 15 0 29 x)

    stable14 : (x : fst (A.G 0)) → fst (fst (A.stabilize 30)) x ≡
      fst (iterate 30 16 29) (fst (iterate 29 15 1) x)
    stable14 x = I.Classes.unpack 59 45 (fst (fst (A.stabilize 30)) x)
      (fst (iterate 30 16 29) (fst (iterate 29 15 1) x)) (I.through 14 1 29 x)

    raised : η₆₀ ≡ raise 31 30 29 (raise 3 2 28 η₃)
    raised = I.Maps.unpack 60 59 η₆₀ (raise 31 30 29 (raise 3 2 28 η₃)) (I.combine 3 2 28 29 η₃)

abstract
  commutes : (x : fst (A.G 0)) → fst (fst (B.stabilize 29)) (fst Eta.product x) ≡
    R.pull 29 (fst (fst (A.stabilize 30)) x)
  commutes x = stable15 (fst Eta.product x)
    ∙ cong (fst (iterate 31 16 29)) (sym (base x))
    ∙ R.natural 29 (fst (iterate 29 15 1) x)
    ∙ cong (R.pull 29) (sym (stable14 x))

  at-stable : (x : fst (A.G 0)) → fst (fst (B.stabilize 29)) (fst Eta.product x) ≡
    ST.map (_∘∙ η₆₀) (fst (fst (A.stabilize 30)) x)
  at-stable x = commutes x ∙ cong (λ h → ST.map (_∘∙ h) (fst (fst (A.stabilize 30)) x)) (sym raised)

  -- Use the section law abstractly so Agda never reduces the
  -- inverse of a thirty-stage suspension on a representative.
  read-surjection : {X Y Z : Type} (e : X ≃ Y) (p : Y → Z) (f : X → Z) →
    ((x : X) → f x ≡ p (fst e x)) → (y : Y) → Σ[ x ∈ X ] p y ≡ f x
  read-surjection e p f h y = invEq e y , cong p (sym (secEq e y)) ∙ sym (h (invEq e y))

  at-class : (x : π' 60 (S₊∙ 46)) → Σ[ z ∈ fst (A.G 0) ]
    ST.map (_∘∙ η₆₀) x ≡ fst (fst (B.stabilize 29)) (fst Eta.product z)
  at-class = read-surjection (fst (A.stabilize 30)) (ST.map (_∘∙ η₆₀))
    (λ z → fst (fst (B.stabilize 29)) (fst Eta.product z))
    at-stable
