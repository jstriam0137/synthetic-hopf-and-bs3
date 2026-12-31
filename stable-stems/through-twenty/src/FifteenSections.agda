{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSections where

-- Read the same splitting on every stable sphere and every
-- sphere-spectrum truncation that retains degree fifteen.

open import Cubical.Foundations.Prelude

private module FifteenCoordinates where
  -- An explicit normal form for every product of positive-dimensional
  -- elements landing in the fifteenth section. Every such expression
  -- occurs, even before testing the independence of its two values.
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import EighthClassification using (Klein)
  open import SpectrumCharts using (G)
  open SpectrumCharts.Products using (image)
  open import FifteenDecomposables using (H; mapη; Inputs; factor; multiply; factors; insert; realizes)
  import FifteenEta as Eta
  import FourteenBinary as B
  import FourteenStable as S
  import CyclicAxes

  private
    module A = GroupStr (snd H)
    module X = CyclicAxes.With 0 0 S.chart
    module Y = X.Map mapη
    e = fst S.chart

  ησ² ηκ : fst H
  ησ² = image 15 0 Eta.ησ²
  ηκ = image 15 0 Eta.ηκ

  coordinates : Inputs → fst Klein
  coordinates a = invEq e (factor a)

  value : fst Klein → fst H
  value c = (pos (fst (fst c)) ℤ[ H ]· ησ²) A.· (pos (fst (snd c)) ℤ[ H ]· ηκ)

  witness : fst Klein → Inputs
  witness c = insert (fst e c)

  abstract
    first : fst mapη X.left ≡ ησ²
    first = cong (fst mapη) S.square

    second : fst mapη X.right ≡ ηκ
    second = cong (fst mapη) S.kappa ∙ cong (image 15 0) B.eta

    normal : (a : Inputs) → multiply a ≡ value (coordinates a)
    normal a = factors a ∙ Y.evaluate (factor a)
      ∙ cong₂ A._·_ (cong (pos (X.i (factor a)) ℤ[ H ]·_) first)
        (cong (pos (X.j (factor a)) ℤ[ H ]·_) second)

    realize : (c : fst Klein) → multiply (witness c) ≡ value c
    realize c = realizes (fst e c) ∙ Y.evaluate (fst e c)
      ∙ cong₂ A._·_ (cong (pos (X.i (fst e c)) ℤ[ H ]·_) first)
        (cong (pos (X.j (fst e c)) ℤ[ H ]·_) second)
      ∙ cong value (retEq e c)

    reduce : ησ² ≡ A.1g → (a : Inputs) →
      multiply a ≡ pos (fst (snd (coordinates a))) ℤ[ H ]· ηκ
    reduce p a = factors a ∙ Y.second (first ∙ p) second (factor a)

open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isPropIsInKer)
open import StableStems.Range using (module Stem)
open import StemThree.FiniteFamilyBound using (Bound)
open import SpectrumCharts using (G; from-base)
open import DyadicPowers using (dyadic; natural)
open import ReadPrimary using (Primary)
open import FifteenBinary public using (K; L; all-binary; double-on-complement; comparison)
import FifteenBinary as Base
import FifteenDecomposables as P
module C = FifteenCoordinates
import ReadPrimary

private
  A = Stem.G 15 0
  module B = GroupStr (snd L)
  module H = GroupStr (snd K)
  module M = GroupStr (snd P.H)

  small : (x : fst K) → dyadic K 6 x ≡ H.1g
  small x = Σ≡Prop (isPropIsInKer (Base.Test.mul 6)) (natural incl 6 x ∙ snd x)
    where
    incl : GroupHom K A
    incl = fst , makeIsGroupHom (λ _ _ → refl)

  odd : (k : ℕ) (y : fst L) → dyadic L k y ≡ B.1g → y ≡ B.1g
  odd k y p = Σ≡Prop (λ _ → T.squash₁)
    (Base.no-torsion k (fst y) (snd y) (sym (natural incl k y) ∙ cong fst p))
    where
    incl : GroupHom L A
    incl = fst , makeIsGroupHom (λ _ _ → refl)

module Along {X : Group₀} (e : GroupEquiv A X) where
  module R = ReadPrimary.Along K L A Base.splitting 6 small odd e
  open R public using (chart; binary; complement; put; vanishes; read; detects)

  bound : Bound 64 (Σ[ x ∈ fst X ] Primary X x)
  bound = R.bound Base.bound

module Sphere (k : ℕ) = Along (Stem.stabilize 15 k)
module Section (k : ℕ) = Along (from-base 15 k)

module Products where
  open P public using (Inputs; multiply; mapη)
  open Section 0 using (binary; put; complement; vanishes; read)

  coordinate : Inputs → fst K
  coordinate a = fst binary (multiply a)

  abstract
    primary : (a : Inputs) → Primary (G 15 0) (multiply a)
    primary a = T.∣ 1 , cong (multiply a M.·_) (sym (M.·IdR _)) ∙ P.period a ∣₁

    outside : (a : Inputs) → fst complement (multiply a) ≡ B.1g
    outside a = vanishes _ (primary a)

    evaluate : (a : Inputs) → fst put (coordinate a) ≡ multiply a
    evaluate a = read _ (primary a)

    normal : (a : Inputs) → coordinate a ≡ fst binary (C.value (C.coordinates a))
    normal a = cong (fst binary) (C.normal a)
