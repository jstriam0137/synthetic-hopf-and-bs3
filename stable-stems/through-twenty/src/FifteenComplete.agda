{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenComplete where

-- The long axis is the binary projection of the Toda class ρ.
-- The other axes come from ηκ and the two odd classes on S³.
-- The same choices give the lower spheres, all stable representatives
-- and all Postnikov sections in which the stem survives.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import StableStems.Range using (module Stem)

private module FifteenSelected where
  -- A choice of the long binary axis supplies the whole integral
  -- diagonal. The shorter binary axis is ηκ. Both odd axes are
  -- suspensions of the marked classes on S³.
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using
    (compGroupEquiv; idGroupEquiv; GroupEquivDirProd)
  open import SpectrumCharts using (G; from-base)
  open import DyadicPowers using (module Op; dyadic)
  open import FifteenStructure using (K; L; A; long-axis; ηκ)
  open import FifteenIntegral public using (Model; short)
  open import FifteenOdd using (Odd)
  open import FifteenOddMarked using (odd)
  open import FifteenLowMarked public using (eighteen-two; eighteen-three; nineteen-four)
  open import FifteenFifthMarked public using (twenty-five)
  import FifteenStructure as Stable
  import FifteenLongAxis as Axis
  import FifteenMiddle
  import FifteenSixIntegral as Six
  open IsGroupHom

  long : fst Model
  long = long-axis , Op.1g Odd

  private module Base = Stable.Along {A} idGroupEquiv using (module R; coordinate; order)
  include = Base.R.put

  module At (x : fst K) (order : ¬ (dyadic K 4 x ≡ Op.1g K)) where
    private
      binary = Axis.marked x order
      chart : GroupEquiv Stable.Model A
      chart = compGroupEquiv (GroupEquivDirProd (fst binary) idGroupEquiv) Base.R.chart

      abstract
        marked : fst (fst chart) Stable.mark ≡ ηκ
        marked = cong (fst include) (snd binary ∙ sym Base.coordinate)
          ∙ Base.R.read ηκ T.∣ 1 , Base.order ∣₁

    module Middle = FifteenMiddle.At chart marked
    open Middle public using
      (twenty-two-seven; twenty-three-eight; twenty-four-nine; twenty-five-ten;
       boundary; octonion; suspension; short-seven; sigma; whitehead; projects-nine; projects-ten)

    module Lower = Six.Given twenty-two-seven
    open Lower public renaming (chart to twenty-one-six; first to first-six)

    open Middle.Upper public using
      (twenty-nine-fourteen; thirty-fifteen; thirty-one-sixteen; raises; compatible)
      renaming (eleven to twenty-six-eleven; twelve to twenty-seven-twelve;
        thirteen to twenty-eight-thirteen; marked to short-twelve)

    stable : GroupEquiv Model A
    stable = compGroupEquiv (GroupEquivDirProd idGroupEquiv odd) chart

    abstract
      stable-long : fst (fst stable) long ≡ fst include x
      stable-long = cong (fst (fst Base.R.chart)) (≡-× (Axis.first x order) (pres1 (snd odd)))

      stable-short : fst (fst stable) short ≡ ηκ
      stable-short = cong (fst (fst chart)) (≡-× refl (pres1 (snd odd))) ∙ marked

    module Along {X : Group₀} (e : GroupEquiv A X) where
      equivalence : GroupEquiv Model X
      equivalence = compGroupEquiv stable e

      abstract
        first : fst (fst equivalence) long ≡ fst (fst e) (fst include x)
        first = cong (fst (fst e)) stable-long

        second : fst (fst equivalence) short ≡ fst (fst e) ηκ
        second = cong (fst (fst e)) stable-short

    module Sphere (k : ℕ) = Along (Stem.stabilize 15 k)
    module Section (k : ℕ) = Along (from-base 15 k)

    fifteenth-stem : (k : ℕ) → GroupEquiv Model (Stem.G 15 k)
    fifteenth-stem = Sphere.equivalence

    spectrum : (k : ℕ) → GroupEquiv Model (G 15 k)
    spectrum = Section.equivalence

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import SpectrumCharts using (G)
open import ChosenCharts using (C; _⊕_)
open import KleinKernel using (Klein)
open import FourteenBottomCharts public using (seventeen-two)
open FifteenSelected public using
  (Model; long; short; eighteen-three; nineteen-four; twenty-five)
open import FifteenStructure public using (ηκ)
open import RhoOrder public using (ρ; binary; member; specified) renaming (long to order)

module Charts = FifteenSelected.At binary order
open Charts public using
  (module Sphere; module Section; first-six; boundary; octonion; suspension;
   short-seven; sigma; whitehead; projects-nine; projects-ten; raises;
   compatible; short-twelve; stable-long; stable-short)

twenty-one-six : GroupEquiv ((C 4 ⊕ C 2) ⊕ C 3 ⊕ C 3 ⊕ C 5) (π'Gr 20 (S₊∙ 6))
twenty-one-six = Charts.twenty-one-six

twenty-two-seven : GroupEquiv (Klein ⊕ (C 8 ⊕ C 2) ⊕ C 3 ⊕ C 5) (π'Gr 21 (S₊∙ 7))
twenty-two-seven = Charts.twenty-two-seven

twenty-three-eight : GroupEquiv (Klein ⊕ Klein ⊕ (C 8 ⊕ C 2) ⊕ C 3 ⊕ C 5) (π'Gr 22 (S₊∙ 8))
twenty-three-eight = Charts.twenty-three-eight

twenty-four-nine : GroupEquiv (Klein ⊕ (C 16 ⊕ C 2) ⊕ C 3 ⊕ C 5) (π'Gr 23 (S₊∙ 9))
twenty-four-nine = Charts.twenty-four-nine

twenty-five-ten : GroupEquiv (C 2 ⊕ (C 16 ⊕ C 2) ⊕ C 3 ⊕ C 5) (π'Gr 24 (S₊∙ 10))
twenty-five-ten = Charts.twenty-five-ten

twenty-six-eleven : GroupEquiv ((C 16 ⊕ C 2) ⊕ C 3 ⊕ C 5) (π'Gr 25 (S₊∙ 11))
twenty-six-eleven = Charts.twenty-six-eleven

twenty-seven-twelve : GroupEquiv ((C 16 ⊕ C 2) ⊕ C 3 ⊕ C 5) (π'Gr 26 (S₊∙ 12))
twenty-seven-twelve = Charts.twenty-seven-twelve

twenty-eight-thirteen : GroupEquiv Model (π'Gr 27 (S₊∙ 13))
twenty-eight-thirteen = Charts.twenty-eight-thirteen

twenty-nine-fourteen : GroupEquiv Model (π'Gr 28 (S₊∙ 14))
twenty-nine-fourteen = Charts.twenty-nine-fourteen

thirty-fifteen : GroupEquiv Model (π'Gr 29 (S₊∙ 15))
thirty-fifteen = Charts.thirty-fifteen

thirty-one-sixteen : GroupEquiv (ℤGroup ⊕ Model) (π'Gr 30 (S₊∙ 16))
thirty-one-sixteen = Charts.thirty-one-sixteen

fifteenth-stem : (k : ℕ) → GroupEquiv Model (Stem.G 15 k)
fifteenth-stem = Charts.fifteenth-stem

spectrum : (k : ℕ) → GroupEquiv Model (G 15 k)
spectrum = Charts.spectrum

-- The invariant factors. The order-480 generator is assembled from
-- the chosen binary and odd generators. Its binary projection is ρ₂.
-- No identification of the odd projections of the Toda value is needed.
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import CyclicFactors using (module Split480; module Axis)

Integral = C 480 ⊕ C 2

module Invariant {X : Group₀} (e : GroupEquiv Model X) where
  equivalence : GroupEquiv Integral X
  equivalence = compGroupEquiv Split480.chart e
  open Axis 478 equivalence public using (period; detects) renaming (point to generator)

  abstract
    first : generator ≡ fst (fst e) ((fone , fzero) , fone , fone)
    first = cong (fst (fst e)) Split480.first

    second : fst (fst equivalence) (fzero , fone) ≡ fst (fst e) short
    second = cong (fst (fst e)) Split480.second

module IntegralSphere (k : ℕ) = Invariant (fifteenth-stem k)
module IntegralSection (k : ℕ) = Invariant (spectrum k)
