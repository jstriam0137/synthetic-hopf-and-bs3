{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemEightBound where

-- Unstable information in stem eight, and sufficient bounds for
-- completeness of the two stable generators.
open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; compEquiv; invEquiv; invEq; retEq; idEquiv)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; isMono; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom; compGroupHom; GroupHomDirProd;
  idGroupHom; GroupEquivDirProd)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; source-bound)
open import UnstableClient using (hopf)
import LowDescent
open LowDescent.Four public using (A₃; A₄; E₃)
open import SixDescent public using (A₅; A₆; A₇; E₅; E₆)
open import EightDescent public using (A₈; A₉; E₇; E₈)
open import SuspensionImage using (module Descent; module SixSize)
open Descent public using (sixfold)
import EightProduct
import CriticalSuspension
private module S = CriticalSuspension.Square
private module L = CriticalSuspension.Lifts
open import SplitKernel public using (C₂; Klein; Cube; a₁; a₂; a₃)
import SmallImage
import StemEight as Stable

-- E₉ kills precisely the Whitehead square and zero. The other
-- two axes lift the Toda bracket and σ followed by η, in that order.
module Nine = SplitKernel.On S.G S.GΣ (π'-comm 15 {A = S₊∙ 9})
  S.E S.suspension-onto S.square S.nonzero S.twice S.square-suspends-to-zero S.kernel
  L.ν̄ L.ση L.twice-ν̄ L.twice-ση Stable.hom Stable.injective
  (L.E-ν̄ ∙ sym Stable.first) (L.E-ση ∙ sym Stable.second)

module Six = SixSize.On Nine.hom Nine.injective

module FromThree = SmallImage.On sixfold Descent.value Descent.cover Descent.label
  Descent.same Nine.hom Nine.injective

module Image = SmallImage.Image sixfold Descent.value Descent.cover Descent.label
  Descent.same Nine.hom Nine.injective

-- The two equivalent stopping conditions concern A₉ and the cone Cη₁₀.
EightBound = Bound 8 (fst A₉)
ImageTwo = ImageBound 2 (fst sixfold)
SourceTwo = Bound 2 (fst A₃)

cone-criterion : EightBound ≃ Stable.UpperBound.Bound
cone-criterion = compEquiv (invEquiv Nine.criterion) Stable.UpperBound.criterion

abstract
  reduce : ImageTwo → EightBound
  reduce = SmallImage.Cover.bound sixfold Descent.value Descent.cover Descent.label Descent.same

  unstable : ImageTwo → GroupEquiv Cube A₉
  unstable b = (fst Nine.hom , Nine.unstable (reduce b)) , snd Nine.hom

  stable : ImageTwo → GroupEquiv Klein S.GΣ
  stable b = (fst Stable.hom , Nine.complete (reduce b)) , snd Stable.hom

-- The corrected double suspension is an equivalence even without
-- a finiteness assumption. The ordinary double suspension kills σ′η.
seven-nine = EightProduct.equivalence
eight-product = EightDescent.Product.equivalence

private
  identity : GroupEquiv C₂ C₂
  identity = idEquiv _ , snd idGroupHom

  module Pull {D B Y : Group₀} (f : GroupHom D B) (mono : isMono f) (e : GroupEquiv B Y) where
    hom = compGroupHom f (GroupEquiv→GroupHom e)
    abstract
      injective : isMono hom
      injective {a} {b} p = mono {a} {b} (sym (retEq (fst e) (fst f a))
        ∙ cong (invEq (fst e)) p ∙ retEq (fst e) (fst f b))

module Seven = Pull Nine.hom Nine.injective (invGroupEquiv seven-nine)

private
  module Extend {D B : Group₀} (f : GroupHom D B) (mono : isMono f) where
    hom : GroupHom (DirProd D C₂) (DirProd B C₂)
    hom = GroupHomDirProd f idGroupHom

    injective : isMono hom
    injective {a , b} {c , d} p = ≡-× (mono {a} {c} (cong fst p)) (cong snd p)
  module Axes = Extend Seven.hom Seven.injective

module Eight = Pull Axes.hom Axes.injective eight-product

abstract
  fifteen-seven : ImageTwo → GroupEquiv Cube A₇
  fifteen-seven b = compGroupEquiv (unstable b) (invGroupEquiv seven-nine)

  sixteen-eight : ImageTwo → GroupEquiv (DirProd Cube C₂) A₈
  sixteen-eight b = compGroupEquiv (GroupEquivDirProd (fifteen-seven b) identity) eight-product

-- A bound on the source would also determine five lower groups.
private
  bijective : {G H : Group₀} (f : GroupHom G H) → isSurjective f → isMono f → GroupEquiv G H
  bijective {H = H} f onto mono =
    (fst f , isEmbedding×isSurjection→isEquiv (injEmbedding (GroupStr.is-set (snd H)) mono , onto)) , snd f

module Low (b : SourceTwo) where
  image : ImageTwo
  image = source-bound (fst sixfold) b

  eleven-three : GroupEquiv C₂ A₃
  eleven-three = FromThree.chart b

  eleven-two : GroupEquiv C₂ (π'Gr 10 (S₊∙ 2))
  eleven-two = compGroupEquiv eleven-three (hopf 8)

  twelve-four : GroupEquiv C₂ A₄
  twelve-four = compGroupEquiv eleven-three LowDescent.Four.equivalence

  thirteen-five : GroupEquiv C₂ A₅
  thirteen-five = compGroupEquiv eleven-three (bijective Descent.twofold Descent.onto-five
    (λ {x} {y} p → FromThree.injective b {x} {y} (cong (fst Descent.A.lower) p)))

  fourteen-six : GroupEquiv (DirProd SixSize.C₂₄ C₂) A₆
  fourteen-six = Six.With.chart (unstable image) thirteen-five (FromThree.survives b)
