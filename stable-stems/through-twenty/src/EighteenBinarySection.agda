{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenBinarySection where

-- The marked chart on the section through degree eighteen.
-- The second factor is the pairing of the last class of stem
-- seventeen with the marked generator of stem one.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom)
open import DyadicPowers using (module Op)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import StableStems.Range using (module Stem)
open import HigherBinary using (module Stem18)
open import HigherSections using (module Section18)
open import SpectrumCharts using (G; class)
open import StableTower using (exists₁₂)
open import SpectrumPairings using (read; module Pair)
open import MarkedRightProduct using (module Right; read-raised; first-period)
open import SuspendedEtaChain using (η₃)
open import HopfWitnesses using (η₆₂)
open import NuStarPrimary using (X; A; Member; module P; module Q; compatible)
open import EighteenBinary using (C; e; h)
import NuStarStable
import EighteenEtaReading as Eta
import EighteenMarked as M
import NuStarChoice
open IsGroupHom
import SeventeenFiltrationLine as Line
import IndexedSuspensions as I
open ST using (∣_∣₂)

D = G 17 1
E = G 1 17
up = read 17 1 27
right = read 1 17 59
target = NuStarPrimary.up
module Pairing = Pair 61 62 (S₊∙ 46) up right (invGroupEquiv target) using (by-right)
η = class 1 17 η₃
μ = invEq (fst up) Line.generator
product : GroupHom D X
product = Pairing.by-right η
μη = fst product μ
Model = DirProd C Stem18.L

private
  abstract
    right-class : fst (fst right) η ≡ ∣ η₆₂ ∣₂
    right-class = I.Classes.unpack 62 61 _ _ (read-raised 1 17 59 η₃)

  module Reading = Right 61 62 (S₊∙ 46) up right target η η₆₂ right-class
    using (evaluate; involution; read-product)

abstract
  evaluate : (x : fst D) →
    fst (fst target) (fst product x) ≡ fst Eta.by-eta (fst (fst up) x)
  evaluate = Reading.evaluate

  read-product : fst (fst target) μη ≡ Eta.product
  read-product = Reading.read-product Line.generator

  axis : fst Q.binary μη ≡ Eta.axis
  axis = sym (compatible μη) ∙ cong (fst P.binary) read-product

  order : (x : fst D) → Op.twice X (fst product x) ≡ Op.1g X
  order = Reading.involution (first-period 17 η)

  identification : Eta.axis ≡ M.last
  identification = T.rec (Op.is-set A _ _) (λ t → M.unique t Eta.axis
    (T.map (λ { (v , live , d) → ∣ v ∣₂ , live , cong (fst P.binary) d })
      (Eta.Over.marked t))) exists₁₂

  nonzero : ¬ (μη ≡ Op.1g X)
  nonzero z = fst (snd (snd (snd M.independent))) (sym identification
    ∙ sym axis ∙ cong (fst Q.binary) z ∙ pres1 (snd Q.binary))

  marked : fst (fst M.chart) h ≡ fst Q.binary μη
  marked = M.second ∙ sym identification ∙ sym axis

  first-axis : T.∥ Σ[ v ∈ fst X ] Member v × (fst (fst M.chart) e ≡ fst Q.binary v) ∥₁
  first-axis = T.map (λ { (v , m , d) → invEq (fst target) v ,
    subst NuStarStable.InBracket (sym (secEq (fst target) v)) m ,
    M.first ∙ sym d ∙ cong (fst P.binary) (sym (secEq (fst target) v))
      ∙ compatible (invEq (fst target) v) }) NuStarChoice.represents

sphere : (k : ℕ) → GroupEquiv Model (Stem.G 18 k)
sphere k = compGroupEquiv (GroupEquivDirProd M.chart idGroupEquiv) (Stem18.Sphere.chart k)

section : (k : ℕ) → GroupEquiv Model (G 18 k)
section k = compGroupEquiv (GroupEquivDirProd M.chart idGroupEquiv) (Section18.chart k)

abstract
  second-axis : fst (fst (section 0)) (h , Op.1g Stem18.L) ≡ μη
  second-axis = cong (fst Q.put) marked ∙ Q.read μη T.∣ 1 , order μ ∣₁
