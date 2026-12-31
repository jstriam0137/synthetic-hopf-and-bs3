{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenSection where

-- Transport both axes to every stable sphere and section.
-- Multiplication of μη by η is four times the long generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (invGroupEquiv; compGroupEquiv; GroupEquivDirProd; idGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import StableStems.Range using (module Stem)
open import HigherBinary using (module Stem19)
open import HigherSections using (module Section19)
open import SpectrumCharts using (G; class; from-base)
open import SpectrumPairings using (read; module Pair)
open import ReadSuspensions using (on-class)
open import SuspendedEtaChain using (η₃)
open import SuspensionComposition using (iterate)
open import DyadicPowers using (module Op; dyadic; natural)
open import NineteenExponent using (module P)
open import NineteenExactAxis using (i; j; module M)
import NineteenMarked as Marks
import EighteenEtaReading as Prev
import BarSigmaChoice as Short
import IndexedSuspensions as I
open ST using (∣_∣₂)

Model = DirProd M.C Stem19.L
sphere : (k : ℕ) → GroupEquiv Model (Stem.G 19 k)
sphere k = compGroupEquiv (GroupEquivDirProd Marks.chart idGroupEquiv) (Stem19.Sphere.chart k)

section : (k : ℕ) → GroupEquiv Model (G 19 k)
section k = compGroupEquiv (GroupEquivDirProd Marks.chart idGroupEquiv) (Section19.chart k)

a b : fst Model
a = i , Op.1g Stem19.L
b = j , Op.1g Stem19.L

abstract
  first : fst (fst (sphere 25)) a ≡ Marks.ξ
  first = cong (fst P.put) Marks.first ∙ Marks.read

  second : fst (fst (sphere 25)) b ≡ Short.σ̄
  second = cong (fst P.put) Marks.second ∙ Short.read

module At (k : ℕ) where
  up = read 18 (suc k) 26
  right = read 1 (18 + k) 60
  target = read 19 k 25
  module Pairing = Pair 62 63 (S₊∙ 46) up right (invGroupEquiv target) using (by-right; evaluate)
  η = class 1 (18 + k) η₃
  μη = invEq (fst up) Prev.product
  product : GroupHom (G 18 (suc k)) (G 19 k)
  product = Pairing.by-right η
  ξ = fst (fst (section k)) a
  σ̄ = fst (fst (section k)) b

  private
    abstract
      right-class : fst (fst right) η ≡ ∣ Prev.η₆₃ ∣₂
      right-class = I.Classes.unpack 63 62 (fst (fst right) η)
        (fst (iterate 3 2 60) (invEq (fst (from-base 1 (18 + k))) η))
        (I.through 1 0 60 (invEq (fst (from-base 1 (18 + k))) η))
        ∙ on-class 3 2 60 (from-base 1 (18 + k)) η₃

      compare : (x : fst Model) → fst (fst target) (fst (fst (section k)) x) ≡ fst (fst (sphere 25)) x
      compare x = cong (fst (fst (Stem.stabilize 19 25)))
        (retEq (fst (from-base 19 k)) (fst (fst Stem19.splitting) (fst (fst Marks.chart) (fst x) , snd x)))

  abstract
    reads-long : fst (fst target) ξ ≡ Marks.ξ
    reads-long = compare a ∙ first

    reads-short : fst (fst target) σ̄ ≡ Short.σ̄
    reads-short = compare b ∙ second

    evaluate : (x : fst (G 18 (suc k))) → fst (fst target) (fst product x)
      ≡ ST.map (_∘∙ Marks.EtaReading.η₆₄) (fst (fst up) x)
    evaluate x = reduce (fst (fst up) x) refl
      where
      reduce : (v : fst (Stem.G 18 26)) → fst (fst up) x ≡ v →
        fst (fst target) (fst product x) ≡ ST.map (_∘∙ Marks.EtaReading.η₆₄) v
      reduce = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
        (λ v p → cong (fst (fst target)) (Pairing.evaluate x η v Prev.η₆₃ p right-class)
          ∙ secEq (fst target) _)

    relation : fst product μη ≡ dyadic (G 19 k) 2 ξ
    relation = sym (retEq (fst target) (fst product μη)) ∙ cong (invEq (fst target))
      (evaluate μη ∙ cong (ST.map (_∘∙ Marks.EtaReading.η₆₄)) (secEq (fst up) Prev.product)
        ∙ sym Marks.four ∙ cong (dyadic (Stem.G 19 25) 2) (sym reads-long)
        ∙ sym (natural (GroupEquiv→GroupHom target) 2 ξ))
      ∙ retEq (fst target) (dyadic (G 19 k) 2 ξ)
