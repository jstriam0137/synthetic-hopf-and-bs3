{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaStarSection where

-- Read the whole (16,1) pairing in the section ending in degree 17.
-- The two inputs are evaluated on S⁴⁶ and S⁶¹. The output is read
-- back through the same stabilization equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import SpectrumCharts using (G; class)
open import SpectrumPairings using (read; module Pair)
open import MarkedRightProduct using (module Right; read-raised; first-period)
open import DyadicPowers using (module Op)
open import SuspendedEtaChain using (η₃)
open import HopfWitnesses using (η₆₁)
import IndexedSuspensions as I
import EtaStarStable as Star
open ST using (∣_∣₂)
open IsGroupHom

X = G 16 1
Y = G 17 0
E = G 1 16
up = read 16 1 28
right = read 1 16 58
target = read 17 0 27
module Pairing = Pair 60 61 (S₊∙ 46) up right (invGroupEquiv target)
η = class 1 16 η₃

product : GroupHom X Y
product = Pairing.by-right η
Member : fst X → Type
Member x = Star.InBracket (fst (fst up) x)

private
  module A = GroupStr (snd Y)

  abstract
    right-class : fst (fst right) η ≡ ∣ η₆₁ ∣₂
    right-class = I.Classes.unpack 61 60 _ _ (read-raised 1 16 58 η₃)

  module Reading = Right 60 61 (S₊∙ 46) up right target η η₆₁ right-class

abstract
  evaluate : (x : fst X) →
    fst (fst target) (fst product x) ≡ fst Star.by-eta (fst (fst up) x)
  evaluate = Reading.evaluate

  read-product : (v : fst Star.X) →
    fst (fst target) (fst product (invEq (fst up) v)) ≡ fst Star.by-eta v
  read-product = Reading.read-product

  order : (x : fst X) → Op.twice Y (fst product x) ≡ A.1g
  order = Reading.involution (first-period 16 η)

  indivisible : (x : fst X) → ¬ isInKer product x → (v : fst X) → ¬ (Op.twice X v ≡ x)
  indivisible x h v p = h (cong (fst product) (sym p) ∙ pres· (snd product) v v ∙ order v)

  survives : T.∥ Σ[ x ∈ fst X ] Member x × (¬ isInKer product x) ∥₁
  survives = T.map (λ { (v , m , nz) → invEq (fst up) ∣ v ∣₂ ,
    subst Star.InBracket (sym (secEq (fst up) _)) m ,
    λ e → nz (sym (read-product ∣ v ∣₂) ∙ cong (fst (fst target)) e ∙ pres1 (snd target)) })
    Star.representative
