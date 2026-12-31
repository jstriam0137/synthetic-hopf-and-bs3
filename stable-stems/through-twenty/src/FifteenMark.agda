{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenMark where

-- The short factor in degree fifteen is canonically ηκ.
-- The choice of an element generating the long factor remains
-- under propositional truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import HopfWitnesses using (η₆₀)
open import FifteenPrimary public using (K; L; C; module Model)
open import CyclicDyadicPair using (Independent)
open import FifteenEta public using (ηκ)
import FifteenEta as Eta
import FifteenEtaSquare
import FourteenBinary
import FourteenStable as Fourteen
import FifteenBinary as Base
import FifteenPrimary as Main
import EtaSuspensionBridge as Bridge
import CyclicAxes
open IsGroupHom
open ST using (∣_∣₂)

private
  module A = Stem 14
  module B = Stem 15
  module Y = GroupStr (snd (B.G 0))
  module V = GroupStr (snd K)
  module X = CyclicAxes.With 0 0 Fourteen.chart
  module F = X.Map Eta.product
  module S = Main.Sphere
  q = compGroupHom (GroupEquiv→GroupHom (B.stabilize 29)) S.binary

short : fst K
short = fst q ηκ

abstract
  evaluate : (x : fst (A.G 0)) → fst Eta.product x ≡ pos (X.j x) ℤ[ B.G 0 ]· ηκ
  evaluate = F.second (cong (fst Eta.product) Fourteen.square ∙ FifteenEtaSquare.vanishes)
    (cong (fst Eta.product) Fourteen.kappa ∙ FourteenBinary.eta)

  cases : (x : fst (A.G 0)) → (fst Eta.product x ≡ Y.1g) ⊎ (fst Eta.product x ≡ ηκ)
  cases x = subst (λ y → (y ≡ Y.1g) ⊎ (y ≡ ηκ)) (sym (evaluate x))
    (ℤ/2-elim {A = λ i → (pos (fst i) ℤ[ B.G 0 ]· ηκ ≡ Y.1g) ⊎
        (pos (fst i) ℤ[ B.G 0 ]· ηκ ≡ ηκ)} (inl refl) (inr (Y.·IdR _))
      (snd (invEq (fst Fourteen.chart) x)))

  identify : (u : S₊∙ 60 →∙ S₊∙ 46) → ¬ (fst S.binary ∣ u ∘∙ η₆₀ ∣₂ ≡ V.1g) →
    fst S.binary ∣ u ∘∙ η₆₀ ∣₂ ≡ short
  identify u nz = cong (fst S.binary) (snd (Bridge.at-class ∣ u ∣₂)) ∙ read (cases z)
    where
    z : fst (A.G 0)
    z = fst (Bridge.at-class ∣ u ∣₂)
    read : (fst Eta.product z ≡ Y.1g) ⊎ (fst Eta.product z ≡ ηκ) → fst q (fst Eta.product z) ≡ short
    read (inl e) = Empty.rec (nz (cong (fst S.binary) (snd (Bridge.at-class ∣ u ∣₂))
      ∙ cong (fst q) e ∙ pres1 (snd q)))
    read (inr e) = cong (fst q) e

  independent : T.∥ Σ[ x ∈ fst K ] Independent K 4 0 x short ∥₁
  independent = T.map (λ { (x , u , p) → x , subst (Independent K 4 0 x)
    (identify u (fst (snd (snd (snd p))))) p }) Main.detected

  live : ¬ (short ≡ V.1g)
  live e = T.rec Empty.isProp⊥ (λ { (x , p) → fst (snd (snd (snd p))) e }) independent

  nonzero : ¬ (ηκ ≡ Y.1g)
  nonzero e = live (cong (fst q) e ∙ pres1 (snd q))

long-axis short-axis : fst C
long-axis = (1 , tt) , (0 , tt)
short-axis = (0 , tt) , (1 , tt)

Marked : Type
Marked = Σ[ e ∈ GroupEquiv C K ] fst (fst e) short-axis ≡ short

abstract
  marked : T.∥ Marked ∥₁
  marked = T.map (λ { (x , p) → Model.With.chart K Main.comm x short p Base.bound ,
    Model.With.second K Main.comm x short p }) independent
