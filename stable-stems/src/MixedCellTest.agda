{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedCellTest where

-- A finite readout for the single mixed 16-cell. The equivalence below
-- compares vanishing and does not assume a choice of orientation for the cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (pt; typ)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (isSetFin)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (πGr; π'Gr≅πGr)
open import Cubical.Relation.Nullary using (¬_; isProp¬; Dec)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Client using (K; AtOne; unique; necessary)
open import StemSeven.Stable using (from-spectrum)
open import BS3Seventh using (σ; seventh-stem; extension-criterion; extends-240; module Calculation)
open import BS3OctonionicLaw using (extend; read)
open import FiniteCell using (zero; choose) renaming (module On to Read)
open import OctonionicCell using (Target; module On)

private
  module H = GroupStr (snd K)
  abstract
    chart : GroupEquiv (ℤGroup/ 240) (πGr 15 (S₊∙ 9))
    chart = compGroupEquiv (from-spectrum seventh-stem)
      (GroupIso→GroupEquiv (π'Gr≅πGr 15 (S₊∙ 9)))

    zero-image : fst (fst chart) zero ≡ ST.∣ pt Target ∣₂
    zero-image = IsGroupHom.pres1 (snd chart)

  module R = Read (typ Target) (pt Target) (fst chart) zero-image

coordinate : ℕ → Fin 240
coordinate k = R.number (On.cell k)

Vanishes : ℕ → Type₀
Vanishes k = coordinate k ≡ zero

abstract
  vanishing : (k : ℕ) → Vanishes k ≃ (pos k ℤ[ K ]· σ ≡ H.1g)
  vanishing k = propBiimpl→Equiv (isSetFin {240} _ _) (H.is-set _ _)
    (λ p → invEq (extension-criterion k)
      (T.map (λ q → extend k (On.reconstruct k q)) (R.recover (On.cell k) p)))
    (λ p → T.rec (isSetFin {240} _ _)
      (λ e → R.measure (On.cell k) (On.evaluate k (read k e))) (fst (extension-criterion k) p))

  period-check : Vanishes 240
  period-check = invEq (vanishing 240) (invEq (extension-criterion 240) extends-240)

  cell-test : AtOne K σ ≃ ((¬ Vanishes 80) × (¬ Vanishes 48))
  cell-test = propBiimpl→Equiv (unique K σ) (isProp× (isProp¬ _) (isProp¬ _))
    (λ h → let m , n = necessary K σ h in
      (λ p → m (fst (vanishing 80) p)) , (λ p → n (fst (vanishing 48) p)))
    (λ { (m , n) → Calculation.at-projection
      ((λ p → m (invEq (vanishing 80) p)) , (λ p → n (invEq (vanishing 48) p))) })

-- Decidability is separate from determination of the two cases.
decide : Dec (AtOne K σ)
decide = choose (AtOne K σ) (coordinate 80) (coordinate 48) cell-test
