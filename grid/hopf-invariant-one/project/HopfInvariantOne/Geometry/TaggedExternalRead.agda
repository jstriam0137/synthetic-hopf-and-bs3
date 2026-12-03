{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.TaggedExternalRead where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; true; false; _and_; _⊕_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as T
import HopfInvariantOne.Serre.BorelEMMonomialValues as M
Class = T.Tag.Class
Read : Type₀ → Type₀
Read X = T.Tag.Read.Coordinates X Scalars
read : (X : Type₀) → Read X → Class X → Bool
read X = T.Tag.Read.read X Scalars
module At (A B : Type₀) where
  P = A × B
  cross : Class A → Class B → Class P
  cross x y = M.At.raw P (T.Tag.pull P fst x) (T.Tag.pull P snd y)
  pre : Read P → Class A → Read B
  pre ρ x d = compGroupHom (coHomHom d snd) (T.Tag.Read.prefix P Scalars ρ (T.Tag.pull P fst x) d)
  post : Read P → Class B → Read A
  post ρ y d = compGroupHom (coHomHom d fst) (T.Tag.Read.suffix P Scalars ρ (T.Tag.pull P snd y) d)
  pre-law : ∀ ρ x y → read B (pre ρ x) y ≡ read P ρ (cross x y)
  pre-law ρ (p , x) (q , y) = refl
  post-law : ∀ ρ x y → read A (post ρ y) x ≡ read P ρ (cross x y)
  post-law ρ (p , x) (q , y) = refl

private
  distrib : ∀ (b c d : Bool) → b and (c ⊕ d) ≡ (b and c) ⊕ (b and d)
  distrib false c d = refl
  distrib true c d = refl
left-gate : Bool → AbGroupHom Scalars Scalars
left-gate b = (b and_) , makeIsGroupHom (distrib b)

module Associate (A B C : Type₀) where
  V = A × (B × C)
  U = (A × B) × C
  rebracket : U → V
  rebracket z = z .fst .fst , (z .fst .snd , z .snd)
  pull = T.Tag.pull U
  module Raw = M.At U using (raw; assoc)
  module UV = T.Tag U using (composite; pull-raw)
  law : (x : Class A) (y : Class B) (z : Class C) →
    pull rebracket (At.cross A (B × C) x (At.cross B C y z)) ≡ At.cross (A × B) C (At.cross A B x y) z
  law x y z = UV.pull-raw rebracket _ _
    ∙ cong₂ Raw.raw (UV.composite rebracket fst x ∙ sym (UV.composite fst fst x))
      (UV.composite rebracket snd (At.cross B C y z) ∙ UV.pull-raw (λ u → u .fst .snd , u .snd) _ _
      ∙ cong₂ Raw.raw (UV.composite (λ u → u .fst .snd , u .snd) fst y ∙ sym (UV.composite fst snd y))
        (UV.composite (λ u → u .fst .snd , u .snd) snd z))
    ∙ Raw.assoc _ _ _ ∙ cong (λ w → Raw.raw w (pull snd z)) (sym (UV.pull-raw fst _ _))
