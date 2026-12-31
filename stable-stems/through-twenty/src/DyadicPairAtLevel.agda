{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DyadicPairAtLevel where

-- Transfer independent dyadic axes to a given torsion subgroup.
-- An upper bound of the right size certifies that these axes also
-- exhaust the full binary subgroup at every higher level.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _^_)
open import Cubical.Data.Fin using (Fin; fone; fzero; factorEquiv)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (Period)
open import DyadicPowers using (dyadic; natural; size)
open import BinaryBounds using (Upper)
open import BinarySaturation using (Part)
open import CyclicDyadicPair using (Independent; module Pair)
open import BinaryPairChart using (module Full)

module At (r s m n : ℕ) (u : size (suc r) ≡ 2 + m) (v : size (suc s) ≡ 2 + n)
  {G : Group₀} (c : Comm G) (k : ℕ) (upper : Upper {G} ((2 + m) · (2 + n)) c)
  (x y : fst G) (a : Period (2 ^ k) G x) (b : Period (2 ^ k) G y)
  (axes : Independent G r s x y) where
  module A = Torsion G c (2 ^ k) using (group; scale)
  module M = Pair r s m n u v using (module With; C)
  private
    X : fst A.group
    X = x , a
    Y : fst A.group
    Y = y , b
    include : GroupHom A.group G
    include = fst , makeIsGroupHom (λ _ _ → refl)
    abelian : Comm A.group
    abelian z w = kerGroup≡ A.scale (c (fst z) (fst w))

    abstract
      independent : Independent A.group r s X Y
      independent = kerGroup≡ A.scale (natural include (suc r) X ∙ fst axes) ,
        kerGroup≡ A.scale (natural include (suc s) Y ∙ fst (snd axes)) ,
        (λ p → fst (snd (snd axes)) (sym (natural include r X) ∙ cong fst p)) ,
        (λ p → fst (snd (snd (snd axes))) (sym (natural include s Y) ∙ cong fst p)) ,
        (λ p → snd (snd (snd (snd axes))) (sym (natural include r X) ∙ cong fst p ∙ natural include s Y))

    module W = M.With A.group abelian X Y independent using (chart; first; second)

  chart : GroupEquiv M.C A.group
  chart = W.chart (upper k)

  abstract
    first : fst (fst (fst chart) (fone , fzero)) ≡ x
    first = cong fst W.first

    second : fst (fst (fst chart) (fzero , fone)) ≡ y
    second = cong fst W.second

    exponent : (z : Part G) → Period (2 ^ k) G (fst z)
    exponent = Full.exponent {G} c k ((2 + m) · (2 + n)) upper
      (compEquiv (invEquiv (factorEquiv {2 + m} {2 + n})) (fst chart))
