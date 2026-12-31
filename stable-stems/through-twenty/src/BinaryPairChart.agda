{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryPairChart where

-- A full subgroup at a bounded exponent exhausts the binary part.
-- In particular, two independent cyclic axes provide an actual
-- equivalence and certify the exponent on every 2-primary class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; retEq; invEq)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin using (Fin; fone; fzero; factorEquiv)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.BoundExhaustion using (exhausts)
open import ThreeByThree using (Period)
open import ChosenCharts using (C; _⊕_)
open import DyadicScale using (doubles)
open import BinaryBounds using (Upper)
open import BinarySaturation using (Part; module At)
open import CyclicDyadicPair using (Independent; module Pair)
open import KernelLabels using (widen)

module Full {G : Group₀} (c : Comm G) (r m : ℕ) (upper : Upper {G} m c) where
  private module A = Torsion G c (2 ^ r)
  abstract
    exponent : Fin m ≃ fst A.group → (x : Part G) → Period (2 ^ r) G (fst x)
    exponent e x = T.rec (GroupStr.is-set (snd G) _ _)
      (λ { (i , t) → subst (Period (2 ^ r) G) (cong fst t) (snd (fst e i)) })
      (exhausts (At.bound {G} c m upper) list
        (λ {i} {j} p → sym (retEq e i)
          ∙ cong (invEq e) (kerGroup≡ A.scale (cong fst p)) ∙ retEq e j) x)
      where
      list : Fin m → Part G
      list i = fst (fst e i) , T.∣ r , doubles G r _ ∙ snd (fst e i) ∣₁

Model = C 8 ⊕ C 2

module EightTwo {G : Group₀} (c : Comm G) (upper : Upper {G} 16 c)
  (x y : fst G) (eight : Period 8 G x) (two : Period 2 G y)
  (large : ¬ Period 4 G x) (live : ¬ (y ≡ GroupStr.1g (snd G)))
  (separate : ¬ (pos 4 ℤ[ G ]· x ≡ y)) where
  module A = Torsion G c 8
  private
    X : fst A.group
    X = x , eight
    Y : fst A.group
    Y = y , widen G 1 3 (2 , refl) y two
    abelian : Comm A.group
    abelian u v = kerGroup≡ A.scale (c (fst u) (fst v))

    abstract
      independent : Independent A.group 2 0 X Y
      independent = kerGroup≡ A.scale (doubles G 3 x ∙ eight) ,
        kerGroup≡ A.scale (doubles G 1 y ∙ two) ,
        (λ e → large (sym (doubles G 2 x) ∙ cong fst e)) ,
        (λ e → live (cong fst e)) ,
        (λ e → separate (sym (doubles G 2 x) ∙ cong fst e))

    module W = Pair.With 2 0 6 0 refl refl A.group abelian X Y independent

  chart : GroupEquiv Model A.group
  chart = W.chart (upper 3)

  abstract
    first : fst (fst (fst chart) (fone , fzero)) ≡ x
    first = cong fst W.first

    second : fst (fst (fst chart) (fzero , fone)) ≡ y
    second = cong fst W.second

    exponent : (z : Part G) → Period 8 G (fst z)
    exponent = Full.exponent {G} c 3 16 upper
      (compEquiv (invEquiv (factorEquiv {8} {2})) (fst chart))
