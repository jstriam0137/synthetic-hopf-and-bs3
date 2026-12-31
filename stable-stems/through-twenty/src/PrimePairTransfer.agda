{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PrimePairTransfer where

-- Transfer a pair of marked subgroups through a common lifting
-- square. This only uses period reduction on the two summands.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.CoprimeSplit using (product)
open import PrimeTransfer using (Reduced; module Along)
open import MultipleLift using (Divides)
open import CyclicStabilization using (combine)
import TorsionProduct
open IsGroupHom

module At (p : ℕ) {A B G : Group₀} (a : Comm A) (b : Comm B) (c : Comm G)
  (f : GroupHom A G) (g : GroupHom B G)
  (square : Divides p (combine c f g)) (left : Reduced p A) (right : Reduced p B) where
  module X = Torsion A a p
  module Y = Torsion B b p
  module Z = Torsion G c p
  private
    module V = GroupStr (snd G)
    W = DirProd A B
    comm : Comm W
    comm x y = ≡-× (a _ _) (b _ _)
    l : GroupHom W A
    l = fst , makeIsGroupHom λ _ _ → refl
    r : GroupHom W B
    r = snd , makeIsGroupHom λ _ _ → refl

    abstract
      small : Reduced p W
      small x t = ≡-× (homPresℤ· l x (pos p)
        ∙ left (fst x) (sym (cong (pos p ℤ[ A ]·_) (homPresℤ· l x (pos p)))
          ∙ sym (homPresℤ· l (pos p ℤ[ W ]· x) (pos p)) ∙ cong fst t))
        (homPresℤ· r x (pos p)
        ∙ right (snd x) (sym (cong (pos p ℤ[ B ]·_) (homPresℤ· r x (pos p)))
          ∙ sym (homPresℤ· r (pos p ℤ[ W ]· x) (pos p)) ∙ cong snd t))

    module Pair = TorsionProduct.At p {A} {B} {W} a b comm idGroupEquiv
    module T = Along p comm c (combine c f g) square small

  open T public using (reduce) renaming (target to reduced)
  equivalence : GroupEquiv (DirProd X.group Y.group) Z.group
  equivalence = compGroupEquiv Pair.chart T.equivalence

  module Marked {U D : Group₀} (u : GroupEquiv U X.group) (d : GroupEquiv D Y.group) where
    chart : GroupEquiv (DirProd U D) Z.group
    chart = compGroupEquiv (product u d) equivalence

    first : (x : fst U) → fst (fst (fst chart) (x , GroupStr.1g (snd D))) ≡ fst f (fst (fst (fst u) x))
    first x = cong (fst f (fst (fst (fst u) x)) V.·_)
      (cong (fst g) (cong fst (pres1 (snd d))) ∙ pres1 (snd g)) ∙ V.·IdR _

    second : (y : fst D) → fst (fst (fst chart) (GroupStr.1g (snd U) , y)) ≡ fst g (fst (fst (fst d) y))
    second y = cong (V._· fst g (fst (fst (fst d) y)))
      (cong (fst f) (cong fst (pres1 (snd u))) ∙ pres1 (snd f)) ∙ V.·IdL _
