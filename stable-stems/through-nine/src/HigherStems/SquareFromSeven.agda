{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.SquareFromSeven where

-- Every map S¹⁶ → S⁹ has a specified stable square, killed by two.
-- This contains the stable descent from the self-join comparison;
-- no chosen seventh-stem generator is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (Pointed₀; pt; _→∙_)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFunComp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.JamesJoin using (up)
open import JoinCompositionClass using (mark-path)
import HigherStems.JoinCompositionClass as Comparison

module R = Stem 14

private
  abstract
    up-comp : (n : ℕ) {A B C : Type₀} (g : B → C) (h : A → B) →
      up n (g ∘ h) ≡ up n g ∘ up n h
    up-comp zero _ _ = refl
    up-comp (suc n) g h = cong suspFun (up-comp n g h)
      ∙ suspFunComp (up n g) (up n h)

    straighten : {X : Pointed₀} (n : ℕ) (g : S₊∙ (suc n) →∙ X) →
      suspFun (fst g) ≡ fst (suspMap n g)
    straighten n g k north = north
    straighten {X} n g k south = merid (pt X) (~ k)
    straighten {X} n g k (merid a i) =
      compPath-filler (merid (fst g a)) (sym (merid (pt X))) k i

    reflect : {A B : Type₀} (e : A ≃ B) (a b : A) →
      fst e a ≡ fst e b → a ≡ b
    reflect e a b p = sym (retEq e a) ∙ cong (invEq e) p ∙ retEq e b

module For (f : S₊ 16 → S₊ 9) where
  private module C = Comparison.For f

  square : R.Representative 0
  square = up 7 f ∘ up 14 f , refl

  value : fst (R.G 0)
  value = ST.∣ square ∣₂

  private
    abstract
      raise : up 3 (fst square) ≡ fst (R.suspend square 3)
      raise = cong (suspFun ∘ suspFun) (straighten 29 square)
        ∙ cong suspFun (straighten 30 (R.suspend square 1))
        ∙ straighten 31 (R.suspend square 2)

  abstract
    three-suspensions : fst (fst (R.stabilize 3)) value ≡ ST.∣ C.C.composite ∣₂
    three-suspensions = R.on-representative square 3
      ∙ mark-path 31 16 (R.suspend square 3) C.C.composite
        (sym raise ∙ up-comp 3 (up 7 f) (up 14 f))

    twice-square : pos 2 ℤ[ R.G 0 ]· value ≡ GroupStr.1g (snd (R.G 0))
    twice-square = reflect (fst (R.stabilize 3)) _ _
      (homPresℤ· (GroupEquiv→GroupHom (R.stabilize 3)) value (pos 2)
        ∙ cong (pos 2 ℤ[ R.G 3 ]·_) three-suspensions
        ∙ C.twice-composite
        ∙ sym (IsGroupHom.pres1 (snd (R.stabilize 3))))

  representative : (k : ℕ) → R.Representative k
  representative = R.suspend square

  class : (k : ℕ) → fst (R.G k)
  class k = ST.∣ representative k ∣₂

  abstract
    stabilizes : (k : ℕ) → fst (fst (R.stabilize k)) value ≡ class k
    stabilizes = R.on-representative square

    twice : (k : ℕ) → pos 2 ℤ[ R.G k ]· class k ≡ GroupStr.1g (snd (R.G k))
    twice k = cong (pos 2 ℤ[ R.G k ]·_) (sym (stabilizes k))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom (R.stabilize k)) value (pos 2))
      ∙ cong (fst (fst (R.stabilize k))) twice-square
      ∙ IsGroupHom.pres1 (snd (R.stabilize k))
