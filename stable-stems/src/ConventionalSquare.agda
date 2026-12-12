{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConventionalSquare where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFunComp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import StemSeven.JamesJoin using (up)
import JoinCompositionClass as Comparison

private
  module R = Stem 6
  abstract
    up-comp : (n : ℕ) {A B C : Type₀} (g : B → C) (h : A → B) →
      up n (g ∘ h) ≡ up n g ∘ up n h
    up-comp zero _ _ = refl
    up-comp (suc n) g h = cong suspFun (up-comp n g h) ∙ suspFunComp (up n g) (up n h)

    straighten : {X : Pointed₀} (n : ℕ) (f : S₊∙ (suc n) →∙ X) →
      suspFun (fst f) ≡ fst (suspMap n f)
    straighten n f k north = north
    straighten {X} n f k south = merid (pt X) (~ k)
    straighten {X} n f k (merid a i) = compPath-filler (merid (fst f a)) (sym (merid (pt X))) k i

    raise : (v : R.Representative 0) → up 3 (fst v) ≡ fst (R.suspend v 3)
    raise v = cong (suspFun ∘ suspFun) (straighten 13 v) ∙ cong suspFun (straighten 14 (R.suspend v 1))
      ∙ straighten 15 (R.suspend v 2)

    reflect : {A B : Type₀} (e : A ≃ B) (a b : A) → fst e a ≡ fst e b → a ≡ b
    reflect e a b p = sym (retEq e a) ∙ cong (invEq e) p ∙ retEq e b

module For (f : S₊ 8 → S₊ 5) where
  private module C = Comparison.For f
  composite : S₊∙ 14 →∙ S₊∙ 8
  composite = up 3 f ∘ up 6 f , refl

  abstract
    suspends-to-composition : fst (fst (R.stabilize 3)) ST.∣ composite ∣₂ ≡ ST.∣ C.C.composite ∣₂
    suspends-to-composition = R.on-representative composite 3
      ∙ Comparison.mark-path 15 8 (R.suspend composite 3) C.C.composite
        (sym (raise composite) ∙ up-comp 3 (up 3 f) (up 6 f))

  module Read (x : fst (R.G 0)) (mark : fst (fst (R.stabilize 3)) x ≡ ST.∣ C.S.pointed ∣₂) where
    abstract
      agrees : x ≡ ST.∣ composite ∣₂
      agrees = reflect (fst (R.stabilize 3)) x _ (mark ∙ C.agrees ∙ sym suspends-to-composition)

      doubles : pos 2 ℤ[ R.G 0 ]· x ≡ GroupStr.1g (snd (R.G 0)) →
        pos 2 ℤ[ R.G 0 ]· ST.∣ composite ∣₂ ≡ GroupStr.1g (snd (R.G 0))
      doubles killed = cong (pos 2 ℤ[ R.G 0 ]·_) (sym agrees) ∙ killed
