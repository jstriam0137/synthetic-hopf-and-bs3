{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineSpectrumImage where

-- In degree nine, every product of positive-degree classes in the
-- sphere section factors through right multiplication by η.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SpectrumCharts using (G; from-base; first; first-at-one; second; second-at-one;
  third; third-at-one; fourth; fifth; sixth; sixth-at-one; seventh; seventh-at-one)
open import SpectrumPairings using (module Pair; read)
open import StableStems.TwoValues using (module Cyclic)
open import NineSpectrum

module FourFive = Pair 13 18 (S₊∙ 11) (read 4 5 5) (read 5 4 7) (from-base 9 0)
module FiveFour = Pair 14 18 (S₊∙ 11) (read 5 4 4) (read 4 5 9) (from-base 9 0)

multiply : GroupHom (G 8 1) (G 9 0)
multiply = EtaRight.by-right η

Factors : fst (G 9 0) → Type₀
Factors z = Σ[ x ∈ fst (G 8 1) ] fst multiply x ≡ z

private
  module A = GroupStr (snd (G 8 1))
  module B = GroupStr (snd (G 9 0))
  open IsGroupHom

  module E₁ = Cyclic 0 (first 8) η (first-at-one 8)
  module E₂ = Cyclic 0 (second 7) η² (second-at-one 7)
  module E₃ = Cyclic 22 (third 6) ν (third-at-one 6)
  module E₆ = Cyclic 0 (sixth 3) ν² (sixth-at-one 3)
  module E₇ = Cyclic 238 (seventh 2) σ (seventh-at-one 2)

  abstract
    lift-factor : {X : Group₀} (f : GroupHom X (G 9 0)) {x a : fst X}
      (n : ℕ) → x ≡ pos n ℤ[ X ]· a → Factors (fst f a) → Factors (fst f x)
    lift-factor f n p (y , eq) = (pos n ℤ[ G 8 1 ]· y) ,
      homPresℤ· multiply y (pos n) ∙ cong (pos n ℤ[ G 9 0 ]·_) eq
      ∙ sym (homPresℤ· f _ (pos n)) ∙ sym (cong (fst f) p)

    vanish : {X : Group₀} (f : GroupHom X (G 9 0)) (c : isContr (fst X))
      (x : fst X) → Factors (fst f x)
    vanish f c x = A.1g , pres1 (snd multiply) ∙ sym (pres1 (snd f))
      ∙ cong (fst f) (isContr→isProp c _ x)

  module Product {X Y : Group₀}
    (l : fst Y → GroupHom X (G 9 0)) (r : fst X → GroupHom Y (G 9 0))
    (agrees : (x : fst X) (y : fst Y) → fst (l y) x ≡ fst (r x) y)
    (a : fst X) (b : fst Y) (i : fst X → ℕ) (j : fst Y → ℕ)
    (p : (x : fst X) → x ≡ pos (i x) ℤ[ X ]· a)
    (q : (y : fst Y) → y ≡ pos (j y) ℤ[ Y ]· b)
    (u : fst (G 8 1)) (anchor : fst multiply u ≡ fst (l b) a) where
    abstract
      factor : (x : fst X) (y : fst Y) → Factors (fst (l y) x)
      factor x y = lift-factor (l y) (i x) (p x) (subst Factors (sym (agrees a y))
        (lift-factor (r a) (j y) (q y) (u , anchor ∙ agrees a b)))

abstract
  one-eight : (x : fst (G 1 8)) (y : fst (G 8 1)) → Factors (EtaLeft.product x y)
  one-eight x y = lift-factor (EtaLeft.by-right y) (E₁.coefficient x) (E₁.expand x) (y , sym (commute y))

  eight-one : (x : fst (G 8 1)) (y : fst (G 1 8)) → Factors (EtaRight.product x y)
  eight-one x y = subst Factors (sym (EtaRight.agrees x y))
    (lift-factor (EtaRight.by-left x) (E₁.coefficient y) (E₁.expand y) (x , EtaRight.agrees x η))

  four-five : (x : fst (G 4 5)) (y : fst (G 5 4)) → Factors (FourFive.product x y)
  four-five x y = vanish (FourFive.by-right y) (fourth 5) x

  five-four : (x : fst (G 5 4)) (y : fst (G 4 5)) → Factors (FiveFour.product x y)
  five-four x y = vanish (FiveFour.by-right y) (fifth 4) x

open Product η²σ.by-right η²σ.by-left η²σ.agrees η² σ
  E₂.coefficient E₇.coefficient E₂.expand E₇.expand σ·η (ση·η ∙ sym η²·σ)
  public using () renaming (factor to two-seven)

open Product ση².by-right ση².by-left ση².agrees σ η²
  E₇.coefficient E₂.coefficient E₇.expand E₂.expand σ·η (ση·η ∙ sym sigma-eta-square)
  public using () renaming (factor to seven-two)

open Product νν².by-right νν².by-left νν².agrees ν ν²
  E₃.coefficient E₆.coefficient E₃.expand E₆.expand ν̄ (ν̄·η ∙ sym ν·ν²)
  public using () renaming (factor to three-six)

open Product ν²ν.by-right ν²ν.by-left ν²ν.agrees ν² ν
  E₆.coefficient E₃.coefficient E₆.expand E₃.expand ν̄ (ν̄·η ∙ sym ν²·ν)
  public using () renaming (factor to six-three)
