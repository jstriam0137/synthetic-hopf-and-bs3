{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuRestriction where

-- For K = C(8 : S⁵ → S⁵), restriction out of Σ³K to its bottom S⁸
-- is injective with target S³ and surjective with target S⁷.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (ΩSuspAdjointIso)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.GroupPath using (GroupPath)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv; isInjective→isMono)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Algebra.Group.Exact using (ker∈im)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (nine-three; first)
open import LowMooreAdjoint using (S; s; up; down; cancel; natural)
import LowMoore
import Puppe

module Eight = LowMoore.Space 4 8
K = Eight.M
M = S (S (S K))
bottom : S₊∙ 8 →∙ M
bottom = s (s (s Eight.bottom))

private
  Ω³ : Pointed₀ → Pointed₀
  Ω³ Y = Ω (Ω (Ω Y))

  abstract
    shift : (n : ℕ) (Y : Pointed₀) → π'Gr n (Ω Y) ≡ π'Gr (suc n) Y
    shift n Y = fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr n (Ω Y)))
      ∙ fst (GroupPath _ _) (GroupIso→GroupEquiv (GrIso-πΩ-π {A = Y} n))
      ∙ sym (fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr (suc n) Y)))

    shift³ : (n : ℕ) (Y : Pointed₀) → π'Gr n (Ω³ Y) ≡ π'Gr (suc (suc (suc n))) Y
    shift³ n Y = shift n (Ω (Ω Y)) ∙ shift (suc n) (Ω Y) ∙ shift (suc (suc n)) Y

  module At (Y : Pointed₀) where
    module C = Eight.Into (Ω³ Y)
    module _ {X : Pointed₀} where
      raise : (X →∙ Ω³ Y) → S (S (S X)) →∙ Y
      raise f = up (up (up f))
      lower-map : (S (S (S X)) →∙ Y) → X →∙ Ω³ Y
      lower-map f = down (down (down f))

      round : (f : S (S (S X)) →∙ Y) → raise (lower-map f) ≡ f
      round f = cong (λ z → up (up z)) (cancel (down (down f)))
        ∙ cong up (cancel (down f)) ∙ cancel f

      back : (f : X →∙ Ω³ Y) → lower-map (raise f) ≡ f
      back f = cong (λ z → down (down z)) (Iso.ret ΩSuspAdjointIso (up (up f)))
        ∙ cong down (Iso.ret ΩSuspAdjointIso (up f)) ∙ Iso.ret ΩSuspAdjointIso f

    abstract
      square : (f : K →∙ Ω³ Y) →
        raise (f ∘∙ Eight.bottom) ≡ raise f ∘∙ bottom
      square f = cong (λ z → up (up z)) (natural f Eight.bottom)
        ∙ cong up (natural (up f) (s Eight.bottom)) ∙ natural (up (up f)) (s (s Eight.bottom))

      commute : (f : M →∙ Y) → lower-map (f ∘∙ bottom) ≡ lower-map f ∘∙ Eight.bottom
      commute f = cong lower-map (sym (square (lower-map f) ∙ cong (_∘∙ bottom) (round f)))
        ∙ back (lower-map f ∘∙ Eight.bottom)

  module U = At (S₊∙ 3)
  module V = At (S₊∙ 7)
  module L = Puppe.Loops (Ω (Ω (S₊∙ 3)))
  module E = L.Sequence Eight.degree

  abstract
    odd : Exponent 3 U.C.high
    odd = subst (Exponent 3) (sym (shift³ 5 (S₊∙ 3))) (Chart.period 2 _ nine-three)

    injective : isInjective E.restrict
    injective x p = T.rec (ST.squash₂ _ _) (λ { (v , q) → sym q
      ∙ U.C.killed v T.∣ pos 2 ℤ[ U.C.high ]· v , snd (inverse 3 2 8 5 refl) U.C.high v (odd v) ∣₁ })
      (ker∈im (E.at-cone x) p)

    binary : Exponent 2 V.C.low
    binary = subst (Exponent 2) (sym (shift³ 4 (S₊∙ 7))) (Chart.period 1 _ (first 4))

    extend : (x : fst V.C.low) → V.C.Extends x
    extend x = V.C.extend x (multiply V.C.low x 4 2 ∙ cong (pos 4 ℤ[ V.C.low ]·_) (binary x)
      ∙ rUnitℤ· V.C.low (pos 4))

abstract
  unique : (f g : M →∙ S₊∙ 3) → ∣ f ∘∙ bottom ∣₂ ≡ ∣ g ∘∙ bottom ∣₂ → ∣ f ∣₂ ≡ ∣ g ∣₂
  unique f g e = sym (cong ∣_∣₂ (U.round f)) ∙ cong (ST.map U.raise)
    (isInjective→isMono E.restrict injective {x = ∣ U.lower-map f ∣₂} {y = ∣ U.lower-map g ∣₂}
      (sym (cong ∣_∣₂ (U.commute f)) ∙ cong (ST.map U.lower-map) e ∙ cong ∣_∣₂ (U.commute g)))
    ∙ cong ∣_∣₂ (U.round g)

  onto : (u : S₊∙ 8 →∙ S₊∙ 7) →
    T.∥ Σ[ f ∈ (M →∙ S₊∙ 7) ] ∣ f ∘∙ bottom ∣₂ ≡ ∣ u ∣₂ ∥₁
  onto u = T.rec T.squash₁ (λ { (v , e) → lift-out v e }) (extend ∣ V.lower-map u ∣₂)
    where
    lift-out : (v : Puppe.Maps K (Ω³ (S₊∙ 7))) → V.C.image v ≡ ∣ V.lower-map u ∣₂ →
      T.∥ Σ[ f ∈ (M →∙ S₊∙ 7) ] ∣ f ∘∙ bottom ∣₂ ≡ ∣ u ∣₂ ∥₁
    lift-out = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _))
      λ f p → T.∣ V.raise f , sym (cong ∣_∣₂ (V.square f))
        ∙ cong (ST.map V.raise) p ∙ cong ∣_∣₂ (V.round u) ∣₁
