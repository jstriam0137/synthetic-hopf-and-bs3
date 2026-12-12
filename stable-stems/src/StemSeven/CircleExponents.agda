{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CircleExponents where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.GroupPath using (GroupPath)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.SmallSphereBounds using (five-three-bound)
open import StemSeven.JamesDescent using (module Tiny)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.JamesCorrection using (precompose)
open import StemSeven.JamesEta using (η₆)
open import StemSeven.TripleSix using (twelve)
open import SuspendedEtaChain using (four-three-square; η₄; η₅)
open import FiveSphereFactor using (five-four-square)

L : Pointed₀
L = Ω (S₊∙ 3)

Exponent : (m : ℕ) → Group₀ → Type₀
Exponent m A = (x : fst A) → pos m ℤ[ A ]· x ≡ GroupStr.1g (snd A)

Kill : (n m : ℕ) → Type₀
Kill n m = Exponent m (π'Gr n L)

private
  DoubleZero : (A : Group₀) → fst A → Type₀
  DoubleZero A x = GroupStr._·_ (snd A) x x ≡ GroupStr.1g (snd A)

  send : {A B : Group₀} (f : GroupHom A B) (x : fst A) → DoubleZero A x → DoubleZero B (fst f x)
  send f x p = sym (IsGroupHom.pres· (snd f) x x) ∙ cong (fst f) p ∙ IsGroupHom.pres1 (snd f)

  reduce : (A : Group₀) → ((x : fst A) → DoubleZero A x) → Exponent 2 A
  reduce A sq x = cong (GroupStr._·_ (snd A) x) (GroupStr.·IdR (snd A) x) ∙ sq x

  G = π'Gr 6 (S₊∙ 3)
  pre-square : (z : π' 6 (S₊∙ 3)) → DoubleZero G (precompose z)
  pre-square = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    send (π'∘∙Hom 6 f) ST.∣ η₆ ∣₂
      (send (suspMapπ'Hom {A = S₊∙ 5} 5) ST.∣ η₅ ∣₂
        (send (suspMapπ'Hom {A = S₊∙ 4} 4) ST.∣ η₄ ∣₂ (five-four-square ST.∣ η₄ ∣₂)))

  shift : (n : ℕ) → π'Gr n L ≡ π'Gr (suc n) (S₊∙ 3)
  shift n = fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr n L))
    ∙ fst (GroupPath _ _) (GroupIso→GroupEquiv (GrIso-πΩ-π {A = S₊∙ 3} n))
    ∙ sym (fst (GroupPath _ _) (GroupIso→GroupEquiv (π'Gr≅πGr (suc n) (S₊∙ 3))))

abstract
  four : Exponent 2 (π'Gr 3 (S₊∙ 3))
  four = reduce _ four-three-square

  five : Exponent 2 (π'Gr 4 (S₊∙ 3))
  five = reduce _ (Tiny.square (π'Gr 4 (S₊∙ 3)) five-three-bound)

  seven : EtaOnto → Exponent 2 G
  seven eta = reduce G λ x → T.rec (ST.squash₂ _ _)
    (λ { (a , e) → subst (DoubleZero G) e (pre-square a) }) (eta x)

  at-three : Kill 2 2
  at-three = subst (Exponent 2) (sym (shift 2)) four

  at-four : Kill 3 2
  at-four = subst (Exponent 2) (sym (shift 3)) five

  at-five : Kill 4 12
  at-five = subst (Exponent 12) (sym (shift 4)) twelve

  at-six : EtaOnto → Kill 5 2
  at-six eta = subst (Exponent 2) (sym (shift 5)) (seven eta)
