{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthWordReduction where

-- Ignore the orientation sign and the three odd coefficients after
-- change of coefficients. In particular we need no expanded power 945.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.GroupStructure using (coHomGr; coHomFun; _+ₕ_; -ₕ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (-ₕDistₗ)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MiddleCoordinates using (D₂)
open import StemSeven.JamesPowers using (mul; right)
open import TwelfthJamesColumn using (module Coefficient)
open Coefficient using (D₈)
open import EvenWordSquare using (module Four)
import FiveClasses as F
import FifthWordPower as Q
import StemSeven.JamesProduct as P
import StemSeven.JamesInduction as Ind
import JamesCoefficients as C
import JamesTest
open import TenthWordProduct using (divided; D₁₀)
open IsGroupHom

fifth = Q.quintic ∘ fst F.encode

private
  abstract
    linear-agrees : ST.∣ Four.linear ∣₂ ≡ ST.∣ P.linear ∣₂
    linear-agrees = Ind.On.induction (S₊∙ 4) 4 Four.linear P.linear refl λ a w ih →
      cong (ST.∣ Four.u ∘ a ∣₂ +ₕ_) ih

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  private module M = C.On h p
  open M using (a)

  d : coHom 20 L
  d = ST.∣ fifth ∘ fst h ∣₂

  private
    w = fst F.encode ∘ fst h
    abstract
      first : ST.∣ Four.linear ∘ w ∣₂ ≡ a
      first = cong (coHomFun 4 (fst h)) (cong (coHomFun 4 (fst F.encode)) linear-agrees
        ∙ cong ST.∣_∣₂ (sym F.linear))

      formula : mul 5 d ≡ mul 105 (a ⌣ D₈)
      formula = sym (Q.fifth w) ∙ cong₂ _⌣_ first (Coefficient.On.formula h p)
        ∙ right 4 16 105 a D₈

  module At (K : Group₀) (kill : (x : fst K) → GroupStr._·_ (snd K) x x ≡ GroupStr.1g (snd K))
    (g : GroupHom (coHomGr 20 L) K) where
    private
      module U = GroupStr (snd K)
      odd : (k : ℕ) (x : fst K) → pos (suc (k · 2)) ℤ[ K ]· x ≡ x
      odd zero x = U.·IdR x
      odd (suc k) x = cong (x U.·_) (cong (x U.·_) (odd k x) ∙ kill x) ∙ U.·IdR x

      abstract
        mod : (k : ℕ) (x : coHom 20 L) → fst g (mul (suc (k · 2)) x) ≡ fst g x
        mod k x = homPresℤ· g x _ ∙ odd k (fst g x)

        sign : (x : coHom 20 L) → fst g (-ₕ x) ≡ fst g x
        sign x = presinv (snd g) x ∙ sym (GroupTheory.invUniqueL K
          {g = fst g x} {h = fst g x} (kill (fst g x)))

        orient : fst g (a ⌣ D₈) ≡ fst g (D₂ ⌣ D₈)
        orient = choose M.four
          where
          choose : (a ≡ D₂) ⊎ (a ≡ -ₕ D₂) → fst g (a ⌣ D₈) ≡ fst g (D₂ ⌣ D₈)
          choose (inl r) = cong (fst g) (cong (_⌣ D₈) r)
          choose (inr r) = cong (fst g) (cong (_⌣ D₈) r ∙ sym (-ₕDistₗ 4 16 D₂ D₈))
            ∙ sign (D₂ ⌣ D₈)

    abstract
      reduced : fst g d ≡ fst g D₁₀
      reduced = sym (mod 2 d) ∙ cong (fst g) formula ∙ mod 52 (a ⌣ D₈) ∙ orient
        ∙ cong (fst g) divided ∙ mod 22 D₁₀
