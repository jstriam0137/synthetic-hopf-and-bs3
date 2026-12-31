{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreBracketPeriod where

-- For a Toda bracket in a loop space with middle map of degree
-- two, the universal Moore double factors through η. Thus if η kills
-- the suspended last map, every value of the bracket has period two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import StableStems.Range using (module Stem)
open import SuspendedEtaChain using (η₃)
open import ThreeByThree using (Period)
import TodaIndeterminacy
import MooreUnitPair as M
import MooreUnitAction
import MooreUnitResult
import LoopSquare
open S using (∣_∣₂)
open IsGroupHom

η = Stem.suspend 1 η₃ 8
module On {m : ℕ} (X : Pointed₀) (f : S₊∙ 11 →∙ Ω X) (h : S₊∙ (suc m) →∙ S₊∙ 11) where
  module A = TodaIndeterminacy.Spheres f M.degree h
  private module B = A.Triple
  module L = LoopSquare.On X
  G = π'Gr (suc m) (Ω X)
  Test = isInKer (π'∘∙Hom (suc m) η) ∣ suspMap m h ∣₂
  private
    abstract
      top : M.top ≡ B.projection
      top = ΣPathP (funExt (λ { (P.inl _) → refl ; (P.inr x) → refl ; (P.push x i) → refl }) , refl)
      killed : Test → (q : B.Right) → ∣ M.switch ∘∙ B.coextension q ∣₂ ≡ 1π' (suc (suc m))
      killed t q = cong ∣_∣₂ (∘∙-assoc (M.bottom ∘∙ η) M.top (B.coextension q)
        ∙ cong ((M.bottom ∘∙ η) ∘∙_) (cong (_∘∙ B.coextension q) top ∙ B.lift q)
        ∙ ∘∙-assoc M.bottom η (suspMap m h))
        ∙ cong (fst (π'∘∙Hom (suc m) M.bottom)) t ∙ pres1 (snd (π'∘∙Hom (suc m) M.bottom))
      twice : Test → (p : B.Left) → (q : B.Right) → Period 2 G (B.value p q)
      twice t p q = sym (L.doubles (suc m) (B.value p q))
        ∙ cong ∣_∣₂ (sym (∘∙-assoc L.square (B.extension p) (B.coextension q)))
        ∙ cong (S.map (_∘∙ B.coextension q))
          (MooreUnitAction.shifted MooreUnitResult.shift 0 (B.extension p))
        ∙ cong ∣_∣₂ (∘∙-assoc (B.extension p) M.switch (B.coextension q))
        ∙ cong (fst (π'∘∙Hom (suc m) (B.extension p))) (killed t q)
        ∙ pres1 (snd (π'∘∙Hom (suc m) (B.extension p)))

  abstract
    period : Test → (x : fst G) → A.K.Member x → Period 2 G x
    period t x w = T.rec (S.squash₂ _ _) (λ { (p , q , a) → subst (Period 2 G) a (twice t p q) })
      (transport (sym (A.agree x)) w)
