{-# OPTIONS --safe --cubical --guardedness #-}
module FifthDoubleLoop where

-- A strict loop representative of postcomposition by degree two.
-- On π₁₂(S⁵) this is doubling because E₅ is monic.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed; suspFun∙)
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SevenFibreHopf using (module Adj)
open import HopfLiftDesuspension using (suspend-composite-at)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class; suspended-degree-class)
import UnstableFiveMono
open IsGroupHom

X = Ω (S₊∙ 5)
j = toSuspPointed (S₊∙ 4)
d = degree 3 2
e = suspFun∙ (fst d)
D : X →∙ X
D = cong (fst e) , refl
A = π'Gr 10 X
module L = Adj (S₊∙ 4)
private
  U = π'Gr 11 (S₊∙ 5)
  V = π'Gr 12 (S₊∙ 6)
  E = suspMapπ'Hom {A = S₊∙ 5} 11

  abstract
    twice : (x : fst U) → fst (π'∘∙Hom 11 e) x ≡ pos 2 ℤ[ U ]· x
    twice = S.elim (λ _ → S.isSetPathImplicit) λ u →
      isInjective→isMono E UnstableFiveMono.injective {∣ e ∘∙ u ∣₂} {pos 2 ℤ[ U ]· ∣ u ∣₂}
        (cong ∣_∣₂ (suspend-composite-at 4 11 e u)
          ∙ cong (S.map (_∘∙ suspMap 11 u)) (cong (fst (suspMapπ'Hom {A = S₊∙ 5} 4))
            (ordinary-degree-class 3 2) ∙ suspended-degree-class 4 2)
          ∙ target-degree u 2 ∙ sym (homPresℤ· E ∣ u ∣₂ (pos 2)))

abstract
  natural : (n : ℕ) (u : π' (suc n) X) →
    fst (L.up n) (fst (π'∘∙Hom n D) u) ≡ fst (π'∘∙Hom (suc n) e) (fst (L.up n) u)
  natural n = S.elim (λ _ → S.isSetPathImplicit) λ g →
    cong ∣_∣₂ (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl))

  double : (u : fst A) → fst (π'∘∙Hom 10 D) u ≡ pos 2 ℤ[ A ]· u
  double u = isoFunInjective (fst (L.adj 10)) (fst (π'∘∙Hom 10 D) u) (pos 2 ℤ[ A ]· u)
    (natural 10 u ∙ twice (fst (L.up 10) u) ∙ sym (homPresℤ· (L.up 10) u (pos 2)))

  action : D ∘∙ j ≡ j ∘∙ d
  action = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
    cong-∙ (fst e) (merid x) (sym (merid (pt (S₊∙ 4))))
      ∙ cong (merid (fst d x) ∙_) (cong (λ y → sym (merid y)) (snd d)))
