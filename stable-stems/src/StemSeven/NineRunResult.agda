{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunResult where

-- Reduction of the postcomposition test to just one attaching map
-- in the circle bundle. The antecedent appears only when η₇ lifts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
import Cubical.Data.Unit
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp^'; north; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (isSurjectiveSuspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StemSeven.LowerStableStems using (Fourth; Fifth)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.PairCollapse using (inc; collapse; module Under)
open import StemSeven.JamesEta using (η₆; η₇)
open import SuspendedEtaChain using (η₅; ClassChoice; six-five-choice)
open import StemSeven.NineRunExcision using (up; compose; Through; module BM)
open import StemSeven.NineRunRead using (Test; result; evaluate; odd; read)
import StemSeven.NineRunRead as Read
import StemSeven.NineRunSplit as Split
import StemSeven.NineRunLift as Lift7
import StemSeven.NineRunBottom as Bottom

private
  raise : (n : ℕ) (g : π' (suc (suc (suc n))) (S₊∙ (suc (suc n))))
    → ((x : _) → ClassChoice {π'Gr (suc (suc n)) (S₊∙ (suc (suc n)))} g x)
    → (x : _) → ClassChoice {π'Gr (suc (suc (suc n))) (S₊∙ (suc (suc (suc n))))}
      (fst (suspMapπ'Hom (suc (suc n))) g) x
  raise n g pick x = T.rec T.squash₁ (λ { (y , p) → T.map (cases y p) (pick y) }) (isSurjectiveSuspMap n x)
    where
    E = suspMapπ'Hom {A = S₊∙ (suc (suc n))} (suc (suc n))
    cases : (y : _) → fst E y ≡ x → (y ≡ 1π' _) ⊎ (y ≡ g) → (x ≡ 1π' _) ⊎ (x ≡ fst E g)
    cases y p (inl q) = inl (sym p ∙ cong (fst E) q ∙ IsGroupHom.pres1 (snd E))
    cases y p (inr q) = inr (sym p ∙ cong (fst E) q)

  abstract
    choice : (y : S₊ 8 → S₊ 7) → T.∥ (y ≡ (λ _ → ptSn 7)) ⊎ (y ≡ fst η₇) ∥₁
    choice y = Tr.rec T.squash₁ (λ p →
      T.rec T.squash₁ (λ
        { (inl q) → T.map (λ h → inl (cong fst h))
            (Iso.fun (ST.PathIdTrunc₀Iso {a = y , p} {b = const∙ _ _}) q)
        ; (inr q) → T.map (λ h → inr (cong fst h))
            (Iso.fun (ST.PathIdTrunc₀Iso {a = y , p} {b = η₇}) q) })
        (raise 4 ST.∣ η₆ ∣₂ (raise 3 ST.∣ η₅ ∣₂ six-five-choice) ST.∣ y , p ∣₂))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (sphereConnected 7)) (y (ptSn 8)) (ptSn 7)))

    boundary : {A : Type₀} (f : S₊ 6 → A) (x : P.cofib f) →
      suspFun f (collapse x) ≡ north
    boundary f (P.inl _) = refl
    boundary f (P.inr a) j = merid a (~ j)
    boundary f (P.push a i) j = merid (f a) (i ∧ ~ j)

module On (e : Enhanced) where
  open Enhanced e
  open Lift7.On e using (X₆; X₇; c₆; r₇; seven)
  Local = suspFun a₆ ∘ fst η₇ ≡ (λ _ → north) →
    T.∥ Σ[ b ∈ Susp^' 5 X₆ ] up 5 a₆ ≡ (λ _ → b) ∥₁
  private
    i = inc a₆
    module M = BM 3 6 8 i c₆ (inrConnected 7 (λ _ → Cubical.Data.Unit.tt) a₆
      (isConnected→isConnectedFun 7 (sphereConnected 6))) (0 , refl)
    module K = Split.Cell a₆
    g = evaluate r₇

    abstract
      dichotomy : Local → (y : S₊ 8 → X₇) → T.∥ Through 8 i y ⊎ K.Split ∥₁
      dichotomy l y = T.map (λ
        { (inl p) → inl (M.factor (Under.sphere a₆) y
          T.∣ funExt (λ x → Under.law a₆ (y x)) ∙ p ∙ funExt (λ _ → merid (ptSn 6)) ∣₁)
        ; (inr p) → inr (T.rec T.squash₁ (λ { (b , q) → K.split b q })
          (l (cong (suspFun a₆ ∘_) (sym p) ∙ funExt (boundary a₆ ∘ y)))) })
        (choice (collapse ∘ y))

      vanish : Fourth → Fifth → Local → (p : Read.P) (y : S₊ 8 → X₇) →
        Read.Null p (g ∘ up 5 y)
      vanish four five l p y =
        let k = λ z → odd p (g ∘ up 5 i) z (Bottom.On.three e four five)
        in T.rec T.squash₁ (λ
          { (inl low) → T.rec T.squash₁ (λ { (z , q) →
              subst (Read.Null p) (cong (g ∘_) (sym (compose 5 i z) ∙ cong (up 5) q)) (k (up 5 z)) }) low
          ; (inr s) → K.reduce five s p g (up 5 y) k }) (dichotomy l y)

  abstract
    finish : Fourth → Fifth → Local → Test
    finish four five l p x = T.rec (ST.squash₂ _ _) (λ { (y , q) →
      subst (result p) q (Read.read p r₇ y (vanish four five l p y)) }) (seven x)

