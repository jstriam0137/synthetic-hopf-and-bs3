{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunClass where

-- Keep the sign information from RimRunClasses before taking a
-- square. The linear target coordinate detects maps on the first pair.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (+-comm)
open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected; ptSn)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.James.Base as W
import Cubical.HITs.James.Inductive.Base as Iw
import Cubical.HITs.SequentialColimit as Colim
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (-ₕDistₗᵣ)
open import StemSeven.MiddleCoordinates using (D₂)
open import StemSeven.WordCoordinates using (encode)
import StemSeven.LoopPower as H
import StemSeven.JamesProduct as Q
import StemSeven.JamesReading as J
import StemSeven.JamesMixedCup as M
import JamesRimPrimaryLift as K
import JamesQuadraticCollapse as C
import JamesThreeLetterProduct as L

U = Ω (S₊∙ 3)
V = Ω (S₊∙ 5)
σ = toSuspPointed (S₊∙ 4)
Agreement : (U →∙ V) → Type₀
Agreement h = h ∘∙ K.read-word ≡ σ ∘∙ K.collapse

private
  module R = J.J₂.LoopComparison 4 (sphereConnected 4)
    (isConnectedSubtr 2 3 (subst (λ n → isConnected n (S₊ 4)) (+-comm 2 3) (sphereConnected 4)))
  e = J.J₂.C≃J₂
  chart = J.J₂.Stage.𝕁₂≃P[X×X←X⋁X→X]
  one : S₊ 4 → J.J₂.Stage.𝕁 1
  one x = x Iw.∷ Iw.[]
  read₂ : J.J₂.Stage.𝕁 2 → W.James (S₊∙ 4)
  read₂ w = Q.as-words (Iw.incl w)

  abstract
    bottom : (x : S₊ 4) → fst e (P.inr x) ≡ Iw.incl (one x)
    bottom x = cong (invEq chart ∘ fst J.J₂.M≃J₂push) (retEq J.J₂.M≃C (P.inr x))
      ∙ retEq chart (Iw.incl (one x))

    letter : (x : S₊ 4) → read₂ (Iw.incl (one x)) ≡ x W.∷ W.[]
    letter x = cong read₂ (Iw.unit (one x))
      ∙ cong Q.as-words (Iw.unit (ptSn 4 Iw.∷ one x))
      ∙ Q.three-letters-agree (ptSn 4 , ptSn 4 , x)
      ∙ sym (W.unit _) ∙ sym (W.unit _)

    coordinate : (x : S₊ 4) → M.linear (P.inr x) ≡ Tr.∣ x ∣ₕ
    coordinate x = cong Q.linear (cong read₂ (bottom x) ∙ letter x) ∙ rUnitₖ 4 _

abstract
  at-unit : (x : S₊ 4) → H.linear (fst σ x) ≡ Tr.∣ x ∣ₕ
  at-unit x = cong H.linear (sym (R.bottom-is-suspension-unit x))
      ∙ H.linear-stage (P.inr x) ∙ coordinate x

private
  module S = K.J₂.LoopComparison 2 (sphereConnected 2) (isConnectedSubtr 2 1 (sphereConnected 2))
  j = fst K.read-word
  pull = ST.setTruncIso (elim.isIsoPrecompose j 6
    (λ _ → coHomK 4 , Tr.isOfHLevelTrunc 6) S.cell→Ω-connected)
  abstract
    read : (c : typ K.stage) → fst encode (j c) ≡ L.as-words (Iw.incl (fst K.J₂.C≃J₂ c))
    read c = secEq encode (fst S.∞≃words (Colim.incl (fst K.J₂.C≃J₂ c)))
      ∙ cong (fst S.∞≃words) (Colim.push (fst K.J₂.C≃J₂ c))

    back : Iso.fun pull D₂ ≡ ST.∣ C.quadratic₂ ∣₂
    back = cong ST.∣_∣₂ (funExt λ c → cong L.quadratic (read c))

module On (h : U →∙ V) (agree : Agreement h) where
  a : coHom 4 (typ U)
  a = ST.∣ H.linear ∘ fst h ∣₂
  b : coHom 8 (typ U)
  b = ST.∣ H.quadratic ∘ fst h ∣₂

  private
    c : coHom 4 (typ K.stage)
    c = ST.∣ (λ w → Tr.∣ fst K.collapse w ∣ₕ) ∣₂
    abstract
      stage : Iso.fun pull a ≡ c
      stage = cong ST.∣_∣₂ (funExt λ w → cong H.linear (cong (λ g → fst g w) agree)
        ∙ at-unit (fst K.collapse w))

  abstract
    calibrated : (D₂ ≡ a) ⊎ (D₂ ≡ -ₕ a)
    calibrated = choose C.collapse-calibration
      where
      choose : (ST.∣ C.quadratic₂ ∣₂ ≡ c) ⊎ (ST.∣ C.quadratic₂ ∣₂ ≡ -ₕ c) →
        (D₂ ≡ a) ⊎ (D₂ ≡ -ₕ a)
      choose (inl p) = inl (isoFunInjective pull D₂ a (back ∙ p ∙ sym stage))
      choose (inr p) = inr
        (isoFunInjective pull D₂ (-ₕ a) (back ∙ p ∙ cong -ₕ_ (sym stage)))

open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
abstract
  detects : isConnectedFun 6 H.linear
  detects = isConnectedFunCancel (fst σ) H.linear 5
    (isConnectedFunSubtr 5 3 _ (isConnectedσ 3 {A = S₊∙ 4} (sphereConnected 4)))
    (subst (isConnectedFun 6) (sym (funExt at-unit))
      (elim.isConnectedPrecompose Tr.∣_∣ₕ 6
        (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl)))
