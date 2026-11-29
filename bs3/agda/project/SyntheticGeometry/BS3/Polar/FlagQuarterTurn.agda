{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Polar.FlagQuarterTurn where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Homotopy.Connected
open import Cubical.HITs.S1 using (isGroupoidS¹)
open import Cubical.HITs.Susp using (Susp; Susp≃joinBool)
import Cubical.HITs.Join as Join
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base using (polar-swap)
open import SyntheticGeometry.BS3.Polar.Directions using (square-circle)
open import SyntheticGeometry.BS3.Polar.CircleTruncation using (suspension-connected)

private
  bool-cases : (a b : Bool) → (a ≡ b) ⊎ (a ≡ not b)
  bool-cases true true = inl refl
  bool-cases true false = inr refl
  bool-cases false true = inr refl
  bool-cases false false = inl refl

module Construction (T : TwoPointSets) where
  V = T .fst
  E = Join.join V V
  n : V → V
  n = polar-swap T .fst

  quarter-turn : E ≃ E
  quarter-turn = compEquiv (isoToEquiv Join.join-comm)
    (isoToEquiv (Join.Iso→joinIso (equivToIso (polar-swap T)) (idIso {A = V})))
  plane-reverse : E ≃ E
  plane-reverse = isoToEquiv (Join.Iso→joinIso (equivToIso (polar-swap T)) (equivToIso (polar-swap T)))

  private
    cases-sign : (t u : V) → PT.∥ (t ≡ u) ⊎ (t ≡ n u) ∥₁
    cases-sign t u = PT.rec PT.squash₁ choose (T .snd)
      where
      choose : V ≃ Bool → PT.∥ (t ≡ u) ⊎ (t ≡ n u) ∥₁
      choose e = pick (bool-cases (e .fst t) (e .fst u))
        where
        flip-read : e .fst (n u) ≡ not (e .fst u)
        flip-read = Two.flip-natural (T .snd) PT.∣ idEquiv Bool ∣₁ e u
          ∙ Two.flip-bool PT.∣ idEquiv Bool ∣₁ (e .fst u)
        pick : ((e .fst t ≡ e .fst u) ⊎ (e .fst t ≡ not (e .fst u)))
          → PT.∥ (t ≡ u) ⊎ (t ≡ n u) ∥₁
        pick (inl p) = PT.∣ inl (isoFunInjective (equivToIso e) _ _ p) ∣₁
        pick (inr p) = PT.∣ inr (isoFunInjective (equivToIso e) _ _ (p ∙ sym flip-read)) ∣₁

    groupoid-E : isGroupoid E
    groupoid-E = PT.rec isPropIsGroupoid
      (λ e → isOfHLevelRespectEquiv 3 (invEquiv e) isGroupoidS¹) (square-circle T)

    Equation : V → V → Type₀
    Equation t u = Join.push t u ∙ sym (Join.push (n u) u)
      ≡ Join.push t t ∙ sym (Join.push (n u) t)
    square-turn : (t u : V) → Equation t u
    square-turn t u = PT.rec (groupoid-E _ _ _ _) decide (cases-sign t u)
      where
      decide : (t ≡ u) ⊎ (t ≡ n u) → Equation t u
      decide (inl p) = subst (λ t → Equation t u) (sym p) refl
      decide (inr p) = subst (λ t → Equation t u) (sym p)
        (rCancel (Join.push (n u) u) ∙ sym (rCancel (Join.push (n u) (n u))))

  rotate-paths : (x : E) → x ≡ quarter-turn .fst x
  rotate-paths (Join.inl t) = Join.push t t
  rotate-paths (Join.inr u) = sym (Join.push (n u) u)
  rotate-paths (Join.push t u i) j = compPath→Square (square-turn t u) i j

  quarter-commutes : (x : E)
    → quarter-turn .fst (plane-reverse .fst x) ≡ plane-reverse .fst (quarter-turn .fst x)
  quarter-commutes x = sym (rotate-paths (plane-reverse .fst x))
    ∙ cong (plane-reverse .fst) (rotate-paths x)
  quarter-commutes-left : (t : V) → quarter-commutes (Join.inl t) ≡ refl
  quarter-commutes-left t = lCancel (Join.push (n t) (n t))
  quarter-commutes-right : (t : V) → quarter-commutes (Join.inr t) ≡ refl
  quarter-commutes-right t = rCancel (Join.push (n (n t)) (n t))

  NormalSphere = Join.join Bool E
  normal-turn : NormalSphere ≃ NormalSphere
  normal-turn = isoToEquiv (Join.Iso→joinIso (idIso {A = Bool}) (equivToIso quarter-turn))
  normal-antipode : NormalSphere → NormalSphere
  normal-antipode = Join.join→ not (plane-reverse .fst)
  normal-isotopy : (x : NormalSphere) → x ≡ normal-turn .fst x
  normal-isotopy (Join.inl b) = refl
  normal-isotopy (Join.inr x) = cong Join.inr (rotate-paths x)
  normal-isotopy (Join.push b x i) j = Join.push b (rotate-paths x j) i
  normal-pole-arc : (t : V)
    → normal-isotopy (Join.inr (Join.inl t)) ≡ cong Join.inr (Join.push t t)
  normal-pole-arc t = refl

  normal-simply-connected : isConnected 3 NormalSphere
  normal-simply-connected = isConnectedRetractFromIso 3
    (equivToIso (compEquiv (isoToEquiv Join.join-comm) (invEquiv Susp≃joinBool)))
    (suspension-connected E (square-circle T))
