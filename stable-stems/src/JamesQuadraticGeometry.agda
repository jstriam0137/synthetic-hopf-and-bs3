{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module JamesQuadraticGeometry where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz; injSuc; 0≡m·0)
import Cubical.Data.Nat as N
open import Cubical.Data.Int using (ℤ; pos; abs; abs·; _·_; abs→⊎)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
import Cubical.HITs.James.Base as W
import Cubical.HITs.James.Inductive.Base as Iw
import Cubical.HITs.SequentialColimit as Colim
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·ℤ)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ; HⁿSⁿ-gen)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import Cubical.Homotopy.HopfInvariant.Brunerie using (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-abs; Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-⌣)
import JamesRimPrimaryLift as J
import JamesRimBottomConnectivity as Quot
import JamesThreeLetterProduct as T

private
  X = S₊ 2
  u : X → coHomK 2
  u = ∣_∣ₕ
  e = J.J₂.C≃J₂
  chart = J.J₂.Stage.𝕁₂≃P[X×X←X⋁X→X]
  one : X → J.J₂.Stage.𝕁 1
  one x = x Iw.∷ Iw.[]
  two : X → X → J.J₂.Stage.𝕁 2
  two x y = x Iw.∷ one y
  bottom-equiv : (x : X) → fst e (Quot.stage-base x) ≡ Iw.incl (one x)
  bottom-equiv x = cong (invEq chart ∘ fst J.J₂.M≃J₂push) (retEq J.J₂.M≃C (P.inr x))
    ∙ retEq chart (Iw.incl (one x))

  read₂ : J.J₂.Stage.𝕁 2 → W.James (S₊∙ 2)
  read₂ w = T.as-words (Iw.incl w)
  two-read : (x y : X) → read₂ (two x y) ≡ x W.∷ y W.∷ W.[]
  two-read x y = cong T.as-words (Iw.unit (two x y))
    ∙ T.three-letters-agree (ptSn 2 , x , y) ∙ sym (W.unit (x W.∷ y W.∷ W.[]))
  one-read : (x : X) → read₂ (Iw.incl (one x)) ≡ x W.∷ W.[]
  one-read x = cong read₂ (Iw.unit (one x)) ∙ two-read (ptSn 2) x ∙ sym (W.unit (x W.∷ W.[]))
  singleQ : (x : X) → T.quadratic (x W.∷ W.[]) ≡ 0ₖ 4
  singleQ x = rUnitₖ 4 _ ∙ ⌣ₖ-0ₖ 2 2 (u x)
  doubleQ : (x y : X) → T.quadratic (x W.∷ y W.∷ W.[]) ≡ u x ⌣ₖ u y
  doubleQ x y = cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (rUnitₖ 2 _)) (singleQ y) ∙ rUnitₖ 4 _

quadratic₂ : typ J.stage → coHomK 4
quadratic₂ c = T.quadratic (read₂ (fst e c))

private
  bottom-zero : (x : X) → quadratic₂ (Quot.stage-base x) ≡ 0ₖ 4
  bottom-zero x = cong T.quadratic (cong read₂ (bottom-equiv x) ∙ one-read x) ∙ singleQ x

  on-cofiber : P.cofib Quot.stage-base → coHomK 4
  on-cofiber (P.inl tt) = 0ₖ 4
  on-cofiber (P.inr c) = quadratic₂ c
  on-cofiber (P.push x i) = bottom-zero x (~ i)

-- This classifies the actual quadratic word operation on the top quotient.
top-operation : S₊ 4 → coHomK 4
top-operation = on-cofiber ∘ Iso.inv Quot.stage-quotient

through-collapse : (c : typ J.stage) → top-operation (fst J.collapse c) ≡ quadratic₂ c
through-collapse c = cong top-operation (sym (Quot.stage-quotient-on-stage c))
  ∙ cong on-cofiber (Iso.ret Quot.stage-quotient (P.inr c))

private
  inputs : X × X → S₊ 4
  inputs (x , y) = fst J.collapse (invEq e (two x y))
  on-inputs : (p : X × X) → top-operation (inputs p) ≡ u (fst p) ⌣ₖ u (snd p)
  on-inputs (x , y) = through-collapse (invEq e (two x y))
    ∙ cong T.quadratic (cong read₂ (secEq e (two x y)) ∙ two-read x y) ∙ doubleQ x y


private
  product-coordinate = Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-abs 1 1

evaluate : GroupHom (coHomGr 4 (S₊ 4)) ℤGroup
evaluate = compGroupHom (coHomMorph 4 inputs) (GroupIso→GroupHom product-coordinate)

evaluates-at-one : fst evaluate ST.∣ top-operation ∣₂ ≡ pos 1
evaluates-at-one = cong (Iso.fun (fst product-coordinate))
  (cong ST.∣_∣₂ (funExt on-inputs)) ∙ Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-⌣
