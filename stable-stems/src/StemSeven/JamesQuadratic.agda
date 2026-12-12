{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesQuadratic where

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
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
import StemSeven.JamesReading as J
import StemSeven.JamesBottomConnectivity as Quot
import StemSeven.JamesProduct as T

private
  module JamesQuadraticGeometry where
    open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ; HⁿSⁿ-gen)
    import StemSeven.JamesCross as Cross

    private
      X = S₊ 4
      u : X → coHomK 4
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

      read₂ : J.J₂.Stage.𝕁 2 → W.James (S₊∙ 4)
      read₂ w = T.as-words (Iw.incl w)
      two-read : (x y : X) → read₂ (two x y) ≡ x W.∷ y W.∷ W.[]
      two-read x y = cong T.as-words (Iw.unit (two x y))
        ∙ T.three-letters-agree (ptSn 4 , x , y) ∙ sym (W.unit (x W.∷ y W.∷ W.[]))
      one-read : (x : X) → read₂ (Iw.incl (one x)) ≡ x W.∷ W.[]
      one-read x = cong read₂ (Iw.unit (one x)) ∙ two-read (ptSn 4) x ∙ sym (W.unit (x W.∷ W.[]))
      singleQ : (x : X) → T.quadratic (x W.∷ W.[]) ≡ 0ₖ 8
      singleQ x = rUnitₖ 8 _ ∙ ⌣ₖ-0ₖ 4 4 (u x)
      doubleQ : (x y : X) → T.quadratic (x W.∷ y W.∷ W.[]) ≡ u x ⌣ₖ u y
      doubleQ x y = cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (rUnitₖ 4 _)) (singleQ y) ∙ rUnitₖ 8 _

    quadratic₂ : typ J.stage → coHomK 8
    quadratic₂ c = T.quadratic (read₂ (fst e c))

    private
      bottom-zero : (x : X) → quadratic₂ (Quot.stage-base x) ≡ 0ₖ 8
      bottom-zero x = cong T.quadratic (cong read₂ (bottom-equiv x) ∙ one-read x) ∙ singleQ x

      on-cofiber : P.cofib Quot.stage-base → coHomK 8
      on-cofiber (P.inl tt) = 0ₖ 8
      on-cofiber (P.inr c) = quadratic₂ c
      on-cofiber (P.push x i) = bottom-zero x (~ i)

    -- This classifies the actual quadratic word operation on the top quotient.
    top-operation : S₊ 8 → coHomK 8
    top-operation = on-cofiber ∘ Iso.inv Quot.stage-quotient

    through-collapse : (c : typ J.stage) → top-operation (fst J.collapse c) ≡ quadratic₂ c
    through-collapse c = cong top-operation (sym (Quot.stage-quotient-on-stage c))
      ∙ cong on-cofiber (Iso.ret Quot.stage-quotient (P.inr c))

    private
      inputs : X × X → S₊ 8
      inputs (x , y) = fst J.collapse (invEq e (two x y))
      on-inputs : (p : X × X) → top-operation (inputs p) ≡ u (fst p) ⌣ₖ u (snd p)
      on-inputs (x , y) = through-collapse (invEq e (two x y))
        ∙ cong T.quadratic (cong read₂ (secEq e (two x y)) ∙ two-read x y) ∙ doubleQ x y

    private
      product-coordinate = Cross.productIso

    evaluate : GroupHom (coHomGr 8 (S₊ 8)) ℤGroup
    evaluate = compGroupHom (coHomMorph 8 inputs) (GroupIso→GroupHom product-coordinate)

    evaluates-at-one : fst evaluate ST.∣ top-operation ∣₂ ≡ pos 1
    evaluates-at-one = cong (Iso.fun (fst product-coordinate))
      (cong ST.∣_∣₂ (funExt on-inputs)) ∙ Cross.cross-unit

open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import Cubical.Homotopy.HopfInvariant.Base using (Hⁿ-Sⁿ≅ℤ-nice-generator)

open JamesQuadraticGeometry public using (quadratic₂; top-operation; through-collapse; evaluate; evaluates-at-one)

private
  divisor : (m n : ℕ) → m N.· n ≡ 1 → n ≡ 1
  divisor zero _ p = Empty.rec (snotz (sym p))
  divisor (suc m) zero p = Empty.rec (snotz (sym p ∙ sym (0≡m·0 (suc m))))
  divisor (suc m) (suc zero) p = refl
  divisor (suc m) (suc (suc n)) p = Empty.rec (snotz (injSuc p))

module Primitive (G : Group ℓ-zero) (basis : GroupIso G ℤGroup) (a t : fst G)
  (generator : Iso.inv (fst basis) (pos 1) ≡ a)
  (test : GroupHom G ℤGroup) (at-one : fst test t ≡ pos 1) where
  private
    k = Iso.fun (fst basis) t
    z = Iso.inv (fst basis) (pos 1)
    undo = GroupIso→GroupHom (invGroupIso basis)
    scale : t ≡ k ℤ[ G ]· z
    scale = sym (Iso.ret (fst basis) t) ∙ cong (fst undo) (sym (rUnitℤ·ℤ k))
      ∙ homPresℤ· undo (pos 1) k
    number : k · fst test z ≡ pos 1
    number = ℤ·≡· k (fst test z) ∙ sym (homPresℤ· test z k)
      ∙ cong (fst test) (sym scale) ∙ at-one
    magnitude : abs k ≡ 1
    magnitude = divisor (abs (fst test z)) (abs k)
      (N.·-comm (abs (fst test z)) (abs k) ∙ sym (abs· k (fst test z)) ∙ cong abs number)
  sign : (t ≡ a) ⊎ (t ≡ GroupStr.inv (snd G) a)
  sign with abs→⊎ k 1 magnitude
  ... | inl p = inl (sym (Iso.ret (fst basis) t) ∙ cong (fst undo) p ∙ generator)
  ... | inr p = inr (sym (Iso.ret (fst basis) t) ∙ cong (fst undo) p
    ∙ IsGroupHom.presinv (snd undo) (pos 1) ∙ cong (GroupStr.inv (snd G)) generator)

private
  normalized : coHom 8 (S₊ 8)
  normalized = ST.∣ ∣_∣ₕ ∣₂

-- The two orientations of the normalized sphere cohomology generator.
top-operation-is-generator : (ST.∣ top-operation ∣₂ ≡ normalized) ⊎ (ST.∣ top-operation ∣₂ ≡ -ₕ normalized)
top-operation-is-generator = Primitive.sign (coHomGr 8 (S₊ 8)) (Hⁿ-Sⁿ≅ℤ 7) normalized ST.∣ top-operation ∣₂
  (Hⁿ-Sⁿ≅ℤ-nice-generator 6) evaluate evaluates-at-one

private
  transfer : (G H : Group ℓ-zero) (h : GroupHom G H) (x a : fst G) (b : fst H)
    → fst h x ≡ b → (x ≡ a) ⊎ (x ≡ GroupStr.inv (snd G) a)
    → (b ≡ fst h a) ⊎ (b ≡ GroupStr.inv (snd H) (fst h a))
  transfer G H h x a b eq (inl p) = inl (sym eq ∙ cong (fst h) p)
  transfer G H h x a b eq (inr p) = inr (sym eq ∙ cong (fst h) p ∙ IsGroupHom.presinv (snd h) a)

collapse-calibration : (ST.∣ quadratic₂ ∣₂ ≡ coHomFun 8 (fst J.collapse) normalized)
  ⊎ (ST.∣ quadratic₂ ∣₂ ≡ -ₕ (coHomFun 8 (fst J.collapse) normalized))
collapse-calibration = transfer (coHomGr 8 (S₊ 8)) (coHomGr 8 (typ J.stage))
  (coHomMorph 8 (fst J.collapse)) ST.∣ top-operation ∣₂ normalized ST.∣ quadratic₂ ∣₂
  (cong ST.∣_∣₂ (funExt through-collapse)) top-operation-is-generator
