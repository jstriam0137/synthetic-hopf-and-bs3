{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module JamesQuadraticCollapse where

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
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import Cubical.Homotopy.HopfInvariant.Base using (Hⁿ-Sⁿ≅ℤ-nice-generator)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
import JamesRimPrimaryLift as J
import JamesRimBottomConnectivity as Quot
import JamesThreeLetterProduct as T

open import JamesQuadraticGeometry public using (quadratic₂; top-operation; through-collapse; evaluate; evaluates-at-one)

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
  normalized : coHom 4 (S₊ 4)
  normalized = ST.∣ ∣_∣ₕ ∣₂

-- The two orientations of the normalized sphere cohomology generator.
top-operation-is-generator : (ST.∣ top-operation ∣₂ ≡ normalized) ⊎ (ST.∣ top-operation ∣₂ ≡ -ₕ normalized)
top-operation-is-generator = Primitive.sign (coHomGr 4 (S₊ 4)) (Hⁿ-Sⁿ≅ℤ 3) normalized ST.∣ top-operation ∣₂
  (Hⁿ-Sⁿ≅ℤ-nice-generator 2) evaluate evaluates-at-one

private
  transfer : (G H : Group ℓ-zero) (h : GroupHom G H) (x a : fst G) (b : fst H)
    → fst h x ≡ b → (x ≡ a) ⊎ (x ≡ GroupStr.inv (snd G) a)
    → (b ≡ fst h a) ⊎ (b ≡ GroupStr.inv (snd H) (fst h a))
  transfer G H h x a b eq (inl p) = inl (sym eq ∙ cong (fst h) p)
  transfer G H h x a b eq (inr p) = inr (sym eq ∙ cong (fst h) p ∙ IsGroupHom.presinv (snd h) a)

collapse-calibration : (ST.∣ quadratic₂ ∣₂ ≡ coHomFun 4 (fst J.collapse) normalized)
  ⊎ (ST.∣ quadratic₂ ∣₂ ≡ -ₕ (coHomFun 4 (fst J.collapse) normalized))
collapse-calibration = transfer (coHomGr 4 (S₊ 4)) (coHomGr 4 (typ J.stage))
  (coHomMorph 4 (fst J.collapse)) ST.∣ top-operation ∣₂ normalized ST.∣ quadratic₂ ∣₂
  (cong ST.∣_∣₂ (funExt through-collapse)) top-operation-is-generator
