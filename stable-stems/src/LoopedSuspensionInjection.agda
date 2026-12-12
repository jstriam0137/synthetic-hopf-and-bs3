{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module LoopedSuspensionInjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; Susp∙; toSuspPointed; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (isMono)
import OrdinaryDoubleSuspension as Suspension

private
  adj : {X Y : Pointed₀} → (X →∙ Ω Y) → (Susp∙ (typ X) →∙ Y)
  adj = Iso.fun ΩSuspAdjointIso

  -- Target naturality, from the pointed-J argument of SteenrodConnecting.
  post : {X Y Z : Pointed₀} (u : X →∙ Ω Y) (v : Y →∙ Z) →
    v ∘∙ adj u ≡ adj (Ω→ v ∘∙ u)
  post {X} {Y} {Z} u = →∙J (λ z v → v ∘∙ adj u ≡ adj (Ω→ v ∘∙ u))
    (λ V → ΣPathP (funExt (λ { north → refl ; south → refl ;
      (merid x j) → λ i → rUnit (cong V (fst u x)) i j }) , sym (rUnit refl)))

  σ₃ = toSuspPointed (S₊∙ 3)
  σ₄ = toSuspPointed (S₊∙ 4)
  lift₂ = Ω→ σ₄ ∘∙ σ₃

looped-unit : Ω (S₊∙ 3) →∙ Ω (Ω (Ω (S₊∙ 5)))
looped-unit = Ω→ lift₂

private
  A : {Y : Pointed₀} → (S₊∙ 5 →∙ Ω Y) → (S₊∙ 6 →∙ Y)
  A = adj
  B : {Y : Pointed₀} → (S₊∙ 6 →∙ Ω Y) → (S₊∙ 7 →∙ Y)
  B = adj
  C : {Y : Pointed₀} → (S₊∙ 7 →∙ Ω Y) → (S₊∙ 8 →∙ Y)
  C = adj

  unit₃ : (f : S₊∙ 6 →∙ S₊∙ 3) → B (σ₃ ∘∙ f) ≡ suspMap 5 f
  unit₃ f = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , refl)
  unit₄ : (f : S₊∙ 7 →∙ S₊∙ 4) → C (σ₄ ∘∙ f) ≡ suspMap 6 f
  unit₄ f = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , refl)

  compare : (f : S₊∙ 5 →∙ Ω (S₊∙ 3)) →
    C (B (A (looped-unit ∘∙ f))) ≡ suspMap 6 (suspMap 5 (A f))
  compare f = cong (λ z → C (B z)) (sym (post f lift₂) ∙ ∘∙-assoc (Ω→ σ₄) σ₃ (A f))
    ∙ cong C (sym (post (σ₃ ∘∙ A f) σ₄) ∙ cong (σ₄ ∘∙_) (unit₃ (A f))) ∙ unit₄ _

  shift = ST.map (A {Y = S₊∙ 3})
  unshift = ST.map (Iso.inv (ΩSuspAdjointIso {A = S₊∙ 5} {B = S₊∙ 3}))
  shift-back : (a : π' 5 (Ω (S₊∙ 3))) → unshift (shift a) ≡ a
  shift-back = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (Iso.ret ΩSuspAdjointIso f)
  shift₃ : π' 5 (Ω (Ω (Ω (S₊∙ 5)))) → π' 8 (S₊∙ 5)
  shift₃ = ST.map (λ f → C (B (A f)))
  factor : (a : π' 5 (Ω (S₊∙ 3))) →
    shift₃ (fst (π'∘∙Hom 4 looped-unit) a) ≡ fst Suspension.second (fst Suspension.first (shift a))
  factor = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (compare f)

looped-unit-mono : isMono (π'∘∙Hom 4 looped-unit)
looped-unit-mono {a} {b} p = sym (shift-back a) ∙ cong unshift
  (Suspension.double-suspension-mono {x = shift a} {y = shift b}
    (sym (factor a) ∙ cong shift₃ p ∙ factor b)) ∙ shift-back b
