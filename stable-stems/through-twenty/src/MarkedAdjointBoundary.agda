{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MarkedAdjointBoundary where

-- The negative loop boundary used in LoopIncidence.  A factorization
-- of a twice suspended family on the marking sphere specifies the
-- actual null on that sphere and hence the extension over its cone.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; adjoint-postcompose)
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (adjoint-precompose; adjoint-constant)

Σ₊ : Pointed₀ → Pointed₀
Σ₊ X = Susp∙ (typ X)

suspend : {A B : Pointed₀} → A →∙ B → Σ₊ A →∙ Σ₊ B
suspend g = suspFun∙ (fst g)

boundary : {X L : Pointed₀} (f : X →∙ L) → Ω L →∙ fiber∙ f
fst (boundary {X} f) y = pt X , sym (y ∙ sym (snd f))
snd (boundary {X} f) = cong {B = λ _ → typ (fiber∙ f)}
  (λ z → pt X , sym z) (sym (lUnit (sym (snd f))))

abstract
  consecutive : {X L : Pointed₀} (f : X →∙ L) → boundary f ∘∙ Ω→ f ≡ const∙ _ _
  consecutive {X} {L} = →∙J {A = X} {B = typ L}
    (λ l f → boundary f ∘∙ Ω→ f ≡ const∙ _ _) proof
    where
    proof : (f : typ X → typ L) →
      let q : X →∙ (typ L , f (pt X))
          q = f , refl
      in boundary q ∘∙ Ω→ q ≡ const∙ _ _
    proof f = constantPointed≡ {A = Ω X} {B = fiber∙ {A = X} {B = (typ L , f (pt X))} (f , refl)} _ (funExt λ p →
      cong {B = λ _ → typ (fiber∙ {A = X} {B = (typ L , f (pt X))} (f , refl))}
        (λ z → pt X , sym z)
        (sym (rUnit _) ∙ sym (doubleCompPath-filler refl (cong f p) refl))
      ∙ (λ i → p (~ i) , λ j → f (p (~ i ∧ ~ j))))

adj : {A D : Pointed₀} → (Σ₊ A →∙ D) → A →∙ Ω D
adj = Iso.inv ΩSuspAdjointIso

module _ {A B D : Pointed₀} where

  abstract
    pre : (v : Σ₊ B →∙ D) (u : A →∙ B) →
      adj v ∘∙ u ≡ adj (v ∘∙ suspend u)
    pre v u = sym (Iso.ret ΩSuspAdjointIso (adj v ∘∙ u)) ∙
      cong adj (sym (adjoint-precompose (adj v) u)
        ∙ cong (_∘∙ suspend u) (Iso.sec ΩSuspAdjointIso v))

    post : (v : Σ₊ A →∙ B) (q : B →∙ D) →
      adj (q ∘∙ v) ≡ Ω→ q ∘∙ adj v
    post v q = cong adj (cong (q ∘∙_) (sym (Iso.sec ΩSuspAdjointIso v))
      ∙ adjoint-postcompose (adj v) q) ∙ Iso.ret ΩSuspAdjointIso _

module _ {A D : Pointed₀} where
  zero : adj {A = A} (const∙ _ D) ≡ const∙ _ _
  zero = cong adj (sym (adjoint-constant A D)) ∙ Iso.ret ΩSuspAdjointIso _

module On {S B X L : Pointed₀} (i : S →∙ B) (q : X →∙ L)
  (v : Σ₊ (Σ₊ B) →∙ L) (ν : Σ₊ (Σ₊ S) →∙ X)
  (e : v ∘∙ suspend (suspend i) ≡ q ∘∙ ν) where
  module C = PointedArrow i
  j : Σ₊ B →∙ fiber∙ q
  j = boundary q ∘∙ adj v

  abstract
    null : adj j ∘∙ i ≡ const∙ _ _
    null = pre j i ∙ cong adj (∘∙-assoc (boundary q) (adj v) (suspend i)
      ∙ cong (boundary q ∘∙_) (pre v (suspend i) ∙ cong adj e ∙ post ν q)
      ∙ sym (∘∙-assoc (boundary q) (Ω→ q) (adj ν))
      ∙ cong (_∘∙ adj ν) (consecutive q) ∙ constantPointed≡ _ refl)
      ∙ zero

  extension : C.Cofiber →∙ Ω (fiber∙ q)
  extension = C.specified-extension (adj j) null

  reads : extension ∘∙ C.quotient ≡ adj j
  reads = C.specified-extension-codomain (adj j) null
