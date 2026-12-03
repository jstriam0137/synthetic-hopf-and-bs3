{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.LoopPairingNaturality where

-- First-variable looping of an actual smash pairing and its full
-- pointed naturality in both inputs and the output. The construction
-- uses the actual smash adjunction and the actual loop-function Iso.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; rUnit)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙; ΩfunExtIso)
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.SmashNaturality as Natural
import HopfInvariantOne.Geometry.SmashFactorNaturality as Factor

private variable ℓ : Level

loop-evaluation : (A B : Pointed ℓ) → Ω (A →∙ B ∙) →∙ (A →∙ Ω B ∙)
loop-evaluation A B = Iso.fun (ΩfunExtIso A B) , refl

loop-curried : {A B C : Pointed ℓ}
  → (A →∙ (B →∙ C ∙)) → Ω A →∙ (B →∙ Ω C ∙)
loop-curried {B = B} {C = C} u = loop-evaluation B C ∘∙ Ω→ u

curry : {A B C : Pointed ℓ} → (A ⋀∙ B →∙ C) → A →∙ (B →∙ C ∙)
curry {A = A} {B = B} {C = C} = Iso.inv (Smash.adjunctionIso A B C)

loop-first : {A B C : Pointed ℓ} → (A ⋀∙ B →∙ C) → Ω A ⋀∙ B →∙ Ω C
loop-first μ = Smash.uncurry (loop-curried (curry μ))

loop-evaluation-post : (B : Pointed ℓ) {C D : Pointed ℓ} (h : C →∙ D)
  → post∘∙ B (Ω→ h) ∘∙ loop-evaluation B C
    ≡ loop-evaluation B D ∘∙ Ω→ (post∘∙ B h)
loop-evaluation-post B {C} {D} h =
  →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath (typ D) refl))
    (funExt λ p → →∙Homogeneous≡ (isHomogeneousPath (typ D) refl)
      (funExt λ b → sym (cong-∙∙ (λ u → u .fst b)
        (sym (post∘∙ B h .snd)) (cong (post∘∙ B h .fst) p) (post∘∙ B h .snd))))

loop-evaluation-pre : {B B' : Pointed ℓ} (g : B →∙ B') (C : Pointed ℓ)
  → Factor.precompose-map g (Ω C) ∘∙ loop-evaluation B' C
    ≡ loop-evaluation B C ∘∙ Ω→ (Factor.precompose-map g C)
loop-evaluation-pre {B} {B'} g C =
  →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath (typ C) refl))
    (funExt λ p → →∙Homogeneous≡ (isHomogeneousPath (typ C) refl)
      (funExt λ b → sym
        (cong-∙∙ (λ u → u .fst b)
          (sym (Factor.precompose-map g C .snd))
          (cong (Factor.precompose-map g C .fst) p)
          (Factor.precompose-map g C .snd)
        ∙ sym (rUnit (λ i → p i .fst (g .fst b))))))

loop-curried-post : {A B C D : Pointed ℓ}
  (h : C →∙ D) (u : A →∙ (B →∙ C ∙))
  → post∘∙ B (Ω→ h) ∘∙ loop-curried u
    ≡ loop-curried (post∘∙ B h ∘∙ u)
loop-curried-post {B = B} {C = C} {D = D} h u =
  sym (∘∙-assoc (post∘∙ B (Ω→ h)) (loop-evaluation B C) (Ω→ u))
  ∙ cong (_∘∙ Ω→ u) (loop-evaluation-post B h)
  ∙ ∘∙-assoc (loop-evaluation B D) (Ω→ (post∘∙ B h)) (Ω→ u)
  ∙ cong (loop-evaluation B D ∘∙_) (sym (Ω→∘∙ (post∘∙ B h) u))

loop-curried-first : {A A' B C : Pointed ℓ}
  (f : A →∙ A') (u : A' →∙ (B →∙ C ∙))
  → loop-curried (u ∘∙ f) ≡ loop-curried u ∘∙ Ω→ f
loop-curried-first {B = B} {C = C} f u =
  cong (loop-evaluation B C ∘∙_) (Ω→∘∙ u f)
  ∙ sym (∘∙-assoc (loop-evaluation B C) (Ω→ u) (Ω→ f))

loop-curried-second : {A B B' C : Pointed ℓ}
  (g : B →∙ B') (u : A →∙ (B' →∙ C ∙))
  → loop-curried (Factor.precompose-map g C ∘∙ u)
    ≡ Factor.precompose-map g (Ω C) ∘∙ loop-curried u
loop-curried-second {B = B} {B' = B'} {C = C} g u =
  cong (loop-evaluation B C ∘∙_) (Ω→∘∙ (Factor.precompose-map g C) u)
  ∙ sym (∘∙-assoc (loop-evaluation B C) (Ω→ (Factor.precompose-map g C)) (Ω→ u))
  ∙ cong (_∘∙ Ω→ u) (sym (loop-evaluation-pre g C))
  ∙ ∘∙-assoc (Factor.precompose-map g (Ω C)) (loop-evaluation B' C) (Ω→ u)

curry-post : {A B C D : Pointed ℓ} (h : C →∙ D) (μ : A ⋀∙ B →∙ C)
  → curry (h ∘∙ μ) ≡ post∘∙ B h ∘∙ curry μ
curry-post {A = A} {B = B} {C = C} {D = D} h μ =
  cong (curry {A = A} {B = B} {C = D})
    (cong (h ∘∙_) (sym (Iso.sec (Smash.adjunctionIso A B C) μ))
      ∙ Natural.uncurry-postcompose h (curry μ))
  ∙ Iso.ret (Smash.adjunctionIso A B D) (post∘∙ B h ∘∙ curry μ)

curry-first : {A A' B C : Pointed ℓ} (f : A →∙ A') (μ : A' ⋀∙ B →∙ C)
  → curry (μ ∘∙ (f ⋀→∙ idfun∙ B)) ≡ curry μ ∘∙ f
curry-first {A = A} {A' = A'} {B = B} {C = C} f μ =
  cong (curry {A = A} {B = B} {C = C})
    (cong (_∘∙ (f ⋀→∙ idfun∙ B)) (sym (Iso.sec (Smash.adjunctionIso A' B C) μ))
      ∙ Smash.uncurry-precompose f (curry μ))
  ∙ Iso.ret (Smash.adjunctionIso A B C) (curry μ ∘∙ f)

curry-second : {A B B' C : Pointed ℓ} (g : B →∙ B') (μ : A ⋀∙ B' →∙ C)
  → curry (μ ∘∙ (idfun∙ A ⋀→∙ g)) ≡ Factor.precompose-map g C ∘∙ curry μ
curry-second {A = A} {B = B} {B' = B'} {C = C} g μ =
  cong (curry {A = A} {B = B} {C = C})
    (cong (_∘∙ (idfun∙ A ⋀→∙ g)) (sym (Iso.sec (Smash.adjunctionIso A B' C) μ))
      ∙ Factor.uncurry-factor g (curry μ))
  ∙ Iso.ret (Smash.adjunctionIso A B C) (Factor.precompose-map g C ∘∙ curry μ)

loop-first-post : {A B C D : Pointed ℓ} (h : C →∙ D) (μ : A ⋀∙ B →∙ C)
  → Ω→ h ∘∙ loop-first μ ≡ loop-first (h ∘∙ μ)
loop-first-post h μ = Natural.uncurry-postcompose (Ω→ h) (loop-curried (curry μ))
  ∙ cong Smash.uncurry (loop-curried-post h (curry μ))
  ∙ cong (λ u → Smash.uncurry (loop-curried u)) (sym (curry-post h μ))

loop-first-first : {A A' B C : Pointed ℓ} (f : A →∙ A') (μ : A' ⋀∙ B →∙ C)
  → loop-first (μ ∘∙ (f ⋀→∙ idfun∙ B))
    ≡ loop-first μ ∘∙ (Ω→ f ⋀→∙ idfun∙ B)
loop-first-first f μ = cong (λ u → Smash.uncurry (loop-curried u)) (curry-first f μ)
  ∙ cong Smash.uncurry (loop-curried-first f (curry μ))
  ∙ sym (Smash.uncurry-precompose (Ω→ f) (loop-curried (curry μ)))

loop-first-second : {A B B' C : Pointed ℓ} (g : B →∙ B') (μ : A ⋀∙ B' →∙ C)
  → loop-first (μ ∘∙ (idfun∙ A ⋀→∙ g))
    ≡ loop-first μ ∘∙ (idfun∙ (Ω A) ⋀→∙ g)
loop-first-second g μ = cong (λ u → Smash.uncurry (loop-curried u)) (curry-second g μ)
  ∙ cong Smash.uncurry (loop-curried-second g (curry μ))
  ∙ sym (Factor.uncurry-factor g (loop-curried (curry μ)))

smash-factor : {A A' B B' : Pointed ℓ} (f : A →∙ A') (g : B →∙ B')
  → (f ⋀→∙ g) ≡ (idfun∙ A' ⋀→∙ g) ∘∙ (f ⋀→∙ idfun∙ B)
smash-factor {A' = A'} {B = B} f g =
  sym (cong₂ _⋀→∙_ (∘∙-idʳ f) (∘∙-idˡ g))
  ∙ ⋀→∙-comp f (idfun∙ A') (idfun∙ B) g

loop-first-pre : {A A' B B' C : Pointed ℓ}
  (f : A →∙ A') (g : B →∙ B') (μ : A' ⋀∙ B' →∙ C)
  → loop-first (μ ∘∙ (f ⋀→∙ g)) ≡ loop-first μ ∘∙ (Ω→ f ⋀→∙ g)
loop-first-pre {A' = A'} {B = B} f g μ =
  cong (λ k → loop-first (μ ∘∙ k)) (smash-factor f g)
  ∙ cong loop-first (sym (∘∙-assoc μ (idfun∙ A' ⋀→∙ g) (f ⋀→∙ idfun∙ B)))
  ∙ loop-first-first f (μ ∘∙ (idfun∙ A' ⋀→∙ g))
  ∙ cong (_∘∙ (Ω→ f ⋀→∙ idfun∙ B)) (loop-first-second g μ)
  ∙ ∘∙-assoc (loop-first μ) (idfun∙ (Ω A') ⋀→∙ g) (Ω→ f ⋀→∙ idfun∙ B)
  ∙ cong (loop-first μ ∘∙_) (sym (smash-factor (Ω→ f) g))

loop-first-natural : {A₀ A₁ B₀ B₁ C₀ C₁ : Pointed ℓ}
  (f : A₀ →∙ A₁) (g : B₀ →∙ B₁) (h : C₀ →∙ C₁)
  (μ₀ : A₀ ⋀∙ B₀ →∙ C₀) (μ₁ : A₁ ⋀∙ B₁ →∙ C₁)
  → h ∘∙ μ₀ ≡ μ₁ ∘∙ (f ⋀→∙ g)
  → Ω→ h ∘∙ loop-first μ₀ ≡ loop-first μ₁ ∘∙ (Ω→ f ⋀→∙ g)
loop-first-natural f g h μ₀ μ₁ square =
  loop-first-post h μ₀ ∙ cong loop-first square ∙ loop-first-pre f g μ₁
