{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module WhiteheadOnSuspension where

-- Test nullity after suspension in adjoint coordinates. Both directions
-- preserve actual nullhomotopies, without truncating the extension data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Susp using (ΩSuspAdjointIso; suspFun∙; Susp∙; toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (adjoint-precompose)

module At {A B P : Pointed₀} (f : Susp∙ (typ B) →∙ P) (g : A →∙ B) where
  adj = ΩSuspAdjointIso {A = A} {B = P}
  w = Ω→ f ∘∙ toSuspPointed B
  c = f ∘∙ suspFun∙ (fst g)
  Empty = c ≡ const∙ (Susp∙ (typ A)) P
  Reduced = (x : typ A) → fst w (fst g x) ≡ refl

  private
    d = Iso.inv (ΩSuspAdjointIso {A = B} {B = P}) f ∘∙ g
    abstract
      factor : c ≡ Iso.fun adj d
      factor = cong (_∘∙ suspFun∙ (fst g)) (sym (Iso.sec ΩSuspAdjointIso f))
        ∙ adjoint-precompose (Iso.inv ΩSuspAdjointIso f) g

  abstract
    read : Empty → Reduced
    read h x = cong (λ z → fst z x) (sym (Iso.ret adj d)
      ∙ cong (Iso.inv adj) (sym factor ∙ h))
      ∙ snd (Ω→ (const∙ (Susp∙ (typ A)) P))

    write : Reduced → Empty
    write h = factor ∙ cong (Iso.fun adj) (constantPointed≡ d (funExt h))
      ∙ constantPointed≡ _ (funExt λ { Cubical.HITs.Susp.north → refl
        ; Cubical.HITs.Susp.south → refl ; (Cubical.HITs.Susp.merid a i) → refl })
