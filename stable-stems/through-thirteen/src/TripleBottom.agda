{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleBottom where

-- Evaluate loops on the universal sphere class before truncating.
-- Naturality of the sphere-loop equivalence supplies the family of
-- pointed maps and the pointwise evaluation paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→pres∙)
open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ; Ω→SphereMap; Ω^→≈post∘∙)

module Universal (n : ℕ) where
  private
    S = S₊∙ (suc n)
  generator : typ ((Ω^ (suc n)) S)
  generator = Iso.fun (IsoSphereMapΩ (suc n)) (idfun∙ S)

  abstract
    evaluate : {X : Pointed₀} → (p : typ ((Ω^ (suc n)) X)) →
      fst (Ω^→ (suc n) (Ω→SphereMap (suc n) {A = X} p)) generator ≡ p
    evaluate {X} p = sym (Iso.sec (IsoSphereMapΩ (suc n)) _)
      ∙ cong (Iso.fun (IsoSphereMapΩ (suc n)))
          (sym (funExt⁻ (cong fst (Ω^→≈post∘∙ n f)) generator)
            ∙ cong (f ∘∙_) (Iso.ret (IsoSphereMapΩ (suc n)) (idfun∙ S))
            ∙ ∘∙-idˡ f)
      ∙ Iso.sec (IsoSphereMapΩ (suc n)) p
      where
      f : S →∙ X
      f = Ω→SphereMap (suc n) p

j : Ω (S₊∙ 11) →∙ Ω (Ω (Ω (S₊∙ 13)))
j = Ω^→ 2 (toSuspPointed (S₊∙ 12)) ∘∙ Ω→ (toSuspPointed (S₊∙ 11))

bottom : S₊∙ 10 →∙ Ω (Ω (Ω (S₊∙ 13)))
bottom = j ∘∙ toSuspPointed (S₊∙ 10)

u : S₊ 10 → S₊∙ 3 →∙ S₊∙ 13
u x = Ω→SphereMap 3 {A = S₊∙ 13} (fst bottom x)

g : typ (Ω (Ω (Ω (S₊∙ 3))))
g = Universal.generator 2

abstract
  evaluate : (x : S₊ 10) → fst (Ω^→ 3 (u x)) g ≡ fst bottom x
  evaluate x = Universal.evaluate 2 {X = S₊∙ 13} (fst bottom x)

  add : (x y : typ (Ω (S₊∙ 11))) → fst j (x ∙ y) ≡ fst j x ∙ fst j y
  add x y = cong (fst (Ω^→ 2 (toSuspPointed (S₊∙ 12)))) (Ω→pres∙ (toSuspPointed (S₊∙ 11)) x y)
    ∙ Ω→pres∙ (Ω→ (toSuspPointed (S₊∙ 12))) _ _
