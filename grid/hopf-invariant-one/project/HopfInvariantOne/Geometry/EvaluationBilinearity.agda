{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.EvaluationBilinearity where

-- The actual mod-2 cohomology/homotopy evaluation is additive also in
-- the cohomology variable.  Sphere representatives reduce this to the
-- explicitly computed one-dimensional cohomology of the sphere.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base
  using (IsoSphereMapΩ; Ω→SphereMap; Ω→SphereMapId2; Ω^→≈post∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; coHom≅coHomRed; 0ₕ∙; _+ₕ∙_)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sⁿ,G]≅G)
open import HopfInvariantOne.Geometry.HomotopyLES
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E

private
  module F₂ = AbGroupStr (ℤ/2 .snd)

  double-zero : (a : ℤ/2 .fst) → F₂._+_ a a ≡ fzero
  double-zero = ℤ/2-elim refl refl

  binary-additive : (k : ℤ/2 .fst → ℤ/2 .fst) → k fzero ≡ fzero
    → (a b : ℤ/2 .fst) → k (F₂._+_ a b) ≡ F₂._+_ (k a) (k b)
  binary-additive k k0 = ℤ/2-elim
    (ℤ/2-elim (k0 ∙ sym (double-zero (k fzero)))
      (sym (cong (λ z → F₂._+_ z (k fone)) k0 ∙ F₂.+IdL (k fone))))
    (ℤ/2-elim
      (sym (cong (F₂._+_ (k fone)) k0 ∙ F₂.+IdR (k fone)))
      (k0 ∙ sym (double-zero (k fone))))

-- No linearity is assumed for h.  The source equivalence is with the
-- actual two-element additive group, and the target is that same group.
zero-preserving-line-hom : {G : AbGroup ℓ-zero} (e : AbGroupEquiv G ℤ/2)
  (h : G .fst → ℤ/2 .fst) → h (AbGroupStr.0g (G .snd)) ≡ fzero
  → AbGroupHom G ℤ/2
zero-preserving-line-hom {G = G} e h h0 .fst = h
zero-preserving-line-hom {G = G} e h h0 .snd = makeIsGroupHom additive
  where
  module A = AbGroupStr (G .snd)
  k : ℤ/2 .fst → ℤ/2 .fst
  k z = h (invEq (e .fst) z)
  k0 : k fzero ≡ fzero
  k0 = cong h (IsGroupHom.pres1 (invGroupEquiv e .snd)) ∙ h0
  additive : (x y : G .fst) → h (A._+_ x y) ≡ F₂._+_ (h x) (h y)
  additive x y = sym (cong h (retEq (e .fst) (A._+_ x y)))
    ∙ cong k (IsGroupHom.pres· (e .snd) x y)
    ∙ binary-additive k k0 (e .fst .fst x) (e .fst .fst y)
    ∙ cong₂ F₂._+_ (cong h (retEq (e .fst) x)) (cong h (retEq (e .fst) y))

module K = E.Coefficients ℤ/2

sphere-line : (n : ℕ) → AbGroupEquiv (coHomRedGr (2 + n) ℤ/2 (S₊∙ (2 + n))) ℤ/2
sphere-line n = compGroupEquiv
  (invGroupEquiv (coHom≅coHomRed (suc n) ℤ/2 (S₊∙ (2 + n))))
  (Hⁿ[Sⁿ,G]≅G ℤ/2 (suc n))

sphere-functional : (n : ℕ) → coHomRed (2 + n) ℤ/2 (S₊∙ (2 + n)) → ℤ/2 .fst
sphere-functional n u = K.coefficient-hom n .fst
  (ST.map (Iso.fun (IsoSphereMapΩ (2 + n))) u)

private
  sphere-functional-zero : (n : ℕ) → sphere-functional n (0ₕ∙ (2 + n)) ≡ fzero
  sphere-functional-zero n = cong (K.coefficient-hom n .fst)
    (cong ST.∣_∣₂ sphere-zero) ∙ IsGroupHom.pres1 (K.coefficient-hom n .snd)
    where
    sphereIso = IsoSphereMapΩ {A = EM∙ ℤ/2 (2 + n)} (2 + n)
    sphere-zero : Iso.fun sphereIso ((λ _ → 0ₖ (2 + n)) , refl)
      ≡ pt ((Ω^ (2 + n)) (EM∙ ℤ/2 (2 + n)))
    sphere-zero = sym (cong (Iso.fun sphereIso) (Ω→SphereMapId2 (2 + n)))
      ∙ Iso.sec sphereIso _

sphere-functional-hom : (n : ℕ)
  → AbGroupHom (coHomRedGr (2 + n) ℤ/2 (S₊∙ (2 + n))) ℤ/2
sphere-functional-hom n = zero-preserving-line-hom (sphere-line n)
  (sphere-functional n) (sphere-functional-zero n)

module Pairing (n : ℕ) {X : Pointed ℓ-zero} where
  module V = E.Evaluation ℤ/2 n

  evaluation-as-sphere : (u : coHomRed (2 + n) ℤ/2 X)
    (α : typ ((Ω^ (2 + n)) X))
    → V.evaluate u .fst ST.∣ α ∣₂
      ≡ sphere-functional n (coHomFun∙ (2 + n) (Ω→SphereMap (2 + n) α) u)
  evaluation-as-sphere = ST.elim
    (λ _ → isSetΠ λ _ → isOfHLevelPath 2 F₂.is-set _ _)
    (λ u α → sym (cong (K.coefficient-hom n .fst)
      (cong ST.∣_∣₂
        (cong (Iso.fun sphereIso) (cong (λ h → h .fst α) (Ω^→≈post∘∙ (suc n) u))
          ∙ Iso.sec sphereIso (Ω^→ (2 + n) u .fst α)))))
    where
    sphereIso = IsoSphereMapΩ {A = EM∙ ℤ/2 (2 + n)} (2 + n)

  evaluation-additive : (u v : coHomRed (2 + n) ℤ/2 X) (x : πAb n X .fst)
    → V.evaluate (u +ₕ∙ v) .fst x ≡ F₂._+_ (V.evaluate u .fst x) (V.evaluate v .fst x)
  evaluation-additive u v = ST.elim (λ _ → isOfHLevelPath 2 F₂.is-set _ _)
    (λ α → evaluation-as-sphere (u +ₕ∙ v) α
      ∙ cong (sphere-functional n)
        (IsGroupHom.pres· (coHomHom∙ (2 + n) (Ω→SphereMap (2 + n) α) .snd) u v)
      ∙ IsGroupHom.pres· (sphere-functional-hom n .snd) _ _
      ∙ cong₂ F₂._+_ (sym (evaluation-as-sphere u α)) (sym (evaluation-as-sphere v α)))

  evaluate-cohom-hom : (x : πAb n X .fst) → AbGroupHom (coHomRedGr (2 + n) ℤ/2 X) ℤ/2
  evaluate-cohom-hom x .fst u = V.evaluate u .fst x
  evaluate-cohom-hom x .snd = makeIsGroupHom λ u v → evaluation-additive u v x

  evaluation-zero : (x : πAb n X .fst) → V.evaluate (0ₕ∙ (2 + n)) .fst x ≡ fzero
  evaluation-zero x = IsGroupHom.pres1 (evaluate-cohom-hom x .snd)
