{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopCoefficients where

-- The pointed coefficient maps of Eilenberg–Mac Lane spaces.
-- Iterate in either order. The comparison retains the basepoint data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→; Ω≃∙; Ω→∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (EM≃ΩEM+1; EM→ΩEM+1-0ₖ; EMFun-EM→ΩEM+1; inducedFun-EM; inducedFun-EM0ₖ; inducedFun-EM-comp; isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)

Ab = AbGroup ℓ-zero

record Action : Type₁ where
  constructor action
  field
    K : Ab → Pointed₀
    map : {G H : Ab} → AbGroupHom G H → K G →∙ K H
open Action public

record Compare (F G : Action) : Type₁ where
  field
    iso : (V : Ab) → K F V ≃∙ K G V
    natural : {V W : Ab} (u : AbGroupHom V W) →
      ≃∙map (iso W) ∘∙ map F u ≡ map G u ∘∙ ≃∙map (iso V)
open Compare public

loops : ℕ → Action → Action
K (loops k F) V = (Ω^ k) (K F V)
map (loops k F) u = Ω^→ k (map F u)

shift : (k : ℕ) (F : Action) → loops k (loops 1 F) ≡ loops (suc k) F
shift zero F = refl
shift (suc k) F = cong (loops 1) (shift k F)

raise : {F G : Action} → (k : ℕ) → Compare F G → Compare (loops k F) (loops k G)
raise zero c = c
iso (raise (suc k) c) V = Ω≃∙ (iso (raise k c) V)
natural (raise {F} {G} (suc k) c) {V} {W} u =
  sym (Ω→∘∙ (≃∙map (iso (raise k c) W)) (map (loops k F) u))
  ∙ cong Ω→ (natural (raise k c) u)
  ∙ Ω→∘∙ (map (loops k G) u) (≃∙map (iso (raise k c) V))

em : ℕ → Action
K (em n) V = EM∙ V n
map (em n) u = inducedFun-EM u n , inducedFun-EM0ₖ {ϕ = u} n

compose : {U V W : Ab} (n : ℕ) (f : AbGroupHom U V) (g : AbGroupHom V W) →
  map (em n) g ∘∙ map (em n) f ≡ map (em n) (compGroupHom f g)
compose n f g = →∙Homogeneous≡ (isHomogeneousEM n) (funExt λ x → sym (inducedFun-EM-comp f g n x))

compare : (n : ℕ) → Compare (em n) (loops 1 (em (suc n)))
iso (compare n) V = EM≃ΩEM+1 n , EM→ΩEM+1-0ₖ n
natural (compare zero) u = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
  EMFun-EM→ΩEM+1 {ϕ = u} zero x ∙ doubleCompPath-filler refl _ refl)
natural (compare (suc n)) u = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
  EMFun-EM→ΩEM+1 {ϕ = u} (suc n) x ∙ doubleCompPath-filler refl _ refl)

desuspend : (n k : ℕ) → Compare (loops k (em n)) (loops (suc k) (em (suc n)))
desuspend n k = subst (Compare (loops k (em n))) (shift k (em (suc n))) (raise k (compare n))
